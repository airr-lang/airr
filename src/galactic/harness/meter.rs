//! Ledger keys come from the driver, never from a stream offset. Continuing
//! a session or replaying a terminal event cannot debit a message twice.
use super::*;

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rates {
    input: f64,
    output: f64,
    cached: f64,
    cache_write: Option<f64>,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Budget {
    pub hard_cost_limit: bool,
    pub run_seconds: u64,
    pub turn_seconds: u64,
    pub run_tokens: Option<u64>,
    pub run_usd: Option<f64>,
    pub session_tokens: Option<u64>,
    pub session_usd: Option<f64>,
    pub usd_per_million_tokens: Option<Rates>,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            hard_cost_limit: false,
            run_seconds: 3600,
            turn_seconds: 900,
            run_tokens: None,
            session_tokens: None,
            run_usd: None,
            session_usd: None,
            usd_per_million_tokens: None,
        }
    }
}

impl Budget {
    pub fn options(&mut self, args: &mut Vec<String>) -> Result<()> {
        if let Some(value) = option(args, "--run-seconds")? {
            self.run_seconds = value.parse()?;
        }
        if let Some(value) = option(args, "--turn-seconds")? {
            self.turn_seconds = value.parse()?;
        }
        if let Some(value) = option(args, "--run-tokens")? {
            self.run_tokens = Some(value.parse()?);
        }
        if let Some(value) = option(args, "--run-usd")? {
            self.run_usd = Some(value.parse()?);
        }
        Ok(())
    }

    pub fn metered(&self) -> bool {
        self.run_tokens.is_some()
            || self.session_tokens.is_some()
            || self.run_usd.is_some()
            || self.session_usd.is_some()
    }

    pub fn validate(&self) -> Result<()> {
        ensure!(
            self.run_seconds > 0
                && self.turn_seconds > 0
                && self.run_tokens != Some(0)
                && self.session_tokens != Some(0),
            "time and token budgets must be positive"
        );
        for limit in [self.run_usd, self.session_usd].into_iter().flatten() {
            ensure!(
                limit > 0.0 && limit.is_finite() && self.usd_per_million_tokens.is_some(),
                "USD budgets need a positive limit and budget.usd_per_million_tokens"
            );
        }
        if let Some(r) = &self.usd_per_million_tokens {
            ensure!(
                [r.input, r.output, r.cached, r.cache_write.unwrap_or(0.0)]
                    .iter()
                    .all(|n| n.is_finite() && *n >= 0.0),
                "invalid token prices"
            );
        }
        Ok(())
    }

    pub fn remaining(&self, ms: u64) -> Result<Duration> {
        let left = Duration::from_secs(self.run_seconds).saturating_sub(Duration::from_millis(ms));
        ensure!(!left.is_zero(), "budget reached: run_seconds");
        Ok(left.min(Duration::from_secs(self.turn_seconds)))
    }
}

#[derive(Clone, Default, Serialize, Deserialize)]
pub struct Tokens {
    pub input: u64,
    pub output: u64,
    pub reasoning: u64,
    pub cached: u64,
    pub cache_write: u64,
}

impl Tokens {
    fn count(&self) -> u64 {
        self.input + self.output + self.reasoning + self.cached + self.cache_write
    }
    fn cost(&self, budget: &Budget) -> Option<f64> {
        let rates = budget.usd_per_million_tokens.as_ref()?;
        if self.cache_write > 0 && rates.cache_write.is_none() {
            return None;
        }
        Some(
            (self.input as f64 * rates.input
                + self.cached as f64 * rates.cached
                + (self.output + self.reasoning) as f64 * rates.output
                + self.cache_write as f64 * rates.cache_write.unwrap_or(0.0))
                / 1e6,
        )
    }
}

#[derive(Default)]
struct Usage {
    tokens: Tokens,
    steps: u64,
    unknown: bool,
}

impl Usage {
    fn report(&self, budget: &Budget) -> Json {
        let usd = (self.steps > 0).then(|| self.tokens.cost(budget)).flatten();
        let complete = !self.unknown && self.steps > 0;
        json!({"steps_finished":self.steps,"tokens_observed":self.tokens,"step_usage_complete":complete,
            "total_tokens":complete.then(||self.tokens.count()),"observed_inference_usd":usd,
            "estimated_inference_usd":usd.filter(|_|complete),"usd_per_million_tokens":budget.usd_per_million_tokens})
    }
}

fn usage(db: &Connection, attempt: Option<&str>, agent: Option<&str>) -> Result<Usage> {
    let mut total = Usage::default();
    let mut stmt = db.prepare(
        "SELECT s.usage FROM steps s JOIN attempts a ON s.attempt=a.id
        WHERE (?1 IS NULL OR a.id=?1) AND (?2 IS NULL OR a.role=?2)",
    )?;
    for row in stmt.query_map(params![attempt, agent], |r| r.get::<_, String>(0))? {
        let Some(t) = serde_json::from_str::<Option<Tokens>>(&row?)? else {
            total.unknown = true;
            continue;
        };
        total.steps += 1;
        total.tokens.input += t.input;
        total.tokens.output += t.output;
        total.tokens.reasoning += t.reasoning;
        total.tokens.cached += t.cached;
        total.tokens.cache_write += t.cache_write;
    }
    total.unknown |= db.query_row(
        "SELECT EXISTS(SELECT 1 FROM attempts WHERE
        (?1 IS NULL OR id=?1) AND (?2 IS NULL OR role=?2) AND
        (status='incomplete' OR json_extract(usage,'$.step_usage_complete')=0))",
        params![attempt, agent],
        |r| r.get::<_, bool>(0),
    )?;
    Ok(total)
}

pub fn charge(
    h: &Harness,
    agent: &str,
    attempt: &str,
    session: &str,
    message: &str,
    tokens: Option<Tokens>,
) -> Result<()> {
    let tokens = tokens.filter(|t| t.count() > 0);
    let tx = h.db.unchecked_transaction()?;
    if tx.execute(
        "INSERT OR IGNORE INTO steps VALUES(?,?,?,?)",
        params![session, message, attempt, serde_json::to_string(&tokens)?],
    )? == 1
    {
        h.event(
            agent,
            "usage",
            "observed",
            &json!({"attempt":attempt,"session":session,"message":message,
            "tokens":tokens,"elapsed_ms":h.elapsed()}),
        )?;
        let report = usage(&tx, Some(attempt), None)?.report(&h.run.config.budget);
        tx.execute(
            "UPDATE attempts SET usage=? WHERE id=?",
            params![report.to_string(), attempt],
        )?;
    }
    tx.commit()?;
    Ok(())
}

pub fn check(h: &Harness, agent: &str) -> Result<()> {
    let budget = &h.run.config.budget;
    budget.remaining(h.elapsed())?;
    for (owner, scope, tokens, usd) in [
        (None, "run", budget.run_tokens, budget.run_usd),
        (
            Some(agent),
            "session",
            budget.session_tokens,
            budget.session_usd,
        ),
    ] {
        if tokens.is_none() && usd.is_none() {
            continue;
        }
        let total = usage(&h.db, None, owner)?;
        ensure!(!total.unknown, "budget stopped: unknown_usage");
        if let Some(limit) = tokens {
            ensure!(
                total.tokens.count() < limit,
                "budget reached: {scope}_tokens"
            );
        }
        if let Some(limit) = usd {
            let cost = total
                .tokens
                .cost(budget)
                .context("budget stopped: unknown_usage")?;
            ensure!(cost < limit, "budget reached: {scope}_usd");
        }
    }
    Ok(())
}

pub fn attempt(h: &Harness, id: &str, complete: bool) -> Result<Json> {
    let mut total = usage(&h.db, Some(id), None)?;
    total.unknown |= !complete;
    Ok(total.report(&h.run.config.budget))
}

pub fn summary(db: &Connection, config: &Config) -> Result<Json> {
    let total = usage(db, None, None)?;
    let mut report = total.report(&config.budget);
    let mut intervals = vec![];
    let mut children = BTreeSet::new();
    let mut missing = false;
    let mut stmt = db.prepare("SELECT role,usage,status FROM attempts ORDER BY rowid")?;
    let mut rows = stmt.query([])?;
    let mut count = 0;
    while let Some(row) = rows.next()? {
        count += 1;
        let agent: String = row.get(0)?;
        let value: Json = serde_json::from_str(
            row.get::<_, Option<String>>(1)?
                .as_deref()
                .unwrap_or("null"),
        )?;
        if config.mode == Mode::Native {
            if let Some(branches) = value["children"].as_array() {
                for child in branches {
                    if !children.insert(
                        child["id"]
                            .as_str()
                            .context("missing native session")?
                            .to_owned(),
                    ) {
                        continue;
                    }
                    if let (Some(a), Some(b)) = (child["start"].as_u64(), child["end"].as_u64()) {
                        intervals.extend([(a, 1), (b, -1)]);
                    } else {
                        missing = true;
                    }
                }
            } else {
                missing = true;
            }
        } else if agent.starts_with("worker-") {
            if let (Some(a), Some(b)) = (value["start_ms"].as_u64(), value["end_ms"].as_u64()) {
                intervals.extend([(a, 1), (b, -1)]);
            } else {
                missing = true;
            }
        }
        if matches!(row.get::<_, String>(2)?.as_str(), "running" | "starting") {
            report["step_usage_complete"] = json!(false);
            report["total_tokens"] = Json::Null;
            report["estimated_inference_usd"] = Json::Null;
        }
    }
    intervals.sort_unstable();
    let (mut curr, mut peak) = (0, 0);
    for (_, delta) in intervals {
        curr += delta;
        peak = peak.max(curr);
    }
    report["attempts"] = json!(count);
    report["worker_limit"] = json!(config.workers);
    report["worker_peak"] = json!((!missing).then_some(peak));
    report["over_limit"] = json!((!missing).then_some(peak as usize > config.workers));
    report["remaining_tokens"] = json!(
        config
            .budget
            .run_tokens
            .map(|n| n.saturating_sub(total.tokens.count()))
    );
    report["remaining_usd"] = json!(
        config
            .budget
            .run_usd
            .and_then(|n| total.tokens.cost(&config.budget).map(|c| (n - c).max(0.0)))
    );
    Ok(report)
}

// Stable controller interface. Keep session IDs, prompts, tool arguments,
// local paths and source text out of the numeric report.
pub fn report(db: &Connection, config: &Config) -> Result<Json> {
    let usage = summary(db, config)?;
    let mut events = Vec::new();
    let mut stmt = db.prepare("SELECT session,message,usage FROM steps ORDER BY rowid")?;
    let mut rows = stmt.query([])?;
    while let Some(row) = rows.next()? {
        let session: String = row.get(0)?;
        let message: String = row.get(1)?;
        let tokens: Option<Tokens> = serde_json::from_str(row.get_ref(2)?.as_str()?)?;
        events.push(json!({"id":hash(serde_json::to_vec(&(session,message))?),
            "kind":"usage","ms":0,"tokens":tokens}));
    }
    if usage["step_usage_complete"] != true {
        events.push(json!({"id":"missing-usage","kind":"usage","ms":0,"tokens":null}));
    }
    let mut stmt = db.prepare(
        "SELECT a.id,a.role,a.usage,j.at_ms FROM attempts a LEFT JOIN jobs j ON a.id=j.id ORDER BY a.rowid",
    )?;
    let mut rows = stmt.query([])?;
    let mut children = BTreeSet::new();
    while let Some(row) = rows.next()? {
        let agent: String = row.get(1)?;
        let raw: Option<String> = row.get(2)?;
        let data: Json = serde_json::from_str(raw.as_deref().unwrap_or("null"))?;
        if config.mode == Mode::Native {
            for child in data["children"].as_array().into_iter().flatten() {
                let id = hash(model::field(child, "id")?);
                if children.insert(id.clone()) {
                    events.push(
                        json!({"id":id, "kind":"worker","ms":child["start"].as_u64(),
                        "end_ms":child["end"].as_u64()}),
                    );
                }
            }
        } else if agent.starts_with("worker-") {
            // The final usage record is written only when the turn ends.
            let start = data["start_ms"].as_i64().or(row.get(3)?);
            let mut event = json!({"id":hash(row.get::<_,String>(0)?),"kind":"worker",
                "ms":start,"end_ms":data["end_ms"].as_u64(),"worker":hash(&agent)});
            if db.table_exists(None, "branches")? {
                let status: Option<String> = db
                    .query_row("SELECT status FROM branches WHERE agent=?", [&agent], |r| {
                        r.get(0)
                    })
                    .optional()?;
                event["helper"] = json!(status.is_some());
                event["adopted"] = json!(status.as_deref() == Some("adopted"));
            }
            events.push(event);
        }
    }
    if usage["worker_peak"].is_null() {
        events.push(json!({"id":"missing-workers","kind":"unknown_workers","ms":0}));
    }
    // Match the active-run clock used by Worker intervals. Preparation
    // and the gap between a pause and resume are outside that clock.
    // A "draft" request reads an existing version. Its request and response
    // events have no snapshot. Only the archive writer records file trees.
    let mut stmt = db.prepare("SELECT e.seq,e.agent,e.method,e.status,e.detail,d.files,
        coalesce(json_extract(start.detail,'$.elapsed_ms'),0) +
        max(0,cast(round((julianday(e.at)-julianday(coalesce(start.at,e.at))) * 86400000) as integer))
        FROM events e LEFT JOIN drafts d ON d.seq=e.seq
        LEFT JOIN events start ON start.seq=(SELECT max(seq) FROM events
            WHERE method='run' AND status='running' AND seq<=e.seq)
        WHERE e.method IN ('draft','check','query','test','proof','dispatch','propose','submit')
          AND (e.method <> 'draft' OR e.request_id IS NULL)
        ORDER BY e.seq")?;
    let mut rows = stmt.query([])?;
    let mut known = BTreeMap::new();
    let mut base = Tree::new();
    let mut proposed = false;
    while let Some(row) = rows.next()? {
        let id = row.get::<_, i64>(0)?.to_string();
        let agent: String = row.get(1)?;
        let method = row.get_ref(2)?.as_str()?;
        let status = row.get_ref(3)?.as_str()?;
        let ms: i64 = row.get(6)?;
        let event = |kind: &str| json!({"id":id,"kind":kind,"ms":ms});
        match method {
            "draft" => {
                let Some(exp) = &config.experiment else {
                    continue;
                };
                let files: Tree = serde_json::from_str(row.get_ref(5)?.as_str()?)?;
                let prior = known.entry(agent).or_insert_with(|| base.clone());
                for (lang, name) in &exp.files {
                    if status == "baseline" {
                        if let Some(key) = files.get(name) {
                            base.insert(name.clone(), key.clone());
                        }
                    } else if files.contains_key(name) && files.get(name) != prior.get(name) {
                        events.push(json!({"id":format!("{id}-{lang}"),"kind":"draft","ms":ms,"language":lang}));
                    }
                }
                prior.clear();
                for name in exp.files.values() {
                    if let Some(key) = files.get(name) {
                        prior.insert(name.clone(), key.clone());
                    }
                }
            }
            "check" | "query" | "test" | "proof" => {
                let detail: Json = serde_json::from_str(row.get_ref(4)?.as_str()?)?;
                let Some(cmd) = detail["command"].as_array() else {
                    continue;
                };
                let lang = if detail["language"] == "rust" || cmd.iter().any(|a| a == "--locked") {
                    "rust"
                } else {
                    "airr"
                };
                let passed = status == "passed";
                let kind = if method == "proof" { "check" } else { method };
                events.push(json!({"id":id,"kind":kind,"ms":ms,"passed":passed,"language":lang}));
                if detail["missing_proof_report"] == true {
                    events.push(event("incomplete_proof_report"));
                }
                if passed && method == "test" && detail["conditional"] != true {
                    events.push(json!({"id":id,"kind":"samples","ms":ms,"language":lang}));
                }
                if passed
                    && method == "proof"
                    && detail["trusted_z3"] == 0
                    && cmd.iter().any(|a| a == "--replay-vc")
                {
                    events.push(json!({"id":id,"kind":"verify","ms":ms,"language":lang}));
                }
            }
            "submit" if status == "published" && agent.starts_with("worker-") => {
                events.push(json!({"id":id,"kind":"draft","ms":ms,"language":"airr"}));
            }
            "propose" if status == "published" => {
                if proposed {
                    events.push(event("revision"));
                }
                proposed = true;
            }
            "dispatch" if matches!(status, "published" | "dispatched" | "ok") => {
                events.push(event("dispatch"))
            }
            _ => (),
        }
    }
    Ok(json!({"version":1,"run_id":archive::state(db)?.run_id,"usage":usage,"events":events}))
}
