use super::model::field;
use super::*;
use crate::parser;

struct Candidate {
    session: String,
    plan: u64,
    name: String,
    issued: Instant,
}

#[derive(Default)]
pub struct Candidates(BTreeMap<String, Candidate>);
impl Candidates {
    fn expire(&mut self, state: &State) {
        let ttl = Duration::from_secs(state.config["candidate_ttl_s"].as_u64().unwrap_or(300));
        self.0
            .retain(|_, c| c.plan == state.plan_version && c.issued.elapsed() < ttl);
    }

    pub fn confirm(&mut self, state: &mut State, r: &Request) -> Result<Json> {
        self.expire(state);
        let mut ids = BTreeMap::new();
        for id in r.data["candidates"]
            .as_array()
            .context("missing candidates")?
        {
            let key = id.as_str().context("bad candidate ID")?;
            let c = self
                .0
                .get(key)
                .filter(|c| c.session == r.session_id)
                .context("expired candidate")?;
            ids.insert(key, state.track(&c.name));
        }
        ensure!(!ids.is_empty(), "no candidates");
        self.0.retain(|_, c| c.session != r.session_id);
        Ok(json!({"status":"published","items":ids}))
    }

    pub fn locate(
        &mut self,
        state: &State,
        r: &Request,
        mut source: String,
        current: bool,
    ) -> Result<Json> {
        let mut shift = 0;
        let mut offset = 0;
        let mut shown = source.clone();
        if let Some(draft) = r.data["draft"].as_str() {
            let id = field(&r.data, "id")?;
            let t = state.task(id)?;
            t.split(draft, &state.draft_scope()?)?;
            shown = draft.to_owned();
            shift = state.plan["shared"]
                .as_str()
                .unwrap()
                .trim()
                .lines()
                .count()
                .max(1);
            source = format!(
                "{}\n{draft}\n",
                state.plan["shared"].as_str().unwrap().trim()
            );
            offset = source.len() - draft.len() - 1;
            for other in state.tasks.iter().filter(|o| o.task_id != id) {
                source.push_str(&other.draft()?);
            }
        }
        let items = index(state, &source)?;
        let mut rows = Vec::new();
        let mut labels: BTreeMap<usize, Vec<String>> = BTreeMap::new();
        for mut row in items.clone() {
            let line = row["line"].as_u64().unwrap() as usize;
            if line <= shift || line > shift + shown.lines().count() {
                continue;
            }
            row["line"] = json!(line - shift);
            for k in ["byte_start", "byte_end"] {
                row[k] = json!(row[k].as_u64().unwrap() as usize - offset);
            }
            if let Some(id) = row["item_id"].as_str() {
                labels.entry(line - shift).or_default().push(id.into());
            }
            rows.push(row);
        }
        let mut out = json!({"status":"ok","items":rows,"file_sha256":if offset>0 {hash(&shown)}else{state.source_sha256.clone()},"read_revision":state.revision});
        if r.data["annotate"] == true {
            out["annotated"] = json!(
                shown
                    .lines()
                    .enumerate()
                    .map(|(i, line)| format!(
                        "{} {} | {line}",
                        i + 1,
                        labels
                            .get(&(i + 1))
                            .map(|l| l.join(" "))
                            .unwrap_or_default()
                    ))
                    .collect::<Vec<_>>()
                    .join("\n")
            );
        }
        if let Some(position) = r.data["position"].as_array() {
            ensure!(position.len() == 2, "expected line and column");
            let line = position[0].as_u64().context("bad line")? as usize;
            let col = position[1].as_u64().context("bad column")? as usize;
            ensure!(
                line > 0 && col > 0 && line <= shown.lines().count(),
                "bad position"
            );
            let at = (line + shift, col);
            out["enclosing"] = rows
                .iter()
                .rev()
                .find(|it| {
                    (
                        it["line"].as_u64().unwrap() as usize,
                        it["column"].as_u64().unwrap() as usize,
                    ) <= (line, col)
                })
                .cloned()
                .unwrap_or_default();
            let temp = state.preview_dir()?;
            fs::write(temp.path().join("app.airr"), &source)?;
            let result = model::compiler(temp.path())
                .args([
                    "query",
                    "def",
                    &format!("app.airr:{}:{col}", line + shift),
                    "--json",
                ])
                .output()?;
            let info: Json = serde_json::from_slice(&result.stdout)?;
            let hits = info["results"].as_array().context("no resolution result")?;
            let first = items
                .iter()
                .find(|row| row["line"] == at.0 && row["column"] == at.1);
            let resolved = first.or_else(|| {
                if let [hit] = hits.as_slice() {
                    items.iter().find(|row| {
                        row["line"] == hit["line"]
                            && row["column"] == hit["column"]
                            && row["name"] == hit["name"]
                    })
                } else {
                    None
                }
            });
            if let Some(row) = resolved {
                out["definition"] = row.clone();
                out["item_id"] = row["item_id"].clone();
                if current && row["item_id"].is_null() {
                    self.expire(state);
                    if self.0.len() >= 1024 {
                        let key = self
                            .0
                            .iter()
                            .min_by_key(|(_, c)| c.issued)
                            .unwrap()
                            .0
                            .clone();
                        self.0.remove(&key);
                    }
                    let id = format!("c-{}", nonce::<12>()?);
                    self.0.insert(
                        id.clone(),
                        Candidate {
                            session: r.session_id.clone(),
                            plan: state.plan_version,
                            name: field(row, "name")?.into(),
                            issued: Instant::now(),
                        },
                    );
                    out["candidate_id"] = json!(id);
                }
            } else {
                out["resolution"] = json!(if hits.len() == 1 {
                    "local_or_external"
                } else {
                    "unresolved"
                });
                out["definition"] = info["results"].clone();
            }
        }
        Ok(out)
    }
}

pub fn index(state: &State, source: &str) -> Result<Vec<Json>> {
    let f = parser::parse_from_line(source, 1, &Default::default(), false)
        .map_err(|e| anyhow::anyhow!(e.diagnostic.at("app.airr")))?;
    let mut items = Vec::new();
    for (name, kind, pos) in f
        .functions
        .iter()
        .map(|d| (d.name, "fn", d.pos))
        .chain(f.proofs.iter().map(|d| (d.proof.name(), "proof fn", d.pos)))
        .chain(f.constants.iter().map(|d| (d.name, "const", d.pos)))
        .chain(f.relations.iter().map(|d| (d.0.name, "Prop", d.0.pos)))
        .chain(f.type_aliases.iter().map(|d| (d.name, "type", d.pos)))
        .chain(f.structs.iter().map(|d| (d.name, "struct", d.pos)))
        .chain(f.enums.iter().map(|d| (d.name, "enum", d.pos)))
        .chain(f.predicates.iter().map(|d| (d.name, "predicate", d.pos)))
    {
        let t = state.tasks.iter().find(|t| t.name == name);
        let item = t.map(|t| &t.item_id).or_else(|| state.tracked.get(name));
        let token = parser::spans(source, 1)
            .find(|s| {
                (s.pos.line, s.pos.column) >= (pos.line, pos.column)
                    && &source[s.range.clone()] == name
            })
            .context("missing declaration name")?;
        items.push(json!({"name":name,"kind":kind,"line":token.pos.line,"column":token.pos.column,
            "byte_start":token.range.start,"byte_end":token.range.end,"task_id":t.map(|t|&t.task_id),"item_id":item}));
    }
    items.sort_by_key(|it| it["byte_start"].as_u64());
    Ok(items)
}
