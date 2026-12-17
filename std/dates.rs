use chrono::{DateTime, Datelike, FixedOffset, LocalResult, NaiveDate, NaiveTime, TimeZone, Utc};
use chrono_tz::Tz;

fn date(year: i64, month: i64, day: i64) -> Result<NaiveDate, String> {
    if (1..=9999).contains(&year)
        && (1..=12).contains(&month)
        && (1..=31).contains(&day)
        && let Some(d) = NaiveDate::from_ymd_opt(year as i32, month as u32, day as u32)
    {
        return Ok(d);
    }
    Err(format!("invalid date {year}-{month}-{day}"))
}

pub fn monthrange(year: i64, month: i64) -> Result<(i64, i64), String> {
    let d = date(year, month, 1)?;
    Ok((
        d.weekday().num_days_from_monday().into(),
        d.num_days_in_month().into(),
    ))
}

pub fn zone(key: &str) -> Result<String, String> {
    tz(key).map(|tz| tz.name().to_owned())
}

fn tz(key: &str) -> Result<Tz, String> {
    key.parse().map_err(|_| format!("unknown time zone {key}"))
}

pub fn weekday(y: i64, m: i64, d: i64) -> Result<i64, String> {
    Ok(date(y, m, d)?.weekday().num_days_from_monday().into())
}

fn time(h: i64, min: i64, s: i64) -> Result<NaiveTime, String> {
    NaiveTime::from_hms_opt(
        h.try_into().map_err(|_| "invalid hour")?,
        min.try_into().map_err(|_| "invalid minute")?,
        s.try_into().map_err(|_| "invalid second")?,
    )
    .ok_or_else(|| "invalid time".into())
}

pub fn timezone(seconds: i64) -> Result<String, String> {
    if seconds % 60 != 0 {
        return Err("expected a whole-minute offset".into());
    }
    i32::try_from(seconds)
        .ok()
        .and_then(FixedOffset::east_opt)
        .map(|offset| offset.to_string())
        .ok_or_else(|| "invalid UTC offset".into())
}

pub fn stamp(
    ymd: (i64, i64, i64),
    hms: (i64, i64, i64),
    key: &str,
    fold: i64,
) -> Result<i64, String> {
    let local = date(ymd.0, ymd.1, ymd.2)?.and_time(time(hms.0, hms.1, hms.2)?);
    if !(-1..=1).contains(&fold) {
        return Err("invalid fold".into());
    }
    if key.is_empty() {
        return Ok(local.and_utc().timestamp());
    }
    if let Ok(offset) = key.parse::<FixedOffset>() {
        return Ok(local.and_utc().timestamp() - i64::from(offset.local_minus_utc()));
    }
    let instant = match tz(key)?.from_local_datetime(&local) {
        LocalResult::Single(t) => t,
        LocalResult::Ambiguous(a, b) => match fold {
            0 => a.min(b),
            1 => a.max(b),
            _ => {
                return Err(format!(
                    "ambiguous local time {local} in {key}, specify fold"
                ));
            }
        },
        LocalResult::None => return Err(format!("nonexistent local time {local} in {key}")),
    };
    Ok(instant.timestamp())
}

fn local_time(seconds: i64, key: &str) -> Result<DateTime<FixedOffset>, String> {
    let utc = DateTime::<Utc>::from_timestamp(seconds, 0).ok_or("invalid timestamp")?;
    let t = if key.is_empty() {
        utc.fixed_offset()
    } else if let Ok(offset) = key.parse::<FixedOffset>() {
        utc.with_timezone(&offset)
    } else {
        utc.with_timezone(&tz(key)?).fixed_offset()
    };
    if !(1..=9999).contains(&t.year()) {
        return Err("year out of range".into());
    }
    Ok(t)
}

pub fn convert(seconds: i64, source: &str, target: &str) -> Result<String, String> {
    if source.is_empty() || target.is_empty() {
        return Err("a time zone is required".into());
    }
    iso(seconds, target)
}

pub fn iso(seconds: i64, key: &str) -> Result<String, String> {
    let t = local_time(seconds, key)?;
    let mut iso = t.naive_local().format("%Y-%m-%dT%H:%M:%S").to_string();
    if !key.is_empty() {
        iso.push_str(&t.offset().to_string())
    }
    Ok(iso)
}

pub fn leapdays(start: i64, end: i64) -> i64 {
    let before = |y: i64| {
        let n = i128::from(y) - 1;
        n.div_euclid(4) - n.div_euclid(100) + n.div_euclid(400)
    };
    (before(end) - before(start)) as i64
}

pub fn month(year: i64, month: i64) -> Result<String, String> {
    use std::fmt::Write;
    let d = date(year, month, 1)?;
    let title = format!("{} {year}", d.format("%B"));
    let mut out = format!(
        "{}\nMo Tu We Th Fr Sa Su\n",
        format!("{title:^20}").trim_end()
    );
    let first = d.weekday().num_days_from_monday();
    out.push_str(&"   ".repeat(first as usize));
    for day in 1..=d.num_days_in_month() {
        write!(out, "{day:2}").unwrap();
        out.push(
            if (u32::from(day) + first) % 7 == 0 || day == d.num_days_in_month() {
                '\n'
            } else {
                ' '
            },
        );
    }
    Ok(out)
}

fn date_parts(day: NaiveDate) -> (String, i64) {
    (day.to_string(), day.weekday().num_days_from_monday().into())
}

pub fn date_iso(y: i64, m: i64, d: i64) -> Result<(String, i64), String> {
    Ok(date_parts(date(y, m, d)?))
}

pub fn local_weekday(seconds: i64, key: &str) -> Result<i64, String> {
    Ok(local_time(seconds, key)?
        .weekday()
        .num_days_from_monday()
        .into())
}

pub fn time_iso(h: i64, m: i64, s: i64) -> Result<String, String> {
    Ok(time(h, m, s)?.to_string())
}

pub fn offset(seconds: i64, key: &str) -> Result<i64, String> {
    if key.is_empty() {
        return Err("a time zone is required".into());
    }
    Ok(local_time(seconds, key)?.offset().local_minus_utc().into())
}

pub fn now() -> i64 {
    Utc::now().timestamp()
}

pub fn clock_seconds(key: &str) -> i64 {
    if key.is_empty() {
        // As in stamp(), store the wall clock fields without an offset.
        chrono::Local::now().naive_local().and_utc().timestamp()
    } else {
        now()
    }
}

pub fn today() -> (String, i64) {
    date_parts(chrono::Local::now().date_naive())
}

pub fn fromisoformat(text: &str) -> Result<(i64, String), String> {
    if let Ok(day) = NaiveDate::parse_from_str(text, "%Y-%m-%d") {
        return Ok((
            day.and_time(NaiveTime::MIN).and_utc().timestamp(),
            String::new(),
        ));
    }
    if let Ok(t) = DateTime::parse_from_rfc3339(text) {
        if t.timestamp_subsec_nanos() != 0 {
            return Err("expected whole seconds".into());
        }
        return Ok((t.timestamp(), t.offset().to_string()));
    }
    let t = chrono::NaiveDateTime::parse_from_str(text, "%Y-%m-%dT%H:%M:%S")
        .or_else(|_| chrono::NaiveDateTime::parse_from_str(text, "%Y-%m-%d %H:%M:%S"))
        .map_err(|e| e.to_string())?;
    if t.and_utc().timestamp_subsec_nanos() != 0 {
        return Err("invalid second".into());
    }
    Ok((t.and_utc().timestamp(), String::new()))
}

type Week = (i64, i64, i64, i64, i64, i64, i64);

pub fn monthcalendar(year: i64, month: i64) -> Result<Vec<Week>, String> {
    let (first, days) = monthrange(year, month)?;
    Ok((0..(first + days + 6) / 7)
        .map(|row| week(first, days, row))
        .collect())
}

fn week(first: i64, days: i64, row: i64) -> Week {
    let day = |i: i64| {
        let n = row * 7 + i - first + 1;
        if (1..=days).contains(&n) { n } else { 0 }
    };
    (day(0), day(1), day(2), day(3), day(4), day(5), day(6))
}

pub fn strftime(seconds: i64, key: &str, fmt: &str) -> Result<String, String> {
    use std::fmt::Write;
    let t = local_time(seconds, key)?;
    let mut out = String::new();
    if key.is_empty() {
        write!(out, "{}", t.naive_local().format(fmt))
    } else {
        write!(out, "{}", t.format(fmt))
    }
    .map_err(|_| "invalid datetime format")?;
    Ok(out)
}

pub fn strptime(text: &str, fmt: &str) -> Result<(i64, String), String> {
    let (t, key) = if let Ok(t) = DateTime::parse_from_str(text, fmt) {
        (t.naive_utc(), t.offset().to_string())
    } else {
        let mut parsed = chrono::format::Parsed::new();
        chrono::format::parse(&mut parsed, text, chrono::format::StrftimeItems::new(fmt))
            .map_err(|e| e.to_string())?;
        if parsed.offset.is_some() {
            return Err("invalid offset".into());
        }
        let t = parsed.to_naive_datetime_with_offset(0).or_else(|_| {
            if parsed.hour_div_12.is_some()
                || parsed.hour_mod_12.is_some()
                || parsed.minute.is_some()
                || parsed.second.is_some()
            {
                return Err("incomplete time");
            }
            Ok(parsed
                .to_naive_date()
                .map_err(|_| "invalid date")?
                .and_time(NaiveTime::MIN))
        })?;
        (t, String::new())
    };
    if t.and_utc().timestamp_subsec_nanos() != 0 {
        return Err("expected whole seconds".into());
    }
    Ok((t.and_utc().timestamp(), key))
}

pub fn available_timezones() -> Vec<String> {
    let mut keys: Vec<_> = chrono_tz::TZ_VARIANTS
        .iter()
        .map(|tz| tz.name().to_owned())
        .collect();
    keys.sort_unstable();
    keys
}
