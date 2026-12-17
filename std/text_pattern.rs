use crate::pattern::Pattern;
use std::cell::RefCell;

type Hit = (String, i64, i64);

// A Pattern value in a REPL cell stores its source, independent of the
// lifetime of the cell's native library. Reuse the last compiled expression.
fn compiled(source: &str) -> Result<Pattern, String> {
    thread_local! { static LAST: RefCell<Option<Pattern>> = const { RefCell::new(None) }; }
    LAST.with_borrow_mut(|last| {
        if let Some(re) = last
            && re.as_str() == source
        {
            return Ok(re.clone());
        }
        let re = Pattern::new(source).map_err(|e| e.to_string())?;
        *last = Some(re.clone());
        Ok(re)
    })
}

pub fn validate(source: &str) -> Result<String, String> {
    compiled(source).map(|_| source.to_owned())
}

pub fn escape(text: &str) -> String {
    regex::escape(text)
}

pub fn search(source: &str, text: &str, full: bool) -> Result<Option<Hit>, String> {
    let re = if full {
        compiled(&format!(r"\A(?:{source})\z"))?
    } else {
        compiled(source)?
    };
    Ok(re.find(text).map(|m| {
        let start = text[..m.start()].chars().count() as i64;
        (
            m.as_str().into(),
            start,
            start + m.as_str().chars().count() as i64,
        )
    }))
}

pub fn finditer(source: &str, text: &str) -> Result<Vec<Hit>, String> {
    let re = compiled(source)?;
    let (mut byte, mut offset) = (0, 0);
    Ok(re
        .find_iter(text)
        .map(|m| {
            let start = offset + text[byte..m.start()].chars().count() as i64;
            offset = start + m.as_str().chars().count() as i64;
            byte = m.end();
            (m.as_str().into(), start, offset)
        })
        .collect())
}

pub fn findall(source: &str, text: &str) -> Result<Vec<String>, String> {
    let re = compiled(source)?;
    if re.captures_len() != 1 {
        return Err("findall requires a pattern without capturing groups".into());
    }
    Ok(re.find_iter(text).map(|m| m.as_str().to_owned()).collect())
}

pub fn split(source: &str, text: &str) -> Result<Vec<String>, String> {
    let re = compiled(source)?;
    if re.captures_len() != 1 {
        return Err("split requires a pattern without capturing groups".into());
    }
    Ok(re.split(text).map(str::to_owned).collect())
}

pub fn sub(source: &str, repl: &str, text: &str) -> Result<String, String> {
    let re = compiled(source)?;
    Ok(re.replace_all(text, regex::NoExpand(repl)).into_owned())
}
