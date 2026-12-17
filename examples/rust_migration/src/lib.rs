pub fn symbol(line: &str) -> &str {
    line.split(',').next().unwrap_or_default()
}

pub async fn price(symbol: &str) -> Result<i64, String> {
    match symbol {
        "AIR" => Ok(21),
        _ => Err(format!("unknown symbol {symbol}")),
    }
}
