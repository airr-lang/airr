use uuid::Uuid;
pub type Parts = (String, String, Vec<u8>, i64);
pub fn parts(id: Uuid) -> Parts {
    (
        id.hyphenated().to_string(),
        id.simple().to_string(),
        id.as_bytes().to_vec(),
        id.get_version_num() as i64,
    )
}
pub fn parse(text: &str) -> Result<Parts, String> {
    Uuid::parse_str(text).map(parts).map_err(|e| e.to_string())
}
pub fn generate(time_ordered: bool) -> Parts {
    parts(if time_ordered {
        Uuid::now_v7()
    } else {
        Uuid::new_v4()
    })
}
