#[cfg(feature = "compiler")]
pub(crate) fn triple() -> &'static str {
    use std::sync::LazyLock;
    static TRIPLE: LazyLock<String> = LazyLock::new(|| target_lexicon::HOST.to_string());
    &TRIPLE
}

#[allow(
    unexpected_cfgs,
    reason = "nightly rustc exposes additional target predicates"
)]
const TARGET_CFG: &[(&str, Option<&str>)] = airr_embed::target_cfg!();

pub(super) fn enabled(key: &str, value: Option<&str>) -> bool {
    TARGET_CFG.contains(&(key, value))
}
