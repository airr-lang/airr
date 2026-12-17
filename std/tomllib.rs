//! Preserve TOML data types, including dates, infinities, and NaNs.
use std::sync::Arc;
use toml::Value;

#[derive(Clone)]
pub struct Node(Arc<Value>);

impl std::fmt::Debug for Node {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

pub fn read_path(path: &str) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))
}

pub fn loads(text: &str) -> Result<Node, String> {
    toml::from_str::<toml::Table>(text)
        .map(|table| Node(Arc::new(Value::Table(table))))
        .map_err(|e| e.to_string())
}

impl Node {
    pub fn get(&self, key: &str) -> Option<Node> {
        self.0.get(key).cloned().map(|value| Node(Arc::new(value)))
    }

    pub fn at(&self, index: i64) -> Option<Node> {
        self.0
            .get(usize::try_from(index).ok()?)
            .cloned()
            .map(|value| Node(Arc::new(value)))
    }

    pub fn value(&self) -> &Value {
        &self.0
    }

    pub fn keys(&self) -> Vec<String> {
        self.0
            .as_table()
            .into_iter()
            .flat_map(|t| t.keys().cloned())
            .collect()
    }
}
