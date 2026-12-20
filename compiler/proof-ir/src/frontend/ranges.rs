//! Shared descriptions for the nine Std interval types. Legacy.Range is
//! separate because a stride needs evidence that it is strictly positive.
use super::ProofPath;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Bound {
    Closed,
    Open,
    Unbounded,
}

pub(crate) struct Interval {
    pub name: &'static str,
    pub marker: &'static str,
    pub path: &'static str,
    pub lower: Bound,
    pub upper: Bound,
}

macro_rules! intervals {
    ($($name:ident: $lo:ident, $hi:ident;)*) => {
        pub(crate) const INTERVALS: &[Interval] = &[$(Interval {
            name: stringify!($name),
            marker: concat!("#", stringify!($name)),
            path: concat!("Std.", stringify!($name)),
            lower: Bound::$lo,
            upper: Bound::$hi,
        }),*];
    }
}

intervals! {
    Rcc: Closed, Closed;
    Rco: Closed, Open;
    Rci: Closed, Unbounded;
    Roc: Open, Closed;
    Roo: Open, Open;
    Roi: Open, Unbounded;
    Ric: Unbounded, Closed;
    Rio: Unbounded, Open;
    Rii: Unbounded, Unbounded;
}

impl ProofPath {
    pub(crate) const RANGE: &'static str = "#Range";
    pub(crate) const SLICE: &'static str = "#Slice";

    pub(crate) fn interval(&self) -> Option<&'static Interval> {
        if !self.text.starts_with("#R") && !self.text.starts_with('R') {
            return None;
        }
        let name = self.text.split_once("::").map(|(name, _)| name);
        INTERVALS
            .iter()
            .find(|r| self.text == r.marker || name == Some(r.name))
    }

    pub(crate) fn slice_family(&self) -> Option<&'static str> {
        match self.text.as_str() {
            Self::SLICE => Some("Std.Slice"),
            Self::RANGE => Some("Std.Legacy.Range"),
            _ => self
                .interval()
                .filter(|r| self.text == r.marker)
                .map(|r| r.path),
        }
    }

    pub(crate) fn is_range_operation(&self) -> bool {
        match self.text.as_str() {
            "Range::mk" | "Range::start" | "Range::stop" | "Range::step" | "Range::step_pos"
            | "Range::size" | "Range::mem" | "Slice::mk" | "Slice::data" | "Slice::slice"
            | "Slice::size" => true,
            _ => {
                self.interval().is_some()
                    && self
                        .text
                        .split_once("::")
                        .is_some_and(|(_, op)| matches!(op, "mk" | "lower" | "upper"))
            }
        }
    }

    // Module aliases are allowed, but a user-defined struct with the same
    // spelling cannot supply the fields of the standard type.
    pub fn standard_range_family(&self) -> Option<&'static str> {
        match self.text.as_str() {
            Self::RANGE => Some("Range"),
            Self::SLICE => Some("Slice"),
            _ if self.text.starts_with("Range::") && self.is_range_operation() => Some("Range"),
            _ if self.text.starts_with("Slice::") && self.is_range_operation() => Some("Slice"),
            _ => self
                .interval()
                .filter(|r| self.text == r.marker || self.is_range_operation())
                .map(|r| r.name),
        }
    }
}
