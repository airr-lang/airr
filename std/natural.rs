//! Runtime representation of the standard natural numbers.
use num_bigint::BigUint;
use std::fmt;

#[derive(Default, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Nat(BigUint);

impl Nat {
    pub fn from_index(index: i64) -> Self {
        Self(u64::try_from(index).expect("negative Nat index").into())
    }

    pub fn decimal(digits: &str) -> Self {
        Self(digits.parse().expect("checked Nat literal"))
    }

    pub fn tag(&self) -> i64 {
        i64::from(self.0.bits() != 0)
    }

    pub fn is_even(&self) -> bool {
        !self.0.bit(0)
    }

    pub fn to_index(&self) -> usize {
        usize::try_from(&self.0).expect("checked Nat index exceeds usize")
    }

    pub fn succ(&self) -> Self {
        Self(&self.0 + 1u32)
    }

    pub fn pred(&self) -> Self {
        if self.tag() == 0 {
            Self::default()
        } else {
            Self(&self.0 - 1u32)
        }
    }

    pub fn plus(&self, rhs: &Self) -> Self {
        Self(&self.0 + &rhs.0)
    }

    pub fn times(&self, rhs: &Self) -> Self {
        Self(&self.0 * &rhs.0)
    }

    pub fn modulo(&self, rhs: &Self) -> Self {
        if rhs.tag() == 0 {
            self.clone()
        } else {
            Self(&self.0 % &rhs.0)
        }
    }

    pub fn minus(&self, rhs: &Self) -> Self {
        if self < rhs {
            Self::default()
        } else {
            Self(&self.0 - &rhs.0)
        }
    }
}

impl fmt::Display for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl fmt::Debug for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
