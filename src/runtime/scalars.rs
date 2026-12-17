use crate::value::{BigOp, RegexOp};
use num_bigint::{BigInt, Sign};

pub(super) fn bigint(op: BigOp, numbers: &mut Vec<BigInt>, args: &[u64]) -> u64 {
    let a = &numbers[args[0] as usize];
    let value = match op {
        BigOp::Neg => -a,
        _ => {
            let b = &numbers[args[1] as usize];
            match op {
                BigOp::Add => a + b,
                BigOp::Sub => a - b,
                BigOp::Mul => a * b,
                BigOp::Div => a / b,
                BigOp::Rem => a % b,
                BigOp::Eq => return u64::from(a == b),
                BigOp::Ne => return u64::from(a != b),
                BigOp::Lt => return u64::from(a < b),
                BigOp::Le => return u64::from(a <= b),
                BigOp::Gt => return u64::from(a > b),
                BigOp::Ge => return u64::from(a >= b),
                _ => unreachable!("checked integer operation"),
            }
        }
    };
    numbers.push(value);
    (numbers.len() - 1) as u64
}

pub(super) fn zero(n: &BigInt) -> bool {
    n.sign() == Sign::NoSign
}

pub(super) fn replace(op: RegexOp, re: &regex::Regex, source: &str, replacement: &str) -> String {
    match op {
        RegexOp::Replace => re.replace(source, replacement),
        RegexOp::ReplaceAll => re.replace_all(source, replacement),
        _ => unreachable!(),
    }
    .into_owned()
}
