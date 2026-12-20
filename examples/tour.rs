// Rust companion to tour.airr. Run with cargo run --no-default-features --example tour
// Check each example with cargo test --no-default-features --example tour

// 01 Orders. Count quantities of two or more at 12 per unit. Expect 8 units, total 96.
// The shortest equivalent is fn main() { println!("{}", 8 * 12); }
// Returning Result lets ? propagate errors.
// println! may panic if the write fails.
fn main() -> Result<(), SaleError> {
    let mut qty: Vec<i64> = vec![3, 1, 2];
    add_order(&mut qty, 3);
    let units = qty.into_iter().filter(|n| *n >= 2).sum::<i64>();
    let amount = bill(units, 12)?;
    println!("{units} units, total {amount}");
    Ok(())
}

// Pass a mutable reference explicitly. Method calls borrow the receiver automatically.
// push may panic if the vector exceeds its capacity limit.
fn add_order(qty: &mut Vec<i64>, n: i64) {
    qty.push(n);
}

// 02 Represent recoverable errors as values.
#[derive(Debug, PartialEq)]
pub enum SaleError {
    Negative(i64),
    Overflow,
}

fn bill(qty: i64, price: i64) -> Result<i64, SaleError> {
    if qty < 0 {
        return Err(SaleError::Negative(qty));
    }
    match qty.checked_mul(price) {
        Some(amount) => Ok(amount),
        None => Err(SaleError::Overflow),
    }
}

#[test]
fn errors() {
    assert_eq!(bill(2, 12), Ok(24));
    assert_eq!(bill(-1, 12), Err(SaleError::Negative(-1)));
    assert_eq!(bill(i64::MAX, 2), Err(SaleError::Overflow));
    let fallback = bill(-1, 12).unwrap_or(0);
    assert_eq!(fallback, 0);
}

// 03 Bindings, scope and destructuring.
#[test]
fn bindings() {
    let (price, qty) = (12, 3);
    let mut paid = 50;
    let before = paid;
    paid = before - price * qty;
    let label = if paid > 0 { "change" } else { "paid" };
    assert_eq!((label, before, paid), ("change", 50, 14));
    // Here let paid = 0 would shadow the earlier binding.
    let change = &mut paid;
    *change = 10;
    assert_eq!(paid, 10);
    paid = 5;
    assert_eq!(paid, 5); // The mutable borrow has ended.
}

// 04 Numbers, booleans, characters, strings and the unit value.
#[test]
fn scalars() {
    let open = true;
    let closed = false;
    let ratio: f64 = 5.0 / 2.0;
    assert!(open && !closed && ratio == 2.5);
    assert_eq!(ratio as i32, 2); // Float-to-integer casts truncate toward zero.
    assert_eq!(300_u16 as u8, 44); // Narrowing keeps the low bits.
    assert_eq!((-5 / 2, -5 % 2), (-2, -1));
    assert_eq!((1 << 3) | 2, 10);
    assert!(f64::INFINITY > 0.0 && f64::NEG_INFINITY < 0.0);
    assert!(f64::NAN.is_nan());
    let city = "☀☁";
    let text: String = format!("{city}★");
    assert_eq!(text.chars().next(), Some('☀'));
    assert_eq!((city.len(), city.chars().count()), (6, 2));
    let done: Option<()> = Some(());
    assert_ne!(done, None);
}

// 05 Vectors, arrays and ranges. Indices start at zero. The upper bound is exclusive.
#[test]
fn vectors() {
    let mut v = vec![30, 20, 10];
    let fixed = [1, 2, 3];
    let empty: Vec<i32> = vec![];
    assert_eq!(empty, vec![]);
    v[0] = fixed[0];
    let saved = v[0..2].to_vec();
    let tail = &mut v[1..3];
    tail.sort();
    assert_eq!(v, vec![1, 10, 20]);
    assert_eq!(saved, vec![1, 20]);
    assert_eq!(v.get(3), None);
    // Use clone to copy the entire vector.
}

// 06 Moves, clones and local references.
#[test]
fn ownership() {
    let source = vec![0; 3];
    let mut owned = source;
    let backup = owned.clone();
    let cell = &mut owned[0];
    *cell = 7;
    assert_eq!((owned[0], backup[0]), (7, 0));
}

// 07 Return a reference. Use 'static for static data and 'a to relate the inputs to the result.
pub fn unit_label() -> &'static str {
    "rpm"
}

pub fn larger<'a>(a: &'a i64, b: &'a i64) -> &'a i64 {
    if a >= b { a } else { b }
}

pub fn slot(x: &mut i64) -> &mut i64 {
    x
}

#[test]
fn origins() {
    let unit: &'static str = unit_label();
    assert_eq!(unit, "rpm");
    let mut a = 1;
    let b = 2;
    let best = larger(&a, &b);
    let saved = *best;
    let writable = slot(&mut a);
    *writable = 3;
    assert_eq!((saved, a), (2, 3));
}

// 08 Write to disjoint slices together. The iterator lends a different element each time.
#[test]
fn separate_places() {
    let mut v = vec![1, 2, 3, 4];
    let (left, right) = v.split_at_mut(2);
    // split_at_mut guarantees that the two ranges do not overlap.
    std::mem::swap(&mut left[0], &mut right[0]);
    let mut it = v.iter_mut();
    if let (Some(a), Some(b)) = (it.next(), it.next()) {
        *a = 9;
        *b = 8;
    }
    assert_eq!(v, vec![9, 8, 1, 4]);
    // Growing the vector may move its storage. Finish using old references first.
}

#[test]
fn cursors() {
    let mut v = [1, 2, 3];
    let mut it = 0..v.len();
    let mut twin = it.clone(); // Clone the range of indices. IterMut itself cannot be cloned.
    if let Some(a) = it.next() {
        v[a] = 4;
    }
    if let Some(b) = twin.next() {
        assert_eq!(v[b], 4);
        v[b] = 5;
    }
    for i in 0..v.len() - 1 {
        let w = &mut v[i..i + 2];
        w[1] = w[0];
    }
    assert_eq!(v, [5, 5, 5]);
}

// 09 Structs, methods and partial moves.
#[derive(Clone)]
pub struct Order {
    pub shop: String,
    qty: i64,
}

impl Order {
    pub fn set_qty(&mut self, n: i64) {
        self.qty = n;
    }
}

#[test]
fn fields() {
    let mut order = Order {
        shop: "☀★".to_owned(),
        qty: 2,
    };
    order.set_qty(3);
    let shop = order.shop;
    assert_eq!(order.qty, 3);
    order.shop = shop;
    assert_eq!(order.units(), 3);
    assert_eq!(count(&order), dynamic(&order));
    assert_eq!(Count::units(&order), 3);
}

#[test]
fn callable_field() {
    struct Rule {
        apply: fn(i64) -> i64,
    }
    let rule = Rule { apply: clamp_qty };
    assert_eq!((rule.apply)(-3), 0);
}

// 10 Traits, associated types, static dispatch and dynamic dispatch.
pub trait Count {
    type Output;
    fn units(&self) -> Self::Output;
}

impl Count for Order {
    type Output = i64;
    fn units(&self) -> i64 {
        self.qty
    }
}

pub fn count<T>(item: &T) -> T::Output
where
    T: Count,
{
    item.units()
}

pub fn dynamic(item: &dyn Count<Output = i64>) -> i64 {
    item.units()
}

// The returned object can borrow text for the lifetime 'a.
pub fn boxed_text<'a>(text: &'a str) -> Box<dyn Count<Output = usize> + 'a> {
    struct Excerpt<'s> {
        text: &'s str,
    }
    impl Count for Excerpt<'_> {
        type Output = usize;
        fn units(&self) -> usize {
            self.text.len()
        }
    }
    Box::new(Excerpt { text })
}

#[test]
fn boxed_borrow() {
    let title = "☀★".to_owned();
    let view = boxed_text(&title);
    assert_eq!(view.as_ref().units(), 6);
    // Omitting + 'a here would make the object lifetime default to 'static.
}

// 11 Generics, fixed-size arrays, patterns and control flow.
pub fn head<T: Copy, const N: usize>(xs: &[T; N]) -> Option<T> {
    xs.first().copied()
}

#[test]
fn patterns() {
    let values = [Some(3), None, Some(0), Some(5)];
    assert_eq!(head(&values), Some(Some(3)));
    let mut kept = vec![];
    for value in values {
        let Some(n) = value else { continue };
        match n {
            0 => break,
            _ => kept.push(n),
        }
    }
    assert_eq!(kept, vec![3]);
}

// 12 Lazy iteration, closures and explicit collection.
pub fn multiplier(rate: i64) -> impl Fn(i64) -> i64 {
    move |n: i64| n.saturating_mul(rate)
}

#[test]
fn pipeline() {
    let scale = multiplier(2);
    let input = vec![3, 1, 2];
    let mut rows: Vec<_> = input.into_iter().map(scale).collect();
    let mut total = 0_i64;
    while let Some(n) = rows.pop() {
        total = total.saturating_add(n);
    }
    assert_eq!(total, 12);
}

#[test]
fn captures() {
    let mut total = 0_i64;
    let add = |n: i64| total = total.saturating_add(n);
    vec![1, 2, 3].into_iter().for_each(add);
    assert_eq!(total, 6);
    let sum = (1..=3).fold(0_i64, i64::saturating_add);
    assert_eq!(sum, 6);
}

// 13 Modules, visibility, imports and Rust interop.
pub mod pricing {
    pub const FLOOR: i64 = 10;
}

// Rust measures string length in UTF-8 bytes.
pub use pricing::FLOOR;

#[test]
fn imports() {
    use std::cmp::max as higher;
    use std::collections::HashMap;
    let mut prices = HashMap::new();
    prices.insert("☀★", higher(8, FLOOR));
    assert_eq!(prices.get("☀★").copied(), Some(10));
    assert_eq!("☀".len(), 3);
}

// 14 Move ownership across threads. The scope waits for its child threads.
#[test]
fn threads() {
    use std::thread;
    let mut stock = 0;
    thread::scope(|s| {
        s.spawn(|| stock = 4);
    });
    assert_eq!(stock, 4);
    let name = "☀★".to_owned();
    let handle = thread::spawn(move || name.len());
    assert_eq!(handle.join().ok(), Some(6));
}

// 15 Parallel collection preserves order. Reduction may regroup terms. Moving across threads requires Send, sharing requires Sync.
#[test]
fn parallel() {
    use rayon::prelude::*;
    let qty = vec![3_i64, 1, 2];
    let prices: Vec<_> = qty.par_iter().map(|n| n.saturating_mul(12)).collect();
    assert_eq!(prices, vec![36, 12, 24]);
    let max = prices.par_iter().copied().reduce(|| 0, i64::max);
    assert_eq!(max, 36);
}

// 16 The await keyword is reserved. Name the future pending and wait with future.await.
async fn unit_price() -> Result<i64, SaleError> {
    Ok(12)
}

pub async fn checkout(qty: i64) -> Result<i64, SaleError> {
    let pending = unit_price();
    let price = pending.await?;
    bill(qty, price)
}

#[test]
fn checkout_total() {
    use std::task::{Context, Poll, Waker};
    let mut pending = std::pin::pin!(checkout(8));
    let mut ctx = Context::from_waker(Waker::noop());
    assert_eq!(pending.as_mut().poll(&mut ctx), Poll::Ready(Ok(96)));
}

// 17 Type aliases, borrowed fields and variance.
use std::cell::Cell;
use std::marker::PhantomData;

pub type Covariant<T> = PhantomData<T>;
pub type Contravariant<T> = PhantomData<fn(T)>;
pub type Invariant<T> = PhantomData<Cell<T>>;

pub struct Pair<'a, 'b, T> {
    pub left: &'a T,
    pub right: &'b T,
}

pub fn swap_pair<'a, 'b, T>(p: Pair<'a, 'b, T>) -> Pair<'b, 'a, T> {
    Pair {
        left: p.right,
        right: p.left,
    }
}

#[test]
fn bits() {
    let n = 7_u8;
    // count_ones counts the set bits.
    let ones: i64 = i64::from(n.count_ones());
    assert_eq!(ones, 3);
}

// 18 Conditional compilation, tests and floating-point tolerances.
#[cfg(test)]
#[test]
fn rounding() {
    let x = 0.1_f64 + 0.2;
    assert!((x - 0.3).abs() <= 1e-12);
    assert!((x - 0.3).abs() <= 1e-12 * x.abs().max(0.3));
    assert!(x.to_bits().abs_diff(0.3_f64.to_bits()) <= 1);
}

// 19 Heap allocation, shared ownership and cleanup at scope exit.
#[test]
fn handles() {
    use std::sync::{Arc, Mutex};
    let price = Box::new(12);
    let stock = Arc::new(Mutex::new(2));
    let shared = Arc::clone(&stock);
    if let Ok(mut guard) = shared.lock() {
        let value = &mut *guard;
        *value = 3; // Leaving the scope releases the lock.
    }
    assert!(stock.lock().is_ok_and(|g| *g == 3));
    let unit = *price;
    assert_eq!(unit, 12);
}

// 20 Compute the same table query in Rust using one vector per column.
// Each array represents one column.
#[test]
fn sales() {
    let shops = ["A", "B", "A"];
    let qty = [2, 1, 3];
    let mut price = [10, 10, 10];
    price.fill(12);
    let revenue = [0, 1, 2].map(|i| qty[i] * price[i]);
    let limit = 2;
    let mut totals = std::collections::BTreeMap::new();
    for i in 0..qty.len() {
        if qty[i] >= limit {
            *totals.entry(shops[i]).or_insert(0) += revenue[i];
        }
    }
    assert_eq!(totals["A"], 60);
    let mut by = [1; 3];
    by.fill(0);
    let amount = totals;
    assert_eq!(amount["A"], 60);
}

// 21 Use Option for missing data. Some(NaN) still contributes to the sum.
#[test]
fn missing_values() {
    let values = [Some(2.0), None, Some(f64::NAN)];
    let known = values.into_iter().flatten();
    let sum: f64 = known.sum();
    assert!(sum.is_nan());
}

// 22 Tensors, automatic differentiation and tiles. Check the results on the CPU.
// Map over each array without changing its shape.
#[cfg(test)]
fn square_tile<const N: usize>(x: [f64; N]) -> [f64; N] {
    let square = |v: f64| v * v;
    x.map(square)
}

#[test]
fn tensors() {
    let x = [2.0_f64, 3.0];
    let square = square_tile(x);
    assert_eq!(square, [4.0, 9.0]);
    let gradient = x.map(|v| 2.0 * v);
    assert_eq!(gradient, [4.0, 6.0]);
}

// 23 Compile-time checks and exports.
const WIDTH: usize = 4;
const _: () = assert!(WIDTH.is_power_of_two());

// Rust callers use the typed interface directly.
// This function needs no heap allocation.
// The result depends only on n and the function has no side effects.
pub fn clamp_qty(n: i64) -> i64 {
    n.max(0)
}
