import Mathlib.Basic.Real.Basic

-- Monomorphic names for the standard operations. Keep the type itself
-- definitionally identical to Mathlib's Real, including in exported claims.
namespace AirRReal

def ofNat (n : Nat) : Real := n
def add (x y : Real) : Real := x + y
def mul (x y : Real) : Real := x * y
def sub (x y : Real) : Real := x - y
noncomputable def div (x y : Real) : Real := x / y
def neg (x : Real) : Real := -x
def pow (x : Real) (n : Nat) : Real := x ^ n
def le (x y : Real) : Prop := x ≤ y
def lt (x y : Real) : Prop := x < y

theorem pow_zero (x : Real) : pow x 0 = ofNat 1 := by
  simp [pow, ofNat]
theorem pow_succ (x : Real) (n : Nat) :
    pow x n.succ = mul (pow x n) x := _root_.pow_succ x n
theorem pow_two (x : Real) : pow x 2 = mul x x := _root_.pow_two x
theorem mul_assoc (x y z : Real) : mul (mul x y) z = mul x (mul y z) :=
  _root_.mul_assoc x y z
theorem add_assoc (x y z : Real) : add (add x y) z = add x (add y z) :=
  _root_.add_assoc x y z
theorem add_comm (x y : Real) : add x y = add y x := _root_.add_comm x y
theorem one_add_one : add (ofNat 1) (ofNat 1) = ofNat 2 := by
  simp [add, ofNat, one_add_one_eq_two]
theorem mul_one (x : Real) : mul x (ofNat 1) = x := by simp [mul, ofNat]
theorem one_mul (x : Real) : mul (ofNat 1) x = x := by simp [mul, ofNat]
theorem zero_mul (x : Real) : mul (ofNat 0) x = ofNat 0 := by simp [mul, ofNat]
theorem add_zero (x : Real) : add x (ofNat 0) = x := by simp [add, ofNat]
theorem sub_self (x : Real) : sub x x = ofNat 0 := by simp [sub, ofNat]
theorem div_one (x : Real) : div x (ofNat 1) = x := by simp [div, ofNat]
theorem neg_neg (x : Real) : neg (neg x) = x := _root_.neg_neg x
theorem add_mul (x y z : Real) : mul (add x y) z = add (mul x z) (mul y z) :=
  _root_.add_mul x y z
theorem mul_add (x y z : Real) : mul x (add y z) = add (mul x y) (mul x z) :=
  _root_.mul_add x y z
theorem ofNat_succ (n : Nat) : ofNat n.succ = add (ofNat n) (ofNat 1) := by
  simp [ofNat, add]
theorem ofNat_nonneg (n : Nat) : le (ofNat 0) (ofNat n) := by
  simp [le, ofNat]
theorem sq_nonneg (x : Real) : le (ofNat 0) (mul x x) := by
  simpa [le, ofNat, mul] using mul_self_nonneg x
theorem le_refl (x : Real) : le x x := _root_.le_refl x
theorem le_trans {x y z : Real} (h : le x y) (k : le y z) : le x z :=
  _root_.le_trans h k
theorem le_of_lt {x y : Real} (h : lt x y) : le x y := _root_.le_of_lt h
theorem pos_add_of_neg_lt {x y : Real} (h : lt (neg x) y) : lt (ofNat 0) (add x y) := by
  simpa [lt, ofNat, add, _root_.add_comm] using (neg_lt_iff_pos_add.mp h : 0 < y + x)
theorem nonneg_of_neg_le {x y : Real} (h : le (neg x) y) : le (ofNat 0) (add x y) := by
  simpa [le, ofNat, add] using (neg_le_iff_add_nonneg'.mp h : 0 ≤ x + y)
theorem mul_nonneg {x y : Real} (h : le (ofNat 0) x) (k : le (ofNat 0) y) :
    le (ofNat 0) (mul x y) := by
  simp only [le, ofNat, Nat.cast_zero, mul] at *
  exact _root_.mul_nonneg h k
theorem le_add_of_nonneg_right (x : Real) {y : Real} (h : le (ofNat 0) y) :
    le x (add x y) := by
  simp only [le, ofNat, Nat.cast_zero, add] at *
  exact _root_.le_add_of_nonneg_right h
theorem mul_le_mul_of_nonneg_right {x y z : Real} (h : le x y) (hz : le (ofNat 0) z) :
    le (mul x z) (mul y z) := by
  simp only [le, ofNat, Nat.cast_zero, mul] at *
  exact _root_.mul_le_mul_of_nonneg_right h hz
theorem mul_lt_mul_of_pos_left {x y z : Real} (h : lt x y) (hz : lt (ofNat 0) z) :
    lt (mul z x) (mul z y) := by
  simp only [lt, ofNat, Nat.cast_zero, mul] at *
  exact _root_.mul_lt_mul_of_pos_left h hz
theorem le_or_gt (x y : Real) : le x y ∨ lt y x := _root_.le_or_gt x y
theorem not_lt_of_ge {x y : Real} (h : le y x) (k : lt x y) : False :=
  _root_.not_lt_of_ge h k

theorem one_add_mul (x y : Real) : mul (add (ofNat 1) x) y = add y (mul x y) := by
  rw [add_mul, one_mul]
theorem mul_one_add (x y : Real) : mul x (add (ofNat 1) y) = add x (mul x y) := by
  rw [mul_add, mul_one]
theorem lt_of_lt_of_eq {x y z : Real} (h : lt x y) (e : y = z) : lt x z := e ▸ h

-- A finite sum includes both endpoints. These are its two computation rules.
def sum_from_zero (f : Nat → Real) (n : Nat) : Real :=
  Nat.rec (f 0) (fun k acc => add acc (f k.succ)) n
theorem sum_from_zero_base (f : Nat → Real) : sum_from_zero f 0 = f 0 := rfl
theorem sum_from_zero_step (f : Nat → Real) (k : Nat) :
    sum_from_zero f k.succ = add (sum_from_zero f k) (f k.succ) := rfl

end AirRReal
