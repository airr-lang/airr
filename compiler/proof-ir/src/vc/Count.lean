import Init

-- Length-indexed prefix of a total array. Only the logical indices
-- [0, n) enter the count. No executable equality on elements is needed.
namespace Sequence

variable {α : Type}

def selectAfter (i j : Nat) (x old : α) : α := if j = i then x else old

-- The two update rules for the pointwise VC balance. The key can encode
-- any integer, and w can be the indicator for any whole element.
theorem unchanged (i j x : Nat) : selectAfter i j x x = x := ite_self _

theorem same (x : Nat) : x = x := rfl

theorem join (x y z : Nat) (hx : x = z) (hy : y = z) : x = y := hx.trans hy.symm

def balanced (w : Nat → Nat) (a b c d : Nat) : Prop :=
  Nat.add (w a) (w b) = Nat.add (w c) (w d)

theorem parallel (w : Nat → Nat) (a b c d : Nat) (ha : a = c) (hb : b = d) :
    balanced w a b c d := by
  cases ha
  cases hb
  rfl

theorem crossed (w : Nat → Nat) (a b c d : Nat) (ha : a = d) (hb : b = c) :
    balanced w a b c d := by
  cases ha
  cases hb
  exact Nat.add_comm _ _

def put (xs : Nat → α) (i : Nat) (x : α) (k : Nat) : α :=
  selectAfter i k x (xs k)

def swap (xs : Nat → α) (i j : Nat) : Nat → α :=
  put (put xs i (xs j)) j (xs i)

variable [DecidableEq α]

def hit (x z : α) : Nat := if x = z then 1 else 0

def count (xs : Nat → α) (z : α) : Nat → Nat :=
  Nat.rec 0 (fun k c => c + hit (xs k) z)

theorem count_before (xs : Nat → α) (z x : α) (i n : Nat) (h : n ≤ i) :
    count (put xs i x) z n = count xs z n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have step : put xs i x k = xs k := ite_eq_right (Nat.ne_of_lt h)
    change count (put xs i x) z k + hit (put xs i x k) z = count xs z k + hit (xs k) z
    rw [ih (Nat.le_of_succ_le h), step]

theorem count_put (xs : Nat → α) (z x : α) (i n : Nat) (h : i < n) :
    count (put xs i x) z n + hit (xs i) z = count xs z n + hit x z := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i h)
  | succ k ih =>
    change count (put xs i x) z k + hit (put xs i x k) z + hit (xs i) z =
      count xs z k + hit (xs k) z + hit x z
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inr e =>
      subst k
      have step : put xs i x i = x := ite_eq_left rfl
      rw [count_before xs z x i i (Nat.le_refl i), step, Nat.add_right_comm]
    | inl lt =>
      have step : put xs i x k = xs k := ite_eq_right (Nat.ne_of_gt lt)
      rw [step, Nat.add_right_comm, ih lt, Nat.add_right_comm]

theorem cancel {a b k : Nat} (h : a + k = b + k) : a = b := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (congrArg Nat.pred h)

theorem count_swap (xs : Nat → α) (z : α) (i j n : Nat) (hi : i < n) (hj : j < n) :
    count (swap xs i j) z n = count xs z n := by
  have keep : put xs i (xs j) j = xs j := by
    unfold put selectAfter
    exact ite_self _
  have second := count_put (put xs i (xs j)) z (xs i) j n hj
  rw [keep, count_put xs z (xs j) i n hi] at second
  exact cancel second

def permutation (xs ys : Nat → α) (n : Nat) : Prop :=
  ∀ z, count xs z n = count ys z n

theorem permute (xs : Nat → α) (i j n : Nat) (hi : i < n) (hj : j < n) :
    permutation xs (swap xs i j) n :=
  fun z => (count_swap xs z i j n hi hj).symm

end Sequence

