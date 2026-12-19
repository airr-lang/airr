-- Read beside tour.airr. Run from this file's directory.
-- lean tour.lean


-- 1. A named premise can prove the goal directly.
theorem keep (P : Prop)
    (h : P)
    : P
    := by
  exact h


-- 2. Reflexivity also works after computation.
theorem equal_sum
    : 2 + 3 = 5
    := by
  rfl


-- 3. Apply a theorem with the first premise already supplied.
theorem read_a (i n len_a : Nat)
    (active : i < n)
    (ha : n ≤ len_a)
    : i < len_a
    := by
  apply Nat.lt_of_lt_of_le active
  exact ha


-- Inspect the remaining goal, then try removing exact ha.
-- The goal on line 27 is n ≤ len_a.

-- 4. Reuse the proof without repeating the steps.
theorem lookup (i n size : Nat)
    (inside : i < n)
    (fits : n ≤ size)
    : i < size
    :=
  read_a i n size inside fits


-- 5. Let a strategy close the first goal, then supply the second proof.
theorem mixed (i n size : Nat)
    (inside : i < n)
    (fits : n ≤ size)
    : i < size
    := by
  apply read_a i n size
  assumption
  exact fits


-- Compare the two goals before assumption with the one before exact.

-- 6. Name an intermediate result. A failed search leaves the goal open.
theorem extend_bound (i n m cap : Nat)
    (inside : i < n)
    (fits : n ≤ m)
    : m ≤ cap → i < cap
    := by
  intro last
  have bound : i < m := Nat.lt_of_lt_of_le inside fits
  try assumption
  apply Nat.lt_of_lt_of_le bound
  exact last


-- 7. Rewrite using an equality before finishing with a local premise.
theorem move_bound (x y n : Nat)
    (same : x = y)
    (small : y < n)
    : x < n
    := by
  rw [same]
  exact small


-- 8. Reverse a rewrite and simplify addition by zero.
theorem align (x y : Nat)
    (same : x = y)
    : y + 0 = x
    := by
  simp [← same]
-- All examples use Lean Init.

-- 9. Split a natural number into zero and successor.
theorem right_zero (n : Nat)
    : n + 0 = n
    := by
  cases n with
  | zero => rfl
  | succ k => rfl



-- 10. Only the successor branch receives the induction hypothesis.
theorem zero_add (n : Nat)
    : 0 + n = n
    := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, ih]



-- The successor step can also use simp only [Nat.add_succ, ih].
