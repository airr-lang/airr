-- Read beside aesop.airr. Run with Aesop on LEAN_PATH.
-- lean -o WindowRules.olean WindowRules.lean
-- LEAN_PATH=.:$LEAN_PATH lean aesop.lean
import WindowRules

-- 1. Ask for the steps that handle both alternatives.
theorem flip_choice (P Q : Prop)
    (h : P ∨ Q)
    : Q ∨ P := by
  aesop?

-- 2. Supply one rule for this call. The middle index is n.
theorem read (i n size : Nat)
    (inside : i < n)
    (fits : n ≤ size)
    : i < size := by
  aesop (add unsafe 50% apply Nat.lt_of_lt_of_le)

-- 3. Give the same reasoning a name in a rule set.
@[aesop unsafe 50% apply (rule_sets := [windows])]
theorem window_bound {i n size : Nat}
    (inside : i < n)
    (fits : n ≤ size)
    : i < size := by
  exact Nat.lt_of_lt_of_le inside fits

-- Select the rule set declared in WindowRules.lean.
theorem access (i stop capacity : Nat)
    (active : i < stop)
    (fits : stop ≤ capacity)
    : i < capacity := by
  aesop? (rule_sets := [windows])

-- 4. Split on n. Only the successor case can use the induction hypothesis.
theorem start_at_zero (n : Nat)
    : 0 + n = n := by
  induction n <;> aesop
