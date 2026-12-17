import Count

namespace Sequence
variable {α : Type}

def agrees (xs ys : Nat → α) (m : Nat) : Prop :=
  ∀ i, i < m → xs i = ys i

theorem reborrow (xs ys : Nat → α) (m k : Nat) (a : agrees xs ys m) (h : k ≤ m) :
    agrees xs ys k :=
  fun i hi => a i (Nat.lt_of_lt_of_le hi h)

theorem compare (xs ys : Nat → α) (m i j : Nat) (a : agrees xs ys m)
    (hi : i < m) (hj : j < m) (le : α → α → Bool) :
    le (xs i) (xs j) = le (ys i) (ys j) := by
  rw [a i hi, a j hj]

theorem putSame (xs ys : Nat → α) (m i : Nat) (x y : α) (a : agrees xs ys m) (e : x = y) :
    agrees (put xs i x) (put ys i y) m := by
  intro k hk
  unfold put
  rw [a k hk, e]

theorem swapSame (xs ys : Nat → α) (m i j : Nat) (a : agrees xs ys m)
    (hi : i < m) (hj : j < m) : agrees (swap xs i j) (swap ys i j) m :=
  putSame _ _ _ _ _ _ (putSame _ _ _ _ _ _ a (a j hj)) (a i hi)

-- Reborrowing [0,m) keeps the coordinate of every element. A swap
-- inside it leaves every other slot of the allocation unchanged.
theorem outside (xs : Nat → α) (i j m k : Nat) (hi : i < m) (hj : j < m) (hk : m ≤ k) :
    swap xs i j k = xs k := by
  have a : put xs i (xs j) k = xs k := ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hk))
  have b : swap xs i j k = put xs i (xs j) k :=
    ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj hk))
  exact b.trans a

variable [DecidableEq α]

theorem present (xs : Nat → α) (i n : Nat) (hi : i < n) :
    count xs (xs i) n ≠ 0 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    intro h
    change count xs (xs i) k + hit (xs k) (xs i) = 0 at h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl lt => exact ih lt (Nat.eq_zero_of_add_eq_zero_right h)
    | inr eq =>
      subst i
      have one : hit (xs k) (xs k) = 1 := ite_eq_left rfl
      rw [one] at h
      exact Nat.noConfusion h

theorem locate (xs : Nat → α) (x : α) (n : Nat) (h : count xs x n ≠ 0) :
    ∃ k, k < n ∧ xs k = x := by
  induction n with
  | zero => exact False.elim (h rfl)
  | succ k ih =>
    by_cases e : xs k = x
    · exact ⟨k, Nat.lt_succ_self k, e⟩
    · have zero : hit (xs k) x = 0 := ite_eq_right e
      change count xs x k + hit (xs k) x ≠ 0 at h
      rw [zero] at h
      obtain ⟨j, lt, eq⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt lt, eq⟩

theorem extendCounts (xs ys : Nat → α) (m n : Nat) (bound : m ≤ n)
    (perm : permutation xs ys m) (rest : ∀ i, m ≤ i → ys i = xs i) :
    permutation xs ys n := by
  induction n with
  | zero =>
    intro z
    rfl
  | succ k ih =>
    cases Nat.lt_or_eq_of_le bound with
    | inr e => exact e ▸ perm
    | inl lt =>
      intro z
      have h := Nat.le_of_lt_succ lt
      change count xs z k + hit (xs k) z = count ys z k + hit (ys k) z
      rw [ih h z, rest k h]

def settled (R : α → α → Prop) (xs : Nat → α) (m n : Nat) : Prop :=
  ∀ j, m ≤ j → j < n → ∀ i, i < j → R (xs i) (xs j)

-- The relation does not need to be antisymmetric or even transitive.
-- The occurrence of a prefix value is recovered from its multiplicity.
theorem frame (R : α → α → Prop) (xs ys : Nat → α) (m n : Nat) (bound : m ≤ n)
    (perm : permutation xs ys m) (rest : ∀ i, m ≤ i → ys i = xs i)
    (before : settled R xs m n) :
    permutation xs ys n ∧ settled R ys m n := by
  refine ⟨extendCounts xs ys m n bound perm rest, ?_⟩
  intro j hj hn i hi
  rw [rest j hj]
  cases Nat.lt_or_ge i m with
  | inl inside =>
    have h : count xs (ys i) m ≠ 0 := fun eq =>
      present ys i m inside ((perm (ys i)).symm.trans eq)
    obtain ⟨k, lt, eq⟩ := locate xs (ys i) m h
    rw [← eq]
    exact before j hj hn k (Nat.lt_of_lt_of_le lt hj)
  | inr outside =>
    rw [rest i outside]
    exact before j hj hn i hi
end Sequence
