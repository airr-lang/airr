-- Insert a hole at k in the natural number line.
def Nat.skipAt (k i : Nat) := if i < k then i else i.succ

theorem Nat.skipAt_lt {k i n : Nat} (h : i < n) : skipAt k i < n.succ := by
  unfold skipAt
  split
  · exact Nat.lt_succ_of_lt h
  · exact Nat.succ_lt_succ h

theorem Nat.skipAt_ne (k i : Nat) : skipAt k i = k → False := by
  unfold skipAt
  split
  · exact Nat.ne_of_lt ‹i < k›
  · exact Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_gt ‹¬i < k›))

theorem Nat.skipAt_inj {k i j : Nat} (h : skipAt k i = skipAt k j) : i = j := by
  unfold skipAt at h
  split at h <;> split at h
  · exact h
  · exact False.elim (Nat.ne_of_lt (Nat.lt_trans ‹i < k›
      (Nat.lt_succ_of_le (Nat.le_of_not_gt ‹¬j < k›))) h)
  · exact False.elim (Nat.ne_of_gt (Nat.lt_trans ‹j < k›
      (Nat.lt_succ_of_le (Nat.le_of_not_gt ‹¬i < k›))) h)
  · exact Nat.succ.inj h

theorem Nat.skipAt_preimage {k j n : Nat} (hk : k < n.succ) (hj : j < n.succ)
    (ne : j = k → False) : ∃ i, i < n ∧ skipAt k i = j := by
  rcases Nat.lt_or_ge j k with h | h
  · exact ⟨j, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hk), ite_eq_left h⟩
  · have lt := Nat.lt_of_le_of_ne h (Ne.symm ne)
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero k lt)
    | succ i => exact ⟨i, Nat.lt_of_succ_lt_succ hj, ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt_succ lt))⟩
