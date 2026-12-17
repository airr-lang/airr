import Init
namespace RangeCost

theorem product (n : Nat) : n * (n - 1) + n = n * n := by
  cases n with
  | zero => rfl
  | succ n => rw [Nat.succ_sub_one, Nat.mul_succ]

theorem twice (C : Nat → Nat) (base : C 0 = 0)
    (step : ∀ n, C n.succ = C n + n) (n : Nat) :
    C n + C n = n * (n - 1) := by
  induction n with
  | zero => rw [base]
  | succ n ih =>
    rw [step, Nat.add_add_add_comm, ih, ← Nat.add_assoc, product, Nat.succ_sub_one, Nat.succ_mul]

-- Compute division by two directly on even inputs. The general
-- division-cancellation lemma in Init uses propositional extensionality.
theorem evenGo (k : Nat) : ∀ f (h : k + k < f),
    Nat.div.go 2 (Nat.succ_pos 1) f (k + k) h = k := by
  induction k with
  | zero =>
    intro f h
    cases f with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ f => rfl
  | succ k ih =>
    rw [Nat.succ_add, Nat.add_succ]
    intro f h
    cases f with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ f =>
      have lt : k + k < f := Nat.lt_of_succ_lt (Nat.lt_of_succ_lt_succ h)
      exact congrArg Nat.succ (ih f lt)

theorem half (k : Nat) : (k + k) / 2 = k := by
  change Nat.div (k + k) 2 = k
  unfold Nat.div
  exact evenGo k _ (Nat.lt_succ_self _)

theorem closed (C : Nat → Nat) (base : C 0 = 0)
    (step : ∀ n, C n.succ = C n + n) (n : Nat) :
    C n = n * (n - 1) / 2 := by
  rw [← twice C base step n, half]

def rangeSum : Nat → Nat := Nat.rec 0 (fun n acc => acc + n)

theorem sum (n : Nat) : rangeSum n = n * (n - 1) / 2 :=
  closed rangeSum rfl (fun _ => rfl) n

theorem scaled (k : Nat) (C : Nat → Nat) (base : C 0 = 0)
    (step : ∀ n, C n.succ = C n + k * n) (n : Nat) :
    C n = k * (n * (n - 1) / 2) := by
  rw [← sum]
  induction n with
  | zero => exact base.trans (Nat.mul_zero k).symm
  | succ n ih =>
    rw [step, ih]
    exact (Nat.mul_add k (rangeSum n) n).symm

theorem upper (k : Nat) (C : Nat → Nat) (base : C 0 = 0)
    (step : ∀ n, C n.succ ≤ C n + k * n) (n : Nat) :
    C n ≤ k * (n * (n - 1) / 2) := by
  rw [← sum]
  induction n with
  | zero =>
    rw [base]
    exact Nat.zero_le _
  | succ n ih =>
    have h := Nat.le_trans (step n) (Nat.add_le_add_right ih (k * n))
    rw [← Nat.mul_add] at h
    exact h

-- Keep the measured step and proposed bound separate. A client must
-- check the instantiated proposition against its actual coefficient.
def Exact (rate total : Nat) : Prop :=
  ∀ C : Nat → Nat, C 0 = 0 → (∀ n, C n.succ = C n + rate * n) →
    ∀ n, C n = total * (n * (n - 1) / 2)

def Upper (rate total : Nat) : Prop :=
  ∀ C : Nat → Nat, C 0 = 0 → (∀ n, C n.succ ≤ C n + rate * n) →
    ∀ n, C n ≤ total * (n * (n - 1) / 2)

theorem exactRange (k : Nat) : Exact k k := scaled k
theorem upperRange (k : Nat) : Upper k k := upper k

end RangeCost
