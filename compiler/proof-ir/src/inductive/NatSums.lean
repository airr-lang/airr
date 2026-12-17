-- A sum with both endpoints included. The two equations are computation
-- rules for Nat.rec. No induction example is included in this library.
def Nat.sum_from_zero (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (f 0) (fun k acc => acc + f k.succ) n

theorem Nat.sum_from_zero_base (f : Nat → Nat) :
    Nat.sum_from_zero f 0 = f 0 := rfl
theorem Nat.sum_from_zero_step (f : Nat → Nat) (k : Nat) :
    Nat.sum_from_zero f k.succ = Nat.sum_from_zero f k + f k.succ := rfl
