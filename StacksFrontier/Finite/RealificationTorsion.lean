module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

public section

namespace StacksFrontier.FiniteCounting

/-- Real observations lose every finite-order class, without any choice of model. -/
theorem realObservation_kills_torsion {A : Type*} [AddMonoid A] (read : A →+ ℝ)
    (x : A) {n : ℕ} (hn : 0 < n) (hx : n • x = 0) :
    read x = 0 := by
  have h := congrArg read hx
  rw [map_nsmul, map_zero, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

/-- A nonzero integral class can therefore have exactly the signal of the zero class. -/
theorem zmodTwo_nonzero_real_blind (read : ZMod 2 →+ ℝ) :
    (1 : ZMod 2) ≠ 0 ∧ read 1 = read 0 := by
  constructor
  · decide
  · rw [map_zero]
    exact realObservation_kills_torsion read 1 (n := 2) (by decide) (by decide)

/-- An additive real chart cannot distinguish two lifts differing by torsion. -/
theorem realObservation_equal_of_torsion_difference {A : Type*} [AddGroup A]
    (read : A →+ ℝ) (x y : A) {n : ℕ} (hn : 0 < n) (h : n • (x - y) = 0) :
    read x = read y := by
  have hz := realObservation_kills_torsion read (x - y) hn h
  rwa [map_sub, sub_eq_zero] at hz

#print axioms realObservation_equal_of_torsion_difference
#print axioms realObservation_kills_torsion
#print axioms zmodTwo_nonzero_real_blind

end StacksFrontier.FiniteCounting
