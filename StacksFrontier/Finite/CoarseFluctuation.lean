module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

public section

namespace StacksFrontier.FiniteCounting

variable {A : Type*} [Fintype A]

/-- A normalized weighted coarse chart stores the mean of the fiber. -/
noncomputable def coarseMean (w x : A → ℝ) : ℝ := ∑ i, w i * x i

theorem centered_coarse_mean_zero (w x : A → ℝ) (hw : ∑ i, w i = 1) :
    coarseMean w (fun i => x i - coarseMean w x) = 0 := by
  conv_lhs =>
    unfold coarseMean
    arg 2
    intro i
    rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  exact sub_self _

/-- Exact second moment = square of readout + unresolved weighted fluctuation. -/
theorem coarse_second_moment_split (w x : A → ℝ) (hw : ∑ i, w i = 1) :
    coarseMean w (fun i => x i ^ 2) =
      (coarseMean w x) ^ 2 + coarseMean w (fun i => (x i - coarseMean w x) ^ 2) := by
  let μ := coarseMean w x
  change (∑ i, w i * x i ^ 2) = μ ^ 2 + ∑ i, w i * (x i - μ) ^ 2
  have hf : (∑ i, w i * (x i - μ) ^ 2) =
      (∑ i, w i * x i ^ 2) - μ * 2 * μ + μ ^ 2 := by
    calc
      _ = ∑ i, (w i * x i ^ 2 - w i * x i * (2 * μ) + w i * μ ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          hw, one_mul]
        simp only [μ, coarseMean, mul_assoc]
  rw [hf]
  ring

theorem balanced_pair_mean_blind_squared_visible (a : ℝ) :
    (a + (-a)) / 2 = 0 ∧ (a ^ 2 + (-a) ^ 2) / 2 = a ^ 2 := by
  constructor <;> ring

#print axioms centered_coarse_mean_zero
#print axioms coarse_second_moment_split
#print axioms balanced_pair_mean_blind_squared_visible

end StacksFrontier.FiniteCounting
