module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

public section

namespace StacksFrontier.FiniteCounting

variable {A B : Type*} [Fintype A]

/-- Select a representative for each coarse cell; its value is replicated to the fiber. -/
noncomputable def representativeRule (tile : A → B) (w : A → ℝ)
    (repr : B → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i, w i * f (repr (tile i))

theorem representative_lipschitz_bound (tile : A → B) (w x : A → ℝ)
    (repr : B → ℝ) (f : ℝ → ℝ) (L : ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, |f (x i) - f (repr (tile i))| ≤ L * |x i - repr (tile i)|) :
    |(∑ i, w i * f (x i)) - representativeRule tile w repr f| ≤
      L * ∑ i, w i * |x i - repr (tile i)| := by
  unfold representativeRule
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i) (hw i)

/-- Once the linear correction cancels (as at each weighted centroid), a pointwise
quadratic remainder becomes an exact variance-scale error budget. -/
theorem representative_centroid_remainder (tile : A → B) (w x : A → ℝ)
    (repr slope : B → ℝ) (f : ℝ → ℝ) (K : ℝ) (hw : ∀ i, 0 ≤ w i)
    (h0 : (∑ i, w i * (slope (tile i) * (x i - repr (tile i)))) = 0)
    (h : ∀ i, |f (x i) - f (repr (tile i)) - slope (tile i) * (x i - repr (tile i))| ≤
      K * (x i - repr (tile i)) ^ 2) :
    |(∑ i, w i * f (x i)) - representativeRule tile w repr f| ≤
      K * ∑ i, w i * (x i - repr (tile i)) ^ 2 := by
  unfold representativeRule
  rw [← sub_zero ((∑ i, w i * f (x i)) - ∑ i, w i * f (repr (tile i))), ← h0,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (hw i), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i) (hw i)

/-- The quadratic at the balanced two-point centroid attains its variance error. -/
theorem quadratic_balanced_sharp (a : ℝ) :
    |(a ^ 2 + (-a) ^ 2) / 2 - (0 : ℝ) ^ 2| = a ^ 2 := by
  have h : (a ^ 2 + (-a) ^ 2) / 2 - (0 : ℝ) ^ 2 = a ^ 2 := by ring
  rw [h, abs_of_nonneg (sq_nonneg a)]

#print axioms representative_lipschitz_bound
#print axioms representative_centroid_remainder
#print axioms quadratic_balanced_sharp

end StacksFrontier.FiniteCounting
