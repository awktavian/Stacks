module

public import StacksFrontier.Finite.VoronoiPowerGluing
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Oriented turn counts on a finite weighted Voronoi cover
The power bisector supplies the overlap, not the integer turn. With verified
overlap agreement and cancelling incidence, only exterior contributions remain. -/

public section

namespace StacksFrontier.Finite.VoronoiWindingGluing

open StacksFrontier.FiniteCounting
open scoped BigOperators

variable {I D E : Type*} [Fintype D] [Fintype E]

/-- Net coefficient of a common oriented label after summing its chart incidences. -/
def exteriorCoeff (charts : Finset I) (incidence : I → E → ℤ) (e : E) : ℤ :=
  ∑ i ∈ charts, incidence i e

/-- Glue actual Voronoi local values, then group an arbitrary finite cover's
oriented contributions by their labels. Interior coefficients zero their terms. -/
theorem chart_turn_sum (charts : Finset I) (hne : charts.Nonempty)
    (site : I → D → ℝ) (weight : I → ℝ) (point : E → (D → ℝ))
    (localTurn : I → (D → ℝ) → ℤ) (incidence : I → E → ℤ)
    (compat : ∀ i ∈ charts, ∀ j ∈ charts, ∀ x ∈ powerCell charts site weight i ∩
      powerCell charts site weight j, localTurn i x = localTurn j x)
    (support : ∀ i ∈ charts, ∀ e, incidence i e ≠ 0 →
      point e ∈ powerCell charts site weight i) :
    ∃ globalTurn : (D → ℝ) → ℤ,
      (∀ i ∈ charts, ∀ x ∈ powerCell charts site weight i, globalTurn x = localTurn i x) ∧
      (∑ i ∈ charts, ∑ e, incidence i e * localTurn i (point e)) =
        ∑ e, exteriorCoeff charts incidence e * globalTurn (point e) := by
  obtain ⟨F, hF, _⟩ := powerCell_glue_unique charts hne site weight localTurn compat
  refine ⟨F,hF,?_⟩
  calc
    _ = ∑ i ∈ charts, ∑ e, incidence i e * F (point e) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : incidence i e = 0
      · simp [he]
      · rw [hF i hi (point e) (support i hi e he)]
    _ = _ := by
      unfold exteriorCoeff
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm

section Relift
variable {V : Type*} [Finite V] [DecidableEq V]

/-- Adding a lift change at the head and subtracting it at the tail leaves a
balanced integer chain's total turn unchanged. -/
theorem closed_turn_relift (count : E → ℤ) (head tail : E → V)
    (turn : E → ℤ) (lift : V → ℤ)
    (balanced : ∀ v, (∑ e, if head e = v then count e else 0) =
      ∑ e, if tail e = v then count e else 0) :
    (∑ e, count e * (turn e + lift (head e) - lift (tail e))) =
      ∑ e, count e * turn e := by
  classical
  let _ := Fintype.ofFinite V
  have groupBy (endpt : E → V) :
      (∑ e, count e * lift (endpt e)) =
        ∑ v, (∑ e, if endpt e = v then count e else 0) * lift v := by
    calc
      _ = ∑ e, ∑ v, (if endpt e = v then count e else 0) * lift v := by
        apply Finset.sum_congr rfl
        intro e _
        simp [ite_mul, eq_comm]
      _ = _ := by simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [groupBy head, groupBy tail]
  simp_rw [balanced]
  exact add_sub_cancel_right _ _
end Relift

/-- A strict distance to the half-integer branch cut is preserved by any
perturbation below the remaining margin. This does not construct phase lifts. -/
theorem branch_stable (x y : ℝ) (k : ℤ)
    (hpert : |y - x| < 1 / 2 - |x - k|) :
    |y - k| < 1 / 2 := by
  have htri : |y - k| ≤ |y - x| + |x - k| := by
    rw [show y - (k : ℝ) = (y-x)+(x-k) by ring]
    exact abs_add_le _ _
  linarith

/-- The radius is sharp: an admissible initial point can reach the cut at
exactly the stated distance, so a non-strict uniform certificate is false. -/
theorem branch_margin_attained (x : ℝ) (k : ℤ) (hx : |x - k| < 1 / 2) :
    ∃ y : ℝ, |y - x| = 1 / 2 - |x - k| ∧ |y - k| = 1 / 2 := by
  have hb := abs_lt.mp hx
  by_cases h : (k : ℝ) ≤ x
  · refine ⟨(k : ℝ) + 1 / 2, ?_, ?_⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [show ((k : ℝ) + 1 / 2 - k) = 1 / 2 by ring]
      norm_num
  · refine ⟨(k : ℝ) - 1 / 2, ?_, ?_⟩
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
      ring
    · rw [show ((k : ℝ) - 1 / 2 - k) = -(1 / 2) by ring]
      norm_num

end StacksFrontier.Finite.VoronoiWindingGluing
