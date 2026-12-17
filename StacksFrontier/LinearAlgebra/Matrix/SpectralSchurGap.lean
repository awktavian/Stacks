import Mathlib

/-! Scalar Schur-complement test for a visible/hidden quadratic-energy
bound. The coupling is a supplied norm bound, not an observed spectrum. -/

namespace StacksFrontier.SpectralSchurGap

/-- Multiply by the positive hidden diagonal margin and complete one square. -/
theorem complete_square (a b e x y : ℝ) :
    b * (a*x^2+b*y^2-2*e*|x*y|) =
      (b*|y|-e*|x|)^2 + (a*b-e^2)*x^2 := by
  rw [abs_mul]
  have hx : |x|^2 = x^2 := sq_abs x
  have hy : |y|^2 = y^2 := sq_abs y
  linear_combination - e^2 * hx - b^2 * hy

/-- For a positive hidden diagonal margin and nonnegative coupling radius,
the scalar certificate holds for every state iff its determinant test passes. -/
theorem gap_iff_schur {α γ ε r : ℝ} (hγ : r < γ) (hε : 0 ≤ ε) :
    (∀ x y : ℝ, r*(x^2+y^2) ≤ α*x^2+γ*y^2-2*ε*|x*y|) ↔
      ε^2 ≤ (α-r)*(γ-r) := by
  have hb : 0 < γ-r := sub_pos.mpr hγ
  constructor
  · intro h
    let t := ε/(γ-r)
    have ht : 0 ≤ t := div_nonneg hε hb.le
    have hbt : (γ-r)*t = ε := by
      dsimp [t]
      field_simp [hb.ne']
    have hnt : 0 ≤ (α-r)*(1:ℝ)^2+(γ-r)*t^2-2*ε*|(1:ℝ)*t| := by
      linarith [h 1 t]
    have hc := complete_square (α-r) (γ-r) ε 1 t
    rw [abs_of_nonneg ht, abs_one, mul_one, hbt, sub_self, zero_pow (by decide)] at hc
    nlinarith [mul_nonneg hb.le hnt]
  · intro h x y
    have hp : 0 ≤ (γ-r)*((α-r)*x^2+(γ-r)*y^2-2*ε*|x*y|) := by
      rw [complete_square]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg x))
    have h0 := nonneg_of_mul_nonneg_right hp hb
    linarith

/-- A simple exact fixture at the sharp endpoint: α=γ=2, ε=1 gives the
largest all-state certificate r=1. -/
theorem symmetric_fixture :
    (∀ x y : ℝ, x^2+y^2 ≤ 2*x^2+2*y^2-2*|x*y|) ∧
    (∀ r : ℝ, (∀ x y : ℝ, r*(x^2+y^2) ≤ 2*x^2+2*y^2-2*|x*y|) → r ≤ 1) := by
  constructor
  · intro x y
    have h := (gap_iff_schur (α := 2) (γ := 2) (ε := 1) (r := 1)
      (by norm_num) (by norm_num)).mpr (by norm_num) x y
    simpa using h
  · intro r h
    have hh := h 1 1
    norm_num at hh
    linarith

end StacksFrontier.SpectralSchurGap

#print axioms StacksFrontier.SpectralSchurGap.complete_square
#print axioms StacksFrontier.SpectralSchurGap.gap_iff_schur
#print axioms StacksFrontier.SpectralSchurGap.symmetric_fixture
