module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Exact finite character selector

Only the finite seam character enters the averaging identity. Producing that
character from an analytic carrier or transport remains a separate obligation. -/

@[expose] public section

namespace StacksFrontier.Finite.CharacterAverage

open scoped BigOperators

variable {H : Type*} [Group H] [Fintype H]

/-- One nontrivial seam value certifies cancellation by translation. -/
theorem sum_eq_zero (χ : H →* ℂ) (h : H) (hh : χ h ≠ 1) :
    (∑ x, χ x) = 0 := by
  have he : (∑ x, χ (h * x)) = ∑ x, χ x := Equiv.sum_comp (Equiv.mulLeft h) χ
  simp_rw [map_mul, ← Finset.mul_sum] at he
  have hp : (χ h - 1) * (∑ x, χ x) = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hh)

/-- Untwisted finite averaging selects exactly the trivial seam character. -/
theorem average (χ : H →* ℂ) :
    (∑ x, χ x) / (Fintype.card H : ℂ) =
      if ∀ x, χ x = 1 then 1 else 0 := by
  classical
  split_ifs with ht
  · simp_rw [ht, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  · push Not at ht
    obtain ⟨h, hh⟩ := ht
    rw [sum_eq_zero χ h hh, zero_div]

end StacksFrontier.Finite.CharacterAverage
