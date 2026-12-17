module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-! # Winding of a nonzero, ordered vertex link

The inputs are nonzero complex directions, a successor permutation encoding the
oriented link, and certified short arc increments in turns. The condition that
the permutation is one cycle belongs to the geometric caller; for several
orbits this computes the sum of their windings. Unordered scalars, zero
directions, or ambiguous antipodal pairs do not supply this witness. -/

@[expose] public section

namespace StacksFrontier.Finite.VertexLinkWinding

open scoped BigOperators

noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

theorem phase_neg (x : ℝ) : phase (-x) = (phase x)⁻¹ := by
  unfold phase
  push_cast
  rw [← Complex.exp_neg]
  congr 1
  ring

theorem phase_eq_one_iff (t : ℝ) : phase t = 1 ↔ ∃ k : ℤ, t = k := by
  unfold phase
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hi := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at hi
    exact ⟨k, by nlinarith [mul_pos (show (0 : ℝ) < 2 by norm_num) Real.pi_pos]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- Remove the magnitude of an embedded signed edge-flow vector. A zero
input remains zero and so cannot accidentally certify a winding. -/
noncomputable def unitDirection (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem unitDirection_ne_zero_iff (z : ℂ) : unitDirection z ≠ 0 ↔ z ≠ 0 := by
  unfold unitDirection
  simp

theorem unitDirection_rescale (z : ℂ) (r : ℝ) (hr : 0 < r) :
    unitDirection ((r : ℂ) * z) = unitDirection z := by
  unfold unitDirection
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast ne_of_gt hr)

variable {J : Type*} [Fintype J]

/-- The measured phase on a consecutive pair is a quotient, not a difference
of unrelated chart values. This relation checks a supplied short arc. -/
def CertifiedTurns (next : Equiv.Perm J) (direction : J → ℂ) (a : J → ℝ) : Prop :=
  (∀ j, direction j ≠ 0) ∧
    ∀ j, |a j| < 1 / 2 ∧ phase (a j) = direction (next j) / direction j

theorem quotient_product (next : Equiv.Perm J) (direction : J → ℂ)
    (hn : ∀ j, direction j ≠ 0) :
    ∏ j, direction (next j) / direction j = 1 := by
  classical
  rw [Finset.prod_div_distrib, Equiv.prod_comp next direction]
  exact div_self (Finset.prod_ne_zero_iff.mpr fun j _ => hn j)

theorem integer_total (next : Equiv.Perm J) (direction : J → ℂ) (a : J → ℝ)
    (hc : CertifiedTurns next direction a) : ∃ k : ℤ, ∑ j, a j = k := by
  classical
  apply (phase_eq_one_iff _).mp
  unfold phase
  have hm : ((2 * Real.pi * (∑ j, a j) : ℝ) : ℂ) * Complex.I =
      ∑ j, ((2 * Real.pi * a j : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hm, Complex.exp_sum]
  change (∏ j, phase (a j)) = 1
  simp_rw [fun j => (hc.2 j).2]
  exact quotient_product _ _ hc.1

omit [Fintype J] in
theorem raw_flow_nonzero (next : Equiv.Perm J) (flow : J → ℂ) (a : J → ℝ)
    (hc : CertifiedTurns next (unitDirection ∘ flow) a) : ∀ j, flow j ≠ 0 :=
  fun j => (unitDirection_ne_zero_iff _).mp (hc.1 j)

theorem short_turn_unique (x y : ℝ) (hx : |x| < 1 / 2) (hy : |y| < 1 / 2)
    (he : phase x = phase y) : x = y := by
  have hp : phase (x - y) = 1 := by
    rw [sub_eq_add_neg, phase_add, phase_neg, he]
    exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
  obtain ⟨k, hk⟩ := (phase_eq_one_iff _).mp hp
  have hb := abs_lt.mp hx
  have hc := abs_lt.mp hy
  have hlow : (-1 : ℝ) < k := by linarith
  have hhigh : (k : ℝ) < 1 := by linarith
  have hl' : (-1 : ℤ) < k := by exact_mod_cast hlow
  have hh' : k < (1 : ℤ) := by exact_mod_cast hhigh
  have h0 : k = 0 := by omega
  simpa [h0, sub_eq_zero] using hk

omit [Fintype J] in
theorem common_scale (next : Equiv.Perm J) (direction : J → ℂ) (a : J → ℝ)
    (hc : CertifiedTurns next direction a) (c : ℂ) (hn : c ≠ 0) :
    CertifiedTurns next (fun j => c * direction j) a := by
  refine ⟨fun j => mul_ne_zero hn (hc.1 j), fun j => ⟨(hc.2 j).1, ?_⟩⟩
  rw [(hc.2 j).2, mul_div_mul_left _ _ hn]

omit [Fintype J] in
theorem branch_stable (next : Equiv.Perm J) (direction : J → ℂ)
    (a b : J → ℝ) (hc : CertifiedTurns next direction a)
    (hp : ∀ j, |b j - a j| < 1 / 2 - |a j|)
    (hphase : ∀ j, phase (b j) = direction (next j) / direction j) : a = b := by
  funext j
  have htri : |b j| ≤ |b j - a j| + |a j| := by
    simpa only [sub_add_cancel] using abs_add_le (b j - a j) (a j)
  exact short_turn_unique _ _ (hc.2 j).1 (by linarith [hp j])
    ((hc.2 j).2.trans (hphase j).symm)

theorem reverse (next : Equiv.Perm J) (direction : J → ℂ) (a : J → ℝ)
    (hc : CertifiedTurns next direction a) :
    CertifiedTurns next.symm direction (fun j => -a (next.symm j)) ∧
      (∑ j, -a (next.symm j)) = -(∑ j, a j) := by
  constructor
  · refine ⟨hc.1, fun j => ⟨by simpa using (hc.2 (next.symm j)).1, ?_⟩⟩
    rw [phase_neg, (hc.2 (next.symm j)).2, next.apply_symm_apply, inv_div]
  · rw [Finset.sum_neg_distrib, Equiv.sum_comp next.symm a]

end StacksFrontier.Finite.VertexLinkWinding
