module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! ## Exact gluing of finite local LP marginals along their whole seam

The seam type indexes complete assignments on an overlap, not unrelated
coordinatewise expectations. On a running-intersection tree this two-bag
construction can be repeated. Fractional local witnesses on cycles, or local
LPs whose supports include infeasible bag states, are outside the guarantee.
-/

namespace StacksFrontier.Finite.LPSeamGluing

open scoped BigOperators

variable {S A B : Type*} [Fintype A] [Fintype B]

/-- Independent interiors *conditional on the same whole seam*. Lean division
is total; zero seam mass consequently gives a zero glued fiber. -/
noncomputable def glue (m : S → ℝ) (p : S → A → ℝ) (q : S → B → ℝ)
    (s : S) (a : A) (b : B) : ℝ :=
  p s a * q s b / m s

omit [Fintype A] [Fintype B] in
theorem glue_nonneg (m : S → ℝ) (p : S → A → ℝ) (q : S → B → ℝ)
    (hm : ∀ s, 0 ≤ m s) (hp : ∀ s a, 0 ≤ p s a) (hq : ∀ s b, 0 ≤ q s b)
    (s : S) (a : A) (b : B) :
    0 ≤ glue m p q s a b :=
  div_nonneg (mul_nonneg (hp s a) (hq s b)) (hm s)

theorem glue_left (m : S → ℝ) (p : S → A → ℝ) (q : S → B → ℝ)
    (hp : ∀ s a, 0 ≤ p s a)
    (hpm : ∀ s, (∑ a, p s a) = m s) (hqm : ∀ s, (∑ b, q s b) = m s)
    (s : S) (a : A) :
    (∑ b, glue m p q s a b) = p s a := by
  classical
  unfold glue
  rw [← Finset.sum_div, ← Finset.mul_sum, hqm]
  by_cases h : m s = 0
  · have ha : p s a ≤ m s := by
      rw [← hpm]
      exact Finset.single_le_sum (fun a _ => hp s a) (Finset.mem_univ a)
    have ha0 : p s a = 0 := le_antisymm (h ▸ ha) (hp s a)
    simp [h, ha0]
  · exact mul_div_cancel_right₀ _ h

theorem glue_right (m : S → ℝ) (p : S → A → ℝ) (q : S → B → ℝ)
    (hq : ∀ s b, 0 ≤ q s b)
    (hpm : ∀ s, (∑ a, p s a) = m s) (hqm : ∀ s, (∑ b, q s b) = m s)
    (s : S) (b : B) :
    (∑ a, glue m p q s a b) = q s b := by
  simpa only [glue, mul_comm] using glue_left m q p hq hqm hpm s b

omit [Fintype A] [Fintype B] in
/-- Forbidden local states never gain weight during gluing. -/
theorem glue_of_zero_local (m : S → ℝ) (p : S → A → ℝ) (q : S → B → ℝ)
    (s : S) (a : A) (b : B) (h : p s a = 0 ∨ q s b = 0) :
    glue m p q s a b = 0 := by
  rcases h with h | h <;> simp [glue, h]

/-- The joined LP preserves the objective exactly for additive local costs.
Any cost depending across interiors must be contained in an additional bag or
explicitly represented at the interface. -/
theorem glue_additive_cost (m : S → ℝ) (p : S → A → ℝ) (q : S → B → ℝ)
    (hp : ∀ s a, 0 ≤ p s a) (hq : ∀ s b, 0 ≤ q s b)
    (hpm : ∀ s, (∑ a, p s a) = m s) (hqm : ∀ s, (∑ b, q s b) = m s)
    (s : S) (cA : A → ℝ) (cB : B → ℝ) :
    (∑ a, ∑ b, glue m p q s a b * (cA a + cB b)) =
      (∑ a, p s a * cA a) + (∑ b, q s b * cB b) := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, glue_left m p q hp hpm hqm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul, glue_right m p q hq hpm hqm]

/-- Three bags sharing the same complete seam: both previous marginals
survive and the third is recovered. The pair/third join may be applied
without enumerating triples when only the separate costs are needed. -/
theorem glue_three_marginals {C : Type*} [Fintype C]
    (m : S → ℝ) (p : S → A → ℝ) (q : S → B → ℝ) (r : S → C → ℝ)
    (hm : ∀ s, 0 ≤ m s) (hp : ∀ s a, 0 ≤ p s a)
    (hq : ∀ s b, 0 ≤ q s b) (hr : ∀ s c, 0 ≤ r s c)
    (hpm : ∀ s, (∑ a, p s a) = m s) (hqm : ∀ s, (∑ b, q s b) = m s)
    (hrm : ∀ s, (∑ c, r s c) = m s) (s : S) :
    let pq := fun s (ab : A × B) => glue m p q s ab.1 ab.2
    let joint := glue m pq r
    (∀ a, (∑ b, ∑ c, joint s (a, b) c) = p s a) ∧
    (∀ b, (∑ a, ∑ c, joint s (a, b) c) = q s b) ∧
    (∀ c, (∑ ab, joint s ab c) = r s c) := by
  dsimp only
  let pq := fun s (ab : A × B) => glue m p q s ab.1 ab.2
  have hpq0 : ∀ s ab, 0 ≤ pq s ab := fun s ab =>
    glue_nonneg m p q hm hp hq s ab.1 ab.2
  have hpqm : ∀ s, (∑ ab, pq s ab) = m s := by
    intro s
    rw [Fintype.sum_prod_type]
    change (∑ a, ∑ b, glue m p q s a b) = m s
    simp_rw [glue_left m p q hp hpm hqm]
    exact hpm s
  change (∀ a, (∑ b, ∑ c, glue m pq r s (a, b) c) = p s a) ∧
    (∀ b, (∑ a, ∑ c, glue m pq r s (a, b) c) = q s b) ∧
    (∀ c, (∑ ab, glue m pq r s ab c) = r s c)
  refine ⟨?_, ?_, glue_right m pq r hr hpqm hrm s⟩
  · intro a
    simp_rw [glue_left m pq r hpq0 hpqm hrm]
    exact glue_left m p q hp hpm hqm s a
  · intro b
    simp_rw [glue_left m pq r hpq0 hpqm hrm]
    exact glue_right m p q hq hpm hqm s b

end StacksFrontier.Finite.LPSeamGluing

#print axioms StacksFrontier.Finite.LPSeamGluing.glue_nonneg
#print axioms StacksFrontier.Finite.LPSeamGluing.glue_left
#print axioms StacksFrontier.Finite.LPSeamGluing.glue_right
#print axioms StacksFrontier.Finite.LPSeamGluing.glue_of_zero_local
#print axioms StacksFrontier.Finite.LPSeamGluing.glue_additive_cost
#print axioms StacksFrontier.Finite.LPSeamGluing.glue_three_marginals
