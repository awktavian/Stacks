import StacksFrontier.Finite.HistogramMarginal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open scoped BigOperators
namespace StacksFrontier.FiniteCounting
variable {A B : Type*} [Fintype A] [Fintype B]

theorem weighted_marginal (f : A → B) (w : A → ℝ) (r : B → ℝ) :
    ∑ b, marginal f w b * r b = ∑ a, w a * r (f a) := by
  classical
  unfold marginal
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp only [ite_true]
  · intro b _ hb
    simp only [ite_eq_right (Ne.symm hb), zero_mul]
  · simp

noncomputable def pointMass {X : Type*} (a x : X) : ℝ := by
  classical
  exact if x = a then 1 else 0

omit [Fintype B] in
theorem marginal_point (f : A → B) (a : A) :
    marginal f (pointMass a) = pointMass (f a) := by
  classical
  funext b
  unfold marginal pointMass
  rw [Finset.sum_eq_single a]
  · simp only [ite_true, eq_comm]
  · intro x _ hx
    simp only [ite_eq_right hx, ite_self]
  · simp

/-- For a nonzero inverse temperature, the energy-blind partition readout
exists exactly when every retained fiber has one energy label. -/
theorem partition_readout_iff_fiber_energy (f : A → B) (E : A → ℝ)
    {beta : ℝ} (hb : beta ≠ 0) :
    (∃ read : (B → ℝ) → ℝ, ∀ w : A → ℝ,
      read (marginal f w) = ∑ a, w a * Real.exp (-beta * E a)) ↔
      ∀ a a', f a = f a' → E a = E a' := by
  classical
  constructor
  · rintro ⟨read, law⟩ a a' hf
    have h1 := law (pointMass a)
    have h2 := law (pointMass a')
    rw [marginal_point, hf] at h1
    rw [marginal_point] at h2
    simp only [pointMass, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1 h2
    exact mul_left_cancel₀ (neg_ne_zero.mpr hb) (Real.exp_injective (h1.symm.trans h2))
  · intro h
    let r (b : B) : ℝ := if x : ∃ a, f a = b then E (Classical.choose x) else 0
    have hr (a : A) : r (f a) = E a := by
      have hx : ∃ x, f x = f a := ⟨a, rfl⟩
      exact (dite_eq_left hx).trans (h _ a (Classical.choose_spec hx))
    refine ⟨fun y => ∑ b, y b * Real.exp (-beta * r b), ?_⟩
    intro w
    simpa only [hr] using weighted_marginal f w (fun b => Real.exp (-beta * r b))

end StacksFrontier.FiniteCounting

#print axioms StacksFrontier.FiniteCounting.weighted_marginal
#print axioms StacksFrontier.FiniteCounting.marginal_point
#print axioms StacksFrontier.FiniteCounting.partition_readout_iff_fiber_energy
