module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic

@[expose] public section

namespace StacksFrontier.Finite.OrbitAverage

open scoped BigOperators

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

/-- Symmetrization over a *given* finite action. It does not discover the action. -/
noncomputable def average (f : X → ℝ) (x : X) : ℝ :=
  (∑ g : G, f (g • x)) / Fintype.card G

theorem average_invariant (f : X → ℝ) (h : G) (x : X) :
    average (G := G) f (h • x) = average (G := G) f x := by
  unfold average
  congr 1
  have hh := Equiv.sum_comp (Equiv.mulRight h) (fun g : G => f (g • x))
  change (∑ g : G, f ((g * h) • x)) = ∑ g : G, f (g • x) at hh
  simpa only [mul_smul] using hh

theorem average_of_invariant (f : X → ℝ)
    (hf : ∀ g : G, ∀ x, f (g • x) = f x) (x : X) :
    average (G := G) f x = f x := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average, hf, nsmul_eq_mul, hG]

/-- Group averaging is an idempotent projector onto orbit-invariant functions. -/
theorem average_idempotent (f : X → ℝ) :
    average (G := G) (average (G := G) f) = average (G := G) f := by
  funext x
  exact average_of_invariant _ (average_invariant f) x

end StacksFrontier.Finite.OrbitAverage

#print axioms StacksFrontier.Finite.OrbitAverage.average_invariant
#print axioms StacksFrontier.Finite.OrbitAverage.average_of_invariant
#print axioms StacksFrontier.Finite.OrbitAverage.average_idempotent
