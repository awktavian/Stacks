module

public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace Stacks.Chow

/-! ### The degree of a principal divisor -/

/-- The degree over the base of the principal divisor of a rational function `f` on an integral
scheme `X` with structure morphism `c : X ⟶ S`:

  `deg div(f) = ∑_x ord_x(f) · [κ(x) : κ(c x)]`,

the displayed sum of Stacks 02RU. For a proper curve over a field the points contributing are
the closed points, and the weight there is `[κ(x) : K]`. -/
def principalDivisorDegree {X S : Scheme.{u}} (c : X ⟶ S) [IsIntegral X]
    [IsLocallyNoetherian X] (f : X.functionField) : ℤ :=
  ∑ᶠ x : X, X.ord f x * (c.residueDegree x : ℤ)

/-- On a compact scheme the prime divisors of a rational function are finite in number: local
finiteness of the support of `ord(f)`, which is Stacks 02RL, upgrades to finiteness. -/
theorem finite_support_ord {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [CompactSpace X] (f : X.functionField) : (Function.support (X.ord f)).Finite := by
  simpa using (locallyFiniteSupport_ord X f).finite_inter_support_of_isCompact
    (W := (Set.univ : Set X)) isCompact_univ

/-- The degree of the principal divisor of `1` is zero. -/
@[simp]
theorem principalDivisorDegree_one {X S : Scheme.{u}} (c : X ⟶ S) [IsIntegral X]
    [IsLocallyNoetherian X] : principalDivisorDegree c (1 : X.functionField) = 0 := by
  have hord (x : X) : X.ord (1 : X.functionField) x = 0 := by
    have h := Scheme.ord_mul (X := X) (x := x) (f := 1) (g := 1) one_ne_zero one_ne_zero
    rw [one_mul] at h
    omega
  simp [principalDivisorDegree, hord]

/-- **Stacks 02RP, in degrees.** The degree of a principal divisor is additive in the rational
function: `deg div(fg) = deg div(f) + deg div(g)`. So the rational functions whose principal
divisor has degree zero form a subgroup of `R(X)^*`, and Stacks 02RU need only be checked on a
generating set of that group. -/
theorem principalDivisorDegree_mul {X S : Scheme.{u}} (c : X ⟶ S) [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] {f g : X.functionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    principalDivisorDegree c (f * g) =
      principalDivisorDegree c f + principalDivisorDegree c g := by
  have hsupp : ∀ h : X.functionField,
      (Function.support fun x : X ↦ X.ord h x * (c.residueDegree x : ℤ)).Finite := fun h ↦
    (finite_support_ord h).subset fun x hx ↦ (mul_ne_zero_iff.mp hx).1
  unfold principalDivisorDegree
  rw [← finsum_add_distrib (hsupp f) (hsupp g)]
  exact finsum_congr fun x ↦ by rw [X.ord_mul hf hg, add_mul]

end Stacks.Chow

end
