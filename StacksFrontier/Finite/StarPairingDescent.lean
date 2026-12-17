module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring

/-!
# Transport of an operator defined by a pairing

A discrete or analytic star can use this interface only after supplying its
pairing characterization, a projection formula, and separation on the
target. None of those hypotheses follows from the transport statement.
-/

namespace StacksFrontier.Finite.StarPairingDescent

variable {A Astar B Bstar R : Type*}

/-- Only target tests in the explicitly admitted set can be used for transport.
On those tests, the wedge or integral projection formula turns compatibility
of the degree-complement operator into compatibility of the metric pairing.
The converse needs separation of target degree-complement values. -/
public theorem star_commutes_iff_pairing
    (forward : A → B) (forwardStar : Astar → Bstar) (pullTest : B → A)
    (starA : A → Astar) (starB : B → Bstar)
    (wedgeA : A → Astar → R) (wedgeB : B → Bstar → R)
    (metricA : A → A → R) (metricB : B → B → R) (tests : B → Prop)
    (charA : ∀ y x, wedgeA y (starA x) = metricA y x)
    (charB : ∀ y x, wedgeB y (starB x) = metricB y x)
    (projection : ∀ y, tests y → ∀ z, wedgeB y (forwardStar z) = wedgeA (pullTest y) z)
    (separate : ∀ u v, (∀ y, tests y → wedgeB y u = wedgeB y v) → u = v) :
    (∀ x, forwardStar (starA x) = starB (forward x)) ↔
      ∀ y, tests y → ∀ x, metricA (pullTest y) x = metricB y (forward x) := by
  constructor
  · intro commute y hy x
    rw [← charA, ← projection y hy, commute, charB]
  · intro metric x
    apply separate
    intro y hy
    rw [projection y hy, charA, charB, metric y hy]

public def embed (x : ℚ) : ℚ × ℚ := (x, 0)
public def mixedStar (x : ℚ × ℚ) : ℚ × ℚ := (x.1, x.2 + x.1)
public def wedge (y z : ℚ × ℚ) : ℚ := y.1 * z.1 + y.2 * (z.2 - z.1)
public def metric (y x : ℚ × ℚ) : ℚ := y.1 * x.1 + y.2 * x.2

/-- A rational two-mode obstruction. All admitted first-axis tests preserve
the projection formula and metric, and the target constitutive identity
holds on both modes. These tests miss the added second coordinate of star. -/
public theorem nonseparating_tests_can_miss_star_mismatch :
    (∀ y x, wedge y (mixedStar x) = metric y x) ∧
    (∀ y : ℚ × ℚ, y.2 = 0 → ∀ z : ℚ, wedge y (embed z) = y.1 * z) ∧
    (∀ y : ℚ × ℚ, y.2 = 0 → ∀ x : ℚ, metric y (embed x) = y.1 * x) ∧
    ¬ ∀ x : ℚ, embed x = mixedStar (embed x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y x
    unfold wedge mixedStar metric
    dsimp
    ring
  · intro y hy z
    simp [wedge, embed, hy]
  · intro y hy x
    simp [metric, embed, hy]
  · intro all
    have h := congrArg Prod.snd (all 1)
    change (0 : ℚ) = 0 + 1 at h
    simp at h

end StacksFrontier.Finite.StarPairingDescent

#print axioms StacksFrontier.Finite.StarPairingDescent.star_commutes_iff_pairing
#print axioms StacksFrontier.Finite.StarPairingDescent.nonseparating_tests_can_miss_star_mismatch
