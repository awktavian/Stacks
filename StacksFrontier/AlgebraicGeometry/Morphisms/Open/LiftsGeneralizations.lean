module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.Topology.Specialization.Lifting

/-!
# Openness from lifting generalizations

A morphism of schemes which is locally of finite presentation and along which generalizations lift
is open; if generalizations lift along every base change of such a morphism, it is universally
open.

## Main results

* `AlgebraicGeometry.universallyOpen_of_universally_generalizingMap`: part (2) of the tag.

Part (1) is Mathlib's `AlgebraicGeometry.isOpenMap_of_generalizingMap`, which carries the tag.

## Implementation notes

The Stacks condition that generalizations lift along a map (Tag 0063) is Mathlib's
`GeneralizingMap`, by `generalizingMap_iff_forall_exists_specializes`; part (1) is therefore
Mathlib's `AlgebraicGeometry.isOpenMap_of_generalizingMap`, whose proof reduces to the affine case
and applies going-down for a ring map of finite presentation. Lifting generalizations along every
base change is the universal closure `MorphismProperty.universally (topologically @GeneralizingMap)`
of the corresponding topological morphism property, matching Mathlib's formulation of
`AlgebraicGeometry.UniversallyOpen`; part (2) follows by applying part (1) to each base change,
which is again locally of finite presentation.

## References

* [Stacks Project, Tag 01U1](https://stacks.math.columbia.edu/tag/01U1)
* [Stacks Project, Tag 0063](https://stacks.math.columbia.edu/tag/0063)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 01U1**, part (2). A morphism of schemes which is locally of finite
presentation and along every base change of which generalizations lift is universally open. -/
@[stacks 01U1 "part (2): lfp and generalizations lift along every base change implies univ. open",
  ega "IV 1.10.4" "b) ⇒ a), special case"]
public lemma universallyOpen_of_universally_generalizingMap {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f]
    (hf : universally (topologically @GeneralizingMap) f) : UniversallyOpen f := by
  refine ⟨universally_mk' (topologically @IsOpenMap) f fun {T} g _ => ?_⟩
  exact isOpenMap_of_generalizingMap (pullback.fst g f)
    (hf (pullback.snd g f) g (pullback.fst g f) (IsPullback.of_hasPullback g f))

end AlgebraicGeometry
