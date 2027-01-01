module

public import Mathlib.Geometry.RingedSpace.Basic
public import StacksFrontier.CategoryTheory.Sites.Modules.FlatMorphisms.RingedSites

/-!
# Sheafification on the slices of the open-cover site of a ringed space

For a ringed space `X` and an open `W`, the slice `(Opens.grothendieckTopology X).over W` of the
open-cover site has sheafification of presheaves of abelian groups, and its weak equivalences
of such presheaves are the locally bijective morphisms.  Both are theorems, not instances (not
even scoped ones): at `AddCommGrpCat.{u}`, the universe of the site, Mathlib's plus construction
already provides them, and a file that wants a cheaper instance installs the diagonal pair
`CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal` and
`CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal` with
`attribute [local instance high]`.

## Main definitions

* `Stacks.Topology.RingedSpaceSheafifyOpens.hasSheafifyOverOpen`
* `Stacks.Topology.RingedSpaceSheafifyOpens.wEqualsLocallyBijectiveOverOpen`
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u

namespace Stacks.Topology.RingedSpaceSheafifyOpens

/-- Abelian sheaves on the slice of the site of opens of a ringed space over an open have a
sheafification.

Not an instance: Mathlib's plus construction gives this instance; see the module docstring. -/
theorem hasSheafifyOverOpen {X : RingedSpace.{u, u}} (W : Opens X.carrier) :
    HasSheafify ((Opens.grothendieckTopology X.carrier).over W) AddCommGrpCat.{u} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat ((Opens.grothendieckTopology X.carrier).over W)

/-- On a slice of the site of opens of a ringed space the weak equivalences of abelian sheaves
are the locally bijective maps.

Not an instance: Mathlib's instance gives this fact; see the module docstring. -/
theorem wEqualsLocallyBijectiveOverOpen {X : RingedSpace.{u, u}} (W : Opens X.carrier) :
    ((Opens.grothendieckTopology X.carrier).over W).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{u, u, u}
    ((Opens.grothendieckTopology X.carrier).over W)

end Stacks.Topology.RingedSpaceSheafifyOpens

end
