module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.ComplexesOfModules.MonoidalInstance

/-!
# The symmetry on complexes of modules on a ringed site — construction chunk

`complexesSymmetricStructure`: the symmetric category structure on the monoidal category of
complexes of `O`-modules, inherited from the symmetry of the sheaf tensor product.  Chunk of
`StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.ComplexesOfModules`.

## References

* [Stacks Project, Tag 0FPQ](https://stacks.math.columbia.edu/tag/0FPQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe v u

namespace Stacks.Cohomology.MonoidalComplexesOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor

/-- Total graded tensor products of `O`-modules exist.  Pinned pointwise, following
`StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/TensorHomAdjunction.lean`: the
`∀`-indexed form of this class is not itself synthesizable by a direct instance, while the
pointwise form resolves through the coproduct existence in `Mod(O)`. -/
local instance gradedHasTensor : ∀ (X₁ X₂ : GradedObject ℤ (Mod R)),
    GradedObject.HasTensor X₁ X₂ := fun _ _ => inferInstance

/-- The symmetry on complexes of `O`-modules, induced by the symmetry of the sheaf tensor
product over `O`. -/
public def complexesSymmetricStructure :
    letI : HasWeakSheafify J AddCommGrpCat.{max u v} := inferInstance
    letI : J.WEqualsLocallyBijective AddCommGrpCat.{max u v} := inferInstance
    letI : MonoidalCategory (Mod R) := SheafOfModules.monoidalCategorySheafTensor R
    letI : Monoidal R := complexesMonoidalStructure R
    Symmetric R :=
  CochainComplex.symmetricCategory (Mod R)

end Stacks.Cohomology.MonoidalComplexesOfModules

end

end
