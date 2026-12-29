module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.ComplexesOfModules.MonoidalInstance

/-!
# The tensor of complexes of modules is the totalized sheaf tensor — proof chunk

`tensorEqTotal_ofSheafTensor`: the identity-on-objects statement that the tensor bifunctor of
the monoidal category of complexes of `O`-modules is the total complex of the sheafified
tensor product.  The `dsimp`/`change`/`rfl` computation that witnesses this equality is the
heaviest elaboration in the `ComplexesOfModules` development and lives in this chunk on its
own.  Chunk of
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

/-- The total complexes of the tensor double complexes of complexes of `O`-modules exist.
Pinned as a file-local instance, following the same `TensorHomAdjunction.lean` precedent, so
that the equality below is checked against one shared instance rather than re-synthesised per
occurrence. -/
local instance hasMapBifunctor :
    letI := Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, v, max u v, max u v, max u v}
      (C := C) (J := J) R
    ∀ (K L : Complexes R),
      HomologicalComplex.HasMapBifunctor K L
        (Stacks.SheafOfModules.Tensor.sheafTensor.{u, v, max u v, max u v, max u v} R)
        (ComplexShape.up ℤ) :=
  @Stacks.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor.{u, v, max u v, max u v, max u v}
    C inferInstance J R
    (inferInstance : HasWeakSheafify J AddCommGrpCat.{max u v})
    (inferInstance : J.WEqualsLocallyBijective AddCommGrpCat.{max u v})
    (inferInstance : HasBinaryBiproducts (Mod R))

/-- The tensor bifunctor of `Comp(Mod(O))` is `Tot(- ⊗_O -)`. -/
public theorem tensorEqTotal_ofSheafTensor
    [WeakSheafify.{v, u} (J := J)] [LocallyBijective.{v, u} (J := J)]
    [BinaryBiproducts R] (h₁ : SheafTensorAdditive R) (h₂ : SheafTensorObjAdditive R)
    (h₃ : HasTensorComplex R h₁ h₂) : TensorEqTotal R h₁ h₂ h₃ := by
  dsimp only [TensorEqTotal, Stacks.SheafOfModules.Tensor.tensorComplex]
  change curriedTensor (Complexes R) =
    (curriedTensor (Mod R)).map₂HomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
  rfl

end Stacks.Cohomology.MonoidalComplexesOfModules

end

end
