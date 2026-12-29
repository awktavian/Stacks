module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensor
public import StacksFrontier.Algebra.Homology.KoszulSymmetric
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.ComplexesOfModules.Basic
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.ComplexesOfModules.MonoidalInstance
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.ComplexesOfModules.SymmetricInstance
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.ComplexesOfModules.TensorEqTotal
import StacksCore.Tactic.EgaSgaAttribute

/-!
# Symmetric monoidal complexes of modules on a ringed site

For a ringed site, complexes of modules form a symmetric monoidal category.  Its tensor
bifunctor is the total complex of the sheafified tensor product, and its unit is the structure
sheaf concentrated in degree zero.

## Main definitions

* `Stacks.Cohomology.MonoidalComplexesOfModules.SymmetricMonoidalComplexes`: a symmetric
  monoidal structure on complexes of modules with prescribed tensor bifunctor and unit.

## Main results

* `Stacks.Cohomology.MonoidalComplexesOfModules.symmetricMonoidalComplexes`: such a structure
  exists for every ringed site.

The field types and the structure statement live in the chunk
`ComplexesOfModules/Basic.lean`; the monoidal structure, its symmetry, and the proof that the
tensor is the totalized sheaf tensor are built one per elaboration unit in
`ComplexesOfModules/MonoidalInstance.lean`, `ComplexesOfModules/SymmetricInstance.lean` and
`ComplexesOfModules/TensorEqTotal.lean`, and assembled here.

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

/-! ### The construction -/

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor

/-- Complexes of modules on any ringed site form a symmetric monoidal category; its tensor
bifunctor is totalized sheaf tensor. -/
@[stacks 0FPQ, sga "4 XVII 4.1.6" "⊗ on complexes"]
public def symmetricMonoidalComplexes : SymmetricMonoidalComplexes R :=
  letI : HasWeakSheafify J AddCommGrpCat.{max u v} := inferInstance
  letI : J.WEqualsLocallyBijective AddCommGrpCat.{max u v} := inferInstance
  letI : MonoidalCategory (Mod R) := SheafOfModules.monoidalCategorySheafTensor R
  let hAdd : SheafTensorAdditive R := inferInstance
  let hObjAdd : SheafTensorObjAdditive R := inferInstance
  let hTC : HasTensorComplex R hAdd hObjAdd :=
    fun K L => Stacks.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor R K L
  { weakSheafify := inferInstance
    locallyBijective := inferInstance
    binaryBiproducts := inferInstance
    zeroObject := inferInstance
    sheafTensorAdditive := hAdd
    sheafTensorObjAdditive := hObjAdd
    hasTensorComplex := hTC
    monoidal := complexesMonoidalStructure R
    symmetric := complexesSymmetricStructure R
    tensor_eq_total := tensorEqTotal_ofSheafTensor R hAdd hObjAdd hTC
    unit_eq_structureSheaf := rfl }

/-- The monoidal structure on complexes of modules on a ringed site. -/
@[instance_reducible]
public def cochainComplexMonoidalCategory : MonoidalCategory (Complexes R) :=
  (symmetricMonoidalComplexes R).monoidal

/-- The symmetry on complexes of modules on a ringed site. -/
@[instance_reducible]
public def cochainComplexSymmetricCategory :
    letI := cochainComplexMonoidalCategory R
    SymmetricCategory (Complexes R) :=
  (symmetricMonoidalComplexes R).symmetric

end Stacks.Cohomology.MonoidalComplexesOfModules

end

end
