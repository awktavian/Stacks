module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.ComplexesOfModules.Basic

/-!
# The monoidal structure on complexes of modules on a ringed site — construction chunk

`complexesMonoidalStructure`: the monoidal category structure on complexes of `O`-modules
whose tensor bifunctor is the total complex of the sheafified tensor product.  Chunk of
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

/-- `Mod(O)` is monoidal for the sheaf tensor product over `O`. -/
@[reducible]
public def sheafMonoidalCategory : MonoidalCategory (Mod R) :=
  SheafOfModules.monoidalCategorySheafTensor R

/-- The monoidal category structure on complexes of `O`-modules: the tensor bifunctor is the
total complex of the sheafified tensor product. -/
@[instance_reducible]
public def complexesMonoidalStructure : Monoidal R := by
  letI : HasWeakSheafify J AddCommGrpCat.{max u v} := inferInstance
  letI : J.WEqualsLocallyBijective AddCommGrpCat.{max u v} := inferInstance
  letI : MonoidalCategory (Mod R) := SheafOfModules.monoidalCategorySheafTensor R
  exact inferInstance

end Stacks.Cohomology.MonoidalComplexesOfModules

end

end
