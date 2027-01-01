module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsLocalIso
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SliceRestrictionMonoidal
public import StacksCore.Tactic.StacksAttribute

/-!
# Extension of scalars for sheaves of modules is monoidal

Let `θ : A₁ ⟶ A₂` be a morphism of presheaves of commutative rings on a site `(C, J)` whose
underlying presheaves of rings are both sheaves. Extension of scalars
`Stacks.Sheaves.RingedToposModules.extendScalars`, the functor `Mod(A₁) ⟶ Mod(A₂)` of Stacks
03CZ, is a **strong monoidal** functor for the tensor product of sheaves of modules of Tag
01CA: its tensorator is the base change of a tensor product,
`A₂ ⊗_{A₁} (F ⊗_{A₁} G) ≅ (A₂ ⊗_{A₁} F) ⊗_{A₂} (A₂ ⊗_{A₁} G)`.

The lift is one application of `CategoryTheory.Localization.Monoidal.functorMonoidalOfComp`, in
exactly the shape used for the ringed-space pullback in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackMonoidalSheaf`: the monoidal structure on
sheaves of modules *is* the localization of the objectwise monoidal structure on presheaves of
modules along sheafification, so a functor out of it is monoidal as soon as its composite with
sheafification is. That composite is change of rings followed by sheafification, monoidal by
`Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsMonoidal` of Tag 03CU and by monoidality of
sheafification; and the required lifting isomorphism
`sheafification ⋙ extendScalars ≅ changeOfRings ⋙ sheafification` is
`Stacks.Sheaves.RingedToposModules.changeOfRingsCompSheafificationIso` inverted, the comparison
of two left adjoints of restriction of scalars along `θ`. The localization is along Mathlib's
sheafification `PresheafOfModules.sheafification`, whereas extension of scalars ends in the
sealed sheafification `Stacks.SheafOfModules.Tensor.sheafification`; the comparison of two left
adjoints needs no identification of the two sheafifications.

The result is then transported to the *strict* monoidal structure of Tag 01CA, whose tensor
product is `Stacks.SheafOfModules.TensorSheafification.tensorSheaf` on the nose, by the two
identity-functor comparisons of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SliceRestrictionMonoidal`. That is the structure
the graded-algebra machinery of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedAlgebraFunctoriality` consumes.

## Main definitions

* `Stacks.Sheaves.RingedToposModules.extendScalarsFunctor`: extension of scalars, retyped over
  the `Stacks.SheafOfModules.TensorSheafification.structureSheaf` spelling of the two sheaves of
  rings, which is the spelling the monoidal structures are named at.
* `Stacks.Sheaves.RingedToposModules.extendScalarsLifting`: extension of scalars lifts change of
  rings followed by sheafification, along sheafification. The lifting isomorphism is
  `Stacks.Sheaves.RingedToposModules.changeOfRingsCompSheafificationIso` inverted, the
  comparison of two left adjoints.
* `Stacks.Sheaves.RingedToposModules.extendScalarsMonoidalLocalized`: **extension of scalars is
  monoidal** for the localized monoidal structure `Stacks.SheafOfModules.monoidalCategory`.
* `Stacks.Sheaves.RingedToposModules.extendScalarsStrictMonoidal`: **extension of scalars is
  monoidal for the monoidal structure of Tag 01CA**, whose tensor product is the tensor product
  sheaf on the nose.
* `Stacks.Sheaves.RingedToposModules.extendScalarsFSharpMonoidal`: the same statement for the
  extension of scalars along the inverse-image form `f⁻¹O_D ⟶ O_C` of the structure map of a
  morphism of ringed topoi.

## Implementation notes

**Why the retyping is forced.** `Stacks.SheafOfModules.monoidalCategory` and its companions are
indexed by a presheaf of commutative rings `𝒪` together with a proof that
`𝒪 ⋙ forget₂ CommRingCat RingCat` is a sheaf, and their statements mention the sheaf of rings in
the spelling `Stacks.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪`, whereas
`Stacks.Sheaves.RingedToposModules.extendScalars` is indexed by
`Stacks.Sheaves.RingedToposModules.commRingSheaf`. The two are equal by `rfl`, but the
discrimination-tree key of an instance named at one spelling does not match a goal written in
the other, so `extendScalarsFunctor` carries an **ascribed** type and the defeq check of `:=` is
what crosses the boundary. This is the discipline of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackMonoidalSheaf`; no limit is raised
anywhere.

**What this file does not do.** It does not make the pullback of sheaves of modules along a
morphism of *ringed topoi* monoidal. That functor is the inverse image of Stacks 03D2 followed
by the extension of scalars treated here
(`Stacks.Sheaves.RingedToposModules.pullbackModules`), and the inverse-image half is a separate
piece of work: `Stacks.Sheaves.RingedToposModules.inverseImageModules` is built from the
abstract inverse image of a morphism of topoi, which is not the sheafification of any
presheaf-level functor, so the localization argument used here does not reach it. What is
available for that half is the transport of *bilinear* pairings across the adjunction
`f⁻¹ ⊣ f_*` in `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InverseImageTensor`; the
comparison isomorphism and its associativity coherence need in addition the transport of
*trilinear* pairings, which does not exist yet.

**Universes.** A single universe `w` carries the ring sections and the module sections, and the
site is arbitrary. This is inherited: Mathlib's monoidal structure on presheaves of modules
exists only for `PresheafOfModules.{w}` over a ring presheaf of the shape
`𝒪 ⋙ forget₂ CommRingCat.{w} RingCat.{w}`. Nothing is narrowed relative to the imports.

## References

* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Localization CategoryTheory.Sheaf
open Stacks.PresheafOfModules.ChangeOfRings

universe w v u

namespace Stacks.Sheaves.RingedToposModules

section ExtendScalarsMonoidal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))

/-- Extension of scalars along `θ`, with both sheaves of rings spelled over
`Stacks.SheafOfModules.TensorSheafification.structureSheaf`, which is the spelling at which the
monoidal structures on sheaves of modules are named. -/
noncomputable abbrev extendScalarsFunctor :
    SheafOfModules.{w} (Stacks.SheafOfModules.TensorSheafification.structureSheaf A₁ h₁) ⥤
      SheafOfModules.{w} (Stacks.SheafOfModules.TensorSheafification.structureSheaf A₂ h₂) :=
  extendScalars J θ h₁ h₂

/-- Change of rings at the level of presheaves of modules, followed by sheafification of
presheaves of `A₂`-modules. This is the functor that `sheafification ⋙ extendScalars` lifts. -/
noncomputable abbrev changeOfRingsCompSheafify :
    PresheafOfModules.{w} (ringPresheaf A₁) ⥤
      SheafOfModules.{w} (Stacks.SheafOfModules.TensorSheafification.structureSheaf A₂ h₂) :=
  changeOfRings θ ⋙ Stacks.SheafOfModules.sheafifyFunctor A₂ h₂

/-- Extension of scalars lifts change of rings followed by sheafification, along
sheafification. The lifting isomorphism is `changeOfRingsCompSheafificationIso` inverted, the
comparison of two left adjoints of restriction of scalars along `θ`. -/
noncomputable instance extendScalarsLifting :
    Localization.Lifting (Stacks.SheafOfModules.sheafifyFunctor A₁ h₁)
      (Stacks.SheafOfModules.localIso (J := J) A₁) (changeOfRingsCompSheafify θ h₂)
      (extendScalarsFunctor θ h₁ h₂) :=
  -- `changeOfRingsCompSheafificationIso` is stated at the `commRingSheaf` spelling; the check of
  -- `:=` reaches it by unfolding `Stacks.SheafOfModules.sheafifyFunctor` and the definitions
  -- `TensorSheafification.sheafify` and `TensorSheafification.structureSheaf` behind it.
  ⟨(changeOfRingsCompSheafificationIso θ h₁ h₂).symm⟩

section Localized

attribute [local instance] Stacks.SheafOfModules.monoidalCategory

/-- Change of rings followed by sheafification is monoidal: the first factor is monoidal by Tag
03CU (`Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsMonoidal`) and the second is the
monoidal localization functor. -/
@[instance_reducible]
noncomputable def changeOfRingsCompSheafifyMonoidal :
    (changeOfRingsCompSheafify θ h₂).Monoidal :=
  letI := changeOfRingsMonoidal θ
  letI := Stacks.SheafOfModules.sheafifyFunctor_monoidal A₂ h₂
  inferInstance

/-- **Extension of scalars for sheaves of modules is a monoidal functor**, for the localized
monoidal structure `Stacks.SheafOfModules.monoidalCategory` on each side. -/
@[instance_reducible]
noncomputable def extendScalarsMonoidalLocalized :
    (extendScalarsFunctor θ h₁ h₂).Monoidal :=
  letI := Stacks.SheafOfModules.sheafifyFunctor_monoidal A₁ h₁
  letI := changeOfRingsCompSheafifyMonoidal θ h₂
  Localization.Monoidal.functorMonoidalOfComp (Stacks.SheafOfModules.sheafifyFunctor A₁ h₁)
    (Stacks.SheafOfModules.localIso (J := J) A₁) (extendScalarsFunctor θ h₁ h₂)
    (changeOfRingsCompSheafify θ h₂)

/-- Extension of scalars, retyped between the two type synonyms carrying the localized monoidal
structures. -/
noncomputable abbrev extendScalarsLocalized :
    Stacks.SheafOfModules.SliceRestriction.localizedSrc A₁ h₁ ⥤
      Stacks.SheafOfModules.SliceRestriction.localizedSrc A₂ h₂ :=
  extendScalarsFunctor θ h₁ h₂

/-- `extendScalarsMonoidalLocalized`, read at the type-synonym spelling. -/
@[instance_reducible]
noncomputable def extendScalarsLocalizedMonoidal :
    (extendScalarsLocalized θ h₁ h₂).Monoidal :=
  extendScalarsMonoidalLocalized θ h₁ h₂

end Localized

section Strict

attribute [local instance] Stacks.SheafOfModules.Strict.monoidalCategory

/-- **Extension of scalars for sheaves of modules is a monoidal functor for the monoidal
structure of Tag 01CA**, whose tensor product is the tensor product sheaf
`Stacks.SheafOfModules.TensorSheafification.tensorSheaf` on the nose.

This is `extendScalarsMonoidalLocalized` composed with the two identity-functor comparisons
between the strict and the localized spellings of the monoidal structure on sheaves of
modules. -/
@[instance_reducible]
noncomputable def extendScalarsStrictMonoidal :
    (extendScalarsFunctor θ h₁ h₂).Monoidal :=
  letI := extendScalarsLocalizedMonoidal θ h₁ h₂
  letI := Stacks.SheafOfModules.SliceRestriction.toLocalizedMonoidalMonoidal A₁ h₁
  letI := Stacks.SheafOfModules.SliceRestriction.fromLocalizedMonoidalMonoidal A₂ h₂
  inferInstanceAs ((Stacks.SheafOfModules.Strict.toLocalizedMonoidal A₁ h₁ ⋙
    extendScalarsLocalized θ h₁ h₂ ⋙
      Stacks.SheafOfModules.SliceRestriction.fromLocalizedMonoidal A₂ h₂).Monoidal)

end Strict

end ExtendScalarsMonoidal

/-! ## Extension of scalars along the structure map of a morphism of ringed topoi -/

section RingedSite

universe w' v' u'

open CategoryTheory.Sheaf AlgebraicGeometry Stacks.Sheaves.ToposPushforward

variable {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y)

/-- The monoidal structure of Tag 01CA on sheaves of modules over the inverse image of the
structure sheaf of the target, named at the `inverseImageRingSheaf` spelling of that sheaf of
rings so that instance search finds it there. -/
@[instance_reducible]
noncomputable def inverseImageMonoidalCategory :
    MonoidalCategory
      (SheafOfModules.{w}
        (inverseImageRingSheaf f.toToposHom (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))) :=
  Stacks.SheafOfModules.Strict.monoidalCategory (inverseImageStructureCommRing f)
    (inverseImageRingSheaf f.toToposHom (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)).property

/-- The monoidal structure of Tag 01CA on sheaves of modules on a ringed topos, named at the
`Stacks.SheafOfModules.Tensor.ringSheaf` spelling of its sheaf of rings. -/
@[instance_reducible]
noncomputable def structureMonoidalCategory :
    MonoidalCategory (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) :=
  Stacks.SheafOfModules.Strict.monoidalCategory X.O.obj
    (Stacks.SheafOfModules.Tensor.ringSheaf X.O).property

/-- **Extension of scalars along the inverse-image form `f⁻¹O_D ⟶ O_C` of the structure map of a
morphism of ringed topoi is a monoidal functor**, for the monoidal structure of Tag 01CA on each
side. This is the second of the two factors of the pullback of Stacks 03D6 part (2); the first,
the inverse image of Stacks 03D2, is not treated here. -/
@[instance_reducible]
noncomputable def extendScalarsFSharpMonoidal :
    letI := inverseImageMonoidalCategory f
    letI := structureMonoidalCategory (X := X)
    (extendScalarsFSharp f).Monoidal :=
  extendScalarsStrictMonoidal (fSharpCommRing f)
    (inverseImageRingSheaf f.toToposHom (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)).property
    (Stacks.SheafOfModules.Tensor.ringSheaf X.O).property

end RingedSite

end Stacks.Sheaves.RingedToposModules

end
