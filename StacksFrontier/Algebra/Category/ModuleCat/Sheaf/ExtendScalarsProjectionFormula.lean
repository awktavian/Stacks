module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExtendScalarsCancelTensor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExtendScalarsRestrictTensor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatChangeOfRingsComparison
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatSquareZeroThickening
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardTensorMap
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackLeftUnitality

/-!
# The projection formula for extension of scalars

Let `α : O₁ ⟶ O₂` be a morphism of sheaves of commutative rings on a site `(C, J)`, let `H` be a
sheaf of `O₁`-modules and `G` a sheaf of `O₂`-modules. The adjunction of **Stacks 03CZ** between
extension and restriction of scalars has a projection-formula map

`H ⊗_{O₁} G|_{O₁} ⟶ (O₂ ⊗_{O₁} H) ⊗_{O₂} G`,

the adjoint transpose of the base change of **Stacks 03CU** followed by the counit in the second
factor. This file proves it is an isomorphism, which sectionwise is
`TensorProduct.AlgebraTensorModule.cancelBaseChange`.

This is the change-of-rings half of the projection formula of a morphism of ringed topoi: the
pullback of Stacks 03D6 part (2) is the inverse image of Stacks 03D2 followed by extension of
scalars along `f♯`, so by
`Stacks.ProjectionFormula.adjunctionTensorMapSnd_comp` the projection-formula map of a morphism
of ringed topoi splits into the inverse-image factor and the factor treated here.

## Main definitions

* `Stacks.ExtendScalarsProjection.extendScalarsTensorNatTrans`: the base change of Stacks 03CU as a
  natural transformation `(- ⊗ -) ⋙ extendScalars ⟶ (extendScalars × extendScalars) ⋙ (- ⊗ -)`,
  which is the shape `Stacks.ProjectionFormula.adjunctionTensorMapSnd` consumes.
* `Stacks.ExtendScalarsProjection.extendScalarsProjectionMap`: the projection-formula map above.
* `Stacks.ExtendScalarsProjection.restrictScalarsTensorSheafificationIso`: restriction of scalars
  commutes with the sealed sheafification `Stacks.SheafOfModules.Tensor.sheafification`.
* `Stacks.ExtendScalarsProjection.flatExtendScalarsIsoExtendScalars`: the extension of scalars
  `Stacks.FlatChangeOfRings.extendScalars` of the cancellation is isomorphic to the extension of
  scalars `Stacks.Sheaves.RingedToposModules.extendScalars` of Stacks 03CZ.

## Main results

* `Stacks.ExtendScalarsProjection.isIso_sheafification_map_presheafCancelComparison'`: the
  sheafification of the presheaf-level cancellation comparison is an isomorphism.
* `ExtendScalarsProjection.extendScalarsProjectionMap_comp_restrictScalarsSheafificationIso`: the
  projection-formula map **is** the cancellation of the base change, read through the commutation
  of restriction of scalars with sheafification and the comparison of the two extensions of
  scalars.
* `Stacks.ExtendScalarsProjection.isIso_extendScalarsProjectionMap`: **the projection-formula map
  is an isomorphism.**

## Implementation notes

Invertibility is *not* an instance of
`Stacks.ProjectionFormula.isIso_adjunctionTensorMapSnd`: that criterion asks for the counit of the
adjunction at `G` and its unit at `H ⊗ G|` to be invertible, and neither is, already for
`O₁ = ℤ` and `O₂ = ℤ[t]` constant — the counit there is the multiplication `ℤ[t] ⊗_ℤ G ⟶ G`,
which is not injective. What makes the map invertible is the cancellation of a base change, so
what is proved is the identification of the map with the one the cancellation supplies,
`Stacks.FlatChangeOfRings.cancelExtendScalarsTensorSheafIso'`. The half of that identification
which is purely about the cancellation is
`isIso_sheafification_map_presheafCancelComparison'`; the other half is one computation on the
image of a pure tensor of local sections, after which
`Stacks.SheafOfModules.FlatSquareZero.tensorSheaf_hom_ext` identifies the two morphisms, both
being morphisms out of a tensor product sheaf. Its inputs are:

* the adjoint transpose is the unit followed by the restriction of scalars of the comparison,
  `CategoryTheory.Adjunction.homEquiv_unit`;
* the unit of Stacks 03CZ followed by the base change of Stacks 03CU carries the image of
  `a ⊗ b` to the image of `(1 ⊗ a) ⊗ (1 ⊗ b)`, which is
  `Stacks.SheafOfModules.RingedToposPullback.extendScalarsTensorIso_hom_val_app_unit_tmul`;
* the counit in the second factor undoes the unit there, by the right triangle identity;
* the cancellation carries `a ⊗ b` to `(1 ⊗ a) ⊗ b`, which is
  `Stacks.FlatChangeOfRings.presheafCancelComparison'_apply`, and
  `Stacks.FlatChangeOfRings.cancelExtendScalarsTensorSheafIso'_hom` exhibits the cancellation as
  the sheafification of that comparison.

The two morphisms do not literally have the same target: the projection-formula map lands in the
restriction of scalars of a sheafification and the cancellation in the sheafification of a
restriction of scalars. The comparison of the two is `restrictScalarsTensorSheafificationIso`:
`AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso` (the identity on sections)
read through `Stacks.SheafOfModules.Tensor.sheafificationIso` on both sides, so that it carries
the sealed sheafification unit over `O₂` to the one over `O₁`
(`restrictScalarsTensorSheafificationIso_hom_app_unit`).
`Stacks.SheafOfModules.ExtendScalarsTensor.sheafifyRestrictIso` is the same comparison for
Mathlib's sheafification under the stronger `HasSheafify` hypothesis of its section, which is why
the weaker spelling is the one used here.

Nor do they extend scalars by the same functor. The cancellation is stated for
`Stacks.FlatChangeOfRings.extendScalars`, which sheafifies the sectionwise tensor product with
Mathlib's sheafification, and the projection-formula map is built from the adjunction of
`Stacks.Sheaves.RingedToposModules.extendScalars`, which sheafifies it with the sealed one. The
comparison of the two is `flatExtendScalarsIsoExtendScalars`, the inverse of
`Stacks.Sheaves.RingedToposModules.extendScalarsIsoFlatExtendScalars`; on sections it carries
Mathlib's sheafification unit to the sealed one
(`Stacks.Sheaves.RingedToposModules.extendScalarsIsoFlatExtendScalars_inv_app_unit`), so it is
applied to the cancellation in its first factor, where the image of `1 ⊗ a` sits.

**Why the computation is a term and not a rewrite.** The two spellings of the sheaf of rings
underlying a sheaf of commutative rings — `CategoryTheory.sheafCompose` applied to it, and the
pair of its underlying presheaf of rings with the sheaf condition — are definitionally equal only
at *default* transparency, so the statements this file composes are not simultaneously
type-correct at the `implicit` transparency level that `rw` checks its motives at. Each step is
therefore a `congrArg` glued with `Eq.trans`, where the defeq is discharged by the elaborator at
the seams; the one rewrite that is used, of the decomposition of the adjoint transpose named at
bare categories just below, is applied with its right-hand side left to unification rather than
written out, since writing the composite of the Stacks 03CU comparison with the counit in the
second factor exhausts the elaborator at these spellings.

## References

* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 05V4](https://stacks.math.columbia.edu/tag/05V4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct
open AlgebraicGeometry.SheafOfModules Stacks.Sheaves.RingedToposModules

universe v u w

namespace Stacks.ExtendScalarsProjection

open Stacks Stacks.PresheafOfModules.ChangeOfRings
open Stacks.FlatChangeOfRings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {O₁ O₂ : Sheaf J CommRingCat.{w}} (α : O₁ ⟶ O₂)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The sheaf condition on the underlying presheaf of rings of a sheaf of commutative rings, at
the spelling the change-of-rings adjunction of Stacks 03CZ takes it in. -/
lemma isSheaf_ringPresheaf_obj (O : Sheaf J CommRingCat.{w}) :
    Presheaf.IsSheaf J (ringPresheaf O.obj) :=
  (Stacks.SheafOfModules.Tensor.ringSheaf O).property

/-- **The base change of Stacks 03CU as a natural transformation of bifunctors**: the shape
`Stacks.ProjectionFormula.adjunctionTensorMapSnd` takes its comparison in. Its components are
`Stacks.Sheaves.RingedToposModules.extendScalarsTensorIso` and its naturality is
`Stacks.Sheaves.RingedToposModules.extendScalarsTensorIso_hom_naturality`. -/
def extendScalarsTensorNatTrans :
    (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor O₁)) ⋙
        Stacks.Sheaves.RingedToposModules.extendScalars J α.hom (isSheaf_ringPresheaf_obj O₁)
          (isSheaf_ringPresheaf_obj O₂) ⟶
      Functor.prod
            (Stacks.Sheaves.RingedToposModules.extendScalars J α.hom
              (isSheaf_ringPresheaf_obj O₁) (isSheaf_ringPresheaf_obj O₂))
            (Stacks.Sheaves.RingedToposModules.extendScalars J α.hom
              (isSheaf_ringPresheaf_obj O₁) (isSheaf_ringPresheaf_obj O₂)) ⋙
        (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor O₂)) where
  app PQ := (extendScalarsTensorIso α.hom (isSheaf_ringPresheaf_obj O₁)
    (isSheaf_ringPresheaf_obj O₂) PQ.1 PQ.2).hom
  naturality {PQ PQ'} uv := by
    obtain ⟨P, Q⟩ := PQ
    obtain ⟨P', Q'⟩ := PQ'
    obtain ⟨u, v⟩ := uv
    exact (congrArg (fun t ↦ (Stacks.Sheaves.RingedToposModules.extendScalars J α.hom
            (isSheaf_ringPresheaf_obj O₁) (isSheaf_ringPresheaf_obj O₂)).map t ≫
          (extendScalarsTensorIso α.hom (isSheaf_ringPresheaf_obj O₁)
            (isSheaf_ringPresheaf_obj O₂) P' Q').hom)
        (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map O₁ u v)).trans
      ((extendScalarsTensorIso_hom_naturality α.hom (isSheaf_ringPresheaf_obj O₁)
          (isSheaf_ringPresheaf_obj O₂) u v).trans
        (congrArg (fun t ↦ (extendScalarsTensorIso α.hom (isSheaf_ringPresheaf_obj O₁)
            (isSheaf_ringPresheaf_obj O₂) P Q).hom ≫ t)
          (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map O₂
            ((Stacks.Sheaves.RingedToposModules.extendScalars J α.hom
              (isSheaf_ringPresheaf_obj O₁) (isSheaf_ringPresheaf_obj O₂)).map u)
            ((Stacks.Sheaves.RingedToposModules.extendScalars J α.hom
              (isSheaf_ringPresheaf_obj O₁) (isSheaf_ringPresheaf_obj O₂)).map v))).symm)

/-- **The projection-formula map of the adjunction of Stacks 03CZ**,
`H ⊗_{O₁} G|_{O₁} ⟶ ((O₂ ⊗_{O₁} H) ⊗_{O₂} G)|_{O₁}`: the adjoint transpose of the base change
of Stacks 03CU followed by the counit in the second tensor factor. -/
def extendScalarsProjectionMap (H : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₁))
    (G : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₂)) :
    ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor O₁))).obj
        (H, (SheafOfModules.restrictScalars (commRingSheafMap J α.hom
          (isSheaf_ringPresheaf_obj O₁) (isSheaf_ringPresheaf_obj O₂))).obj G) ⟶
      (SheafOfModules.restrictScalars (commRingSheafMap J α.hom (isSheaf_ringPresheaf_obj O₁)
        (isSheaf_ringPresheaf_obj O₂))).obj
        (((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor O₂))).obj
          ((Stacks.Sheaves.RingedToposModules.extendScalars J α.hom (isSheaf_ringPresheaf_obj O₁)
            (isSheaf_ringPresheaf_obj O₂)).obj H, G)) :=
  Stacks.ProjectionFormula.adjunctionTensorMapSnd
    (extendRestrictScalarsAdjunction J α.hom (isSheaf_ringPresheaf_obj O₁)
      (isSheaf_ringPresheaf_obj O₂))
    ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor O₁)))
    ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor O₂)))
    (extendScalarsTensorNatTrans α) H G

/-- **The sheafification of the cancellation comparison is an isomorphism.** The comparison of
presheaves of `O₁`-modules of `Stacks.FlatChangeOfRings.presheafCancelComparison'` is not itself
invertible — its second factor is a sheafification unit — but its sheafification is, because on
underlying sheaves of abelian groups it is
`Stacks.FlatChangeOfRings.cancelExtendScalarsTensorSheafIso'` up to the comparisons
`Stacks.SheafOfModules.Tensor.sheafificationCompToSheaf`, and `SheafOfModules.toSheaf`
reflects isomorphisms. -/
lemma isIso_sheafification_map_presheafCancelComparison'
    (H : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₁))
    (G : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₂)) :
    IsIso ((Stacks.SheafOfModules.Tensor.sheafification O₁).map
      (presheafCancelComparison' α H G)) := by
  have hc := (Iso.eq_comp_inv _).mp ((cancelExtendScalarsTensorSheafIso'_hom α H G).trans
    (Category.assoc _ _ _).symm)
  simp only [Iso.app_hom] at hc
  rw [← isIso_iff_of_reflects_iso _
      (SheafOfModules.toSheaf (Stacks.SheafOfModules.Tensor.ringSheaf O₁)),
    ← Functor.comp_map,
    ← NatIso.naturality_2 (Stacks.SheafOfModules.Tensor.sheafificationCompToSheaf O₁),
    Functor.comp_map, ← Category.assoc, ← hc]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' (cancelExtendScalarsTensorSheafIso' α H G).isIso_hom
    ((Stacks.SheafOfModules.Tensor.sheafificationCompToSheaf O₂).app _).isIso_hom)
    ((Stacks.SheafOfModules.Tensor.sheafificationCompToSheaf O₁).app _).isIso_inv

/-- **The projection-formula map at a bifunctor given in curried form**, decomposed into the unit
of the adjunction and the restriction of the comparison followed by the counit in the second
factor, the counit factor being the action of the *partially applied* bifunctor `B.obj (L H)`.

Trading the uncurried action on the product morphism `𝟙 (L H) ×ₘ counit` for the curried action of
`B.obj (L H)` is the one step of the computation below that is not definitional: the uncurried
action is by construction `(B.map f₁).app _ ≫ (B.obj _).map f₂`, so an identity first component
has to be carried through `CategoryTheory.Functor.map_id`.

It is stated here over bare categories, where both sides are small and no spelling of the sheaf of
rings occurs. At the concrete sheaves of rings below, the two spellings
`Stacks.SheafOfModules.Tensor.ringSheaf O₂` and
`Stacks.Sheaves.RingedToposModules.commRingSheaf J O₂.obj _` of one sheaf of rings meet inside the
product morphism — `Stacks.ProjectionFormula.adjunctionTensorMapSnd` takes its category from the
adjunction and its bifunctor from `Stacks.SheafOfModules.Tensor.sheafTensor` — so the product
morphism there is not type-correct at the `implicit` transparency that `rw` and `simp` match at,
and neither of them fires on it. -/
private lemma adjunctionTensorMapSnd_uncurry {C' D' : Type*} [Category C'] [Category D']
    {Lf : C' ⥤ D'} {Rf : D' ⥤ C'} (adj : Lf ⊣ Rf) (A : C' × C' ⥤ C') (B : D' ⥤ D' ⥤ D')
    (β : A ⋙ Lf ⟶ Lf.prod Lf ⋙ Functor.uncurry.obj B) (H : C') (G : D') :
    Stacks.ProjectionFormula.adjunctionTensorMapSnd adj A (Functor.uncurry.obj B) β H G =
      adj.unit.app (A.obj (H, Rf.obj G)) ≫
        Rf.map (β.app (H, Rf.obj G) ≫ (B.obj (Lf.obj H)).map (adj.counit.app G)) := by
  have h : (Functor.uncurry.obj B).map (Prod.mkHom (𝟙 (Lf.obj H)) (adj.counit.app G)) =
      (B.obj (Lf.obj H)).map (adj.counit.app G) := by
    simp [Functor.uncurry]
  unfold Stacks.ProjectionFormula.adjunctionTensorMapSnd
  rw [Adjunction.homEquiv_unit, h]

/-- **Restriction of scalars commutes with the sealed sheafification**
`Stacks.SheafOfModules.Tensor.sheafification`: the comparison
`AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso`, read through
`Stacks.SheafOfModules.Tensor.sheafificationIso` on both sides. -/
def restrictScalarsTensorSheafificationIso
    (P : PresheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₂).obj) :
    (SheafOfModules.restrictScalars (ringSheafMap α)).obj
        ((Stacks.SheafOfModules.Tensor.sheafification O₂).obj P) ≅
      (Stacks.SheafOfModules.Tensor.sheafification O₁).obj
        ((PresheafOfModules.restrictScalars (ringSheafMap α).hom).obj P) :=
  (SheafOfModules.restrictScalars (ringSheafMap α)).mapIso
      ((Stacks.SheafOfModules.Tensor.sheafificationIso O₂).app P).symm ≪≫
    AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso (ringSheafMap α) P ≪≫
    (Stacks.SheafOfModules.Tensor.sheafificationIso O₁).app _

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The unit of the sealed sheafification, followed by
`Stacks.SheafOfModules.Tensor.sheafificationIso` backwards, is Mathlib's sheafification unit, on
sections. -/
private lemma sheafificationIso_inv_app_forgetUnit_apply (O : Sheaf J CommRingCat.{w})
    (P : PresheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O).obj) (U : Cᵒᵖ)
    (z : P.obj U) :
    PresheafOfModules.Hom.app
        ((Stacks.SheafOfModules.Tensor.sheafificationIso O).inv.app P).val U
        (PresheafOfModules.Hom.app
          ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction O).unit.app P) U z) =
      PresheafOfModules.Hom.app ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O).obj)).unit.app P) U z := by
  have h : ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O).obj)).unit.app P ≫
      (SheafOfModules.forget (Stacks.SheafOfModules.Tensor.ringSheaf O) ⋙
        PresheafOfModules.restrictScalars (𝟙 _)).map
          ((Stacks.SheafOfModules.Tensor.sheafificationIso O).hom.app P)) ≫
      (SheafOfModules.forget (Stacks.SheafOfModules.Tensor.ringSheaf O) ⋙
        PresheafOfModules.restrictScalars (𝟙 _)).map
          ((Stacks.SheafOfModules.Tensor.sheafificationIso O).inv.app P) =
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O).obj)).unit.app P := by
    rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app_app_apply,
    ← Stacks.SheafOfModules.Tensor.unit_comp_sheafificationIso_hom_app O P]
  exact PresheafOfModules.hom_congr_apply' h U z

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Mathlib's sheafification unit, followed by `Stacks.SheafOfModules.Tensor.sheafificationIso`,
is the unit of the sealed sheafification, on sections. -/
private lemma sheafificationIso_hom_app_unit_apply (O : Sheaf J CommRingCat.{w})
    (P : PresheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O).obj) (U : Cᵒᵖ)
    (z : P.obj U) :
    PresheafOfModules.Hom.app
        ((Stacks.SheafOfModules.Tensor.sheafificationIso O).hom.app P).val U
        (PresheafOfModules.Hom.app ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O).obj)).unit.app P) U z) =
      PresheafOfModules.Hom.app
        ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction O).unit.app P) U z := by
  rw [Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app_app_apply,
    ← Stacks.SheafOfModules.Tensor.unit_comp_sheafificationIso_hom_app O P]
  rfl

/-- On sections, `restrictScalarsTensorSheafificationIso` is the composite of its three factors. -/
private lemma restrictScalarsTensorSheafificationIso_hom_app_apply
    (P : PresheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₂).obj) (U : Cᵒᵖ)
    (t : ((Stacks.SheafOfModules.Tensor.sheafification O₂).obj P).val.obj U) :
    PresheafOfModules.Hom.app (restrictScalarsTensorSheafificationIso α P).hom.val U t =
      PresheafOfModules.Hom.app
        ((Stacks.SheafOfModules.Tensor.sheafificationIso O₁).hom.app
          ((PresheafOfModules.restrictScalars (ringSheafMap α).hom).obj P)).val U
        (PresheafOfModules.Hom.app
          (AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso
            (ringSheafMap α) P).hom.val U
          (PresheafOfModules.Hom.app
            ((Stacks.SheafOfModules.Tensor.sheafificationIso O₂).inv.app P).val U t)) :=
  rfl

/-- `AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso` carries the image of a
section under Mathlib's sheafification unit over `O₂` to its image under the unit over `O₁`. -/
private lemma restrictScalarsSheafificationIso_hom_app_unit_apply
    (P : PresheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₂).obj) (U : Cᵒᵖ)
    (z : P.obj U) :
    PresheafOfModules.Hom.app
        (AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso
          (ringSheafMap α) P).hom.val U
        (PresheafOfModules.Hom.app ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O₂).obj)).unit.app P) U z) =
      PresheafOfModules.Hom.app ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O₁).obj)).unit.app
        ((PresheafOfModules.restrictScalars (ringSheafMap α).hom).obj P)) U z := by
  rw [PresheafOfModules.sheafificationAdjunction_unit_app_eq,
    PresheafOfModules.sheafificationAdjunction_unit_app_eq]
  rfl

/-- `restrictScalarsTensorSheafificationIso` carries the image of a section under the unit of the
sealed sheafification over `O₂` to its image under the unit over `O₁`. -/
lemma restrictScalarsTensorSheafificationIso_hom_app_unit
    (P : PresheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₂).obj) (U : Cᵒᵖ)
    (z : P.obj U) :
    (restrictScalarsTensorSheafificationIso α P).hom.val.app U
        (((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction O₂).unit.app P).app U z) =
      ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction O₁).unit.app
        ((PresheafOfModules.restrictScalars (ringSheafMap α).hom).obj P)).app U z :=
  (restrictScalarsTensorSheafificationIso_hom_app_apply α P U _).trans
    ((congrArg (fun w ↦ PresheafOfModules.Hom.app
        ((Stacks.SheafOfModules.Tensor.sheafificationIso O₁).hom.app
          ((PresheafOfModules.restrictScalars (ringSheafMap α).hom).obj P)).val U
        (PresheafOfModules.Hom.app
          (AlgebraicGeometry.SheafOfModules.restrictScalarsSheafificationIso
            (ringSheafMap α) P).hom.val U w))
      (sheafificationIso_inv_app_forgetUnit_apply O₂ P U z)).trans
    ((congrArg (fun w ↦ PresheafOfModules.Hom.app
        ((Stacks.SheafOfModules.Tensor.sheafificationIso O₁).hom.app
          ((PresheafOfModules.restrictScalars (ringSheafMap α).hom).obj P)).val U w)
      (restrictScalarsSheafificationIso_hom_app_unit_apply α P U z)).trans
    (sheafificationIso_hom_app_unit_apply O₁
      ((PresheafOfModules.restrictScalars (ringSheafMap α).hom).obj P) U z)))

/-- **The two extensions of scalars along `α` met here are isomorphic**:
`Stacks.FlatChangeOfRings.extendScalars`, the one the cancellation comparison
`Stacks.FlatChangeOfRings.presheafCancelComparison'` is stated for, and
`Stacks.Sheaves.RingedToposModules.extendScalars`, the left adjoint of Stacks 03CZ that the
projection-formula map is built from. Both are the sectionwise tensor product `O₂ ⊗_{O₁} -`
followed by sheafification, the first by Mathlib's and the second by the sealed
`Stacks.SheafOfModules.Tensor.sheafification`: the isomorphism is the inverse of the comparison
`Stacks.Sheaves.RingedToposModules.extendScalarsIsoFlatExtendScalars` at `α`. -/
def flatExtendScalarsIsoExtendScalars :
    Stacks.FlatChangeOfRings.extendScalars α ≅
      Stacks.Sheaves.RingedToposModules.extendScalars J α.hom (isSheaf_ringPresheaf_obj O₁)
        (isSheaf_ringPresheaf_obj O₂) :=
  (Stacks.Sheaves.RingedToposModules.extendScalarsIsoFlatExtendScalars α).symm

/-- On sections, `flatExtendScalarsIsoExtendScalars` carries the image of a section under
Mathlib's sheafification unit `Stacks.FlatChangeOfRings.toExtendScalarsVal` to its image under the
unit of the sealed sheafification, which is the one the unit of Stacks 03CZ ends with. -/
private lemma flatExtendScalarsIsoExtendScalars_hom_app_toExtendScalarsVal_apply
    (H : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₁)) (U : Cᵒᵖ)
    (z : ((Stacks.FlatChangeOfRings.presheafExtendScalars α).obj H.val).obj U) :
    PresheafOfModules.Hom.app ((flatExtendScalarsIsoExtendScalars α).hom.app H).val U
        (PresheafOfModules.Hom.app (toExtendScalarsVal α H) U z) =
      PresheafOfModules.Hom.app ((commRingSheafificationAdjunction J O₂.obj
        (isSheaf_ringPresheaf_obj O₂)).unit.app ((changeOfRings α.hom).obj H.val)) U z :=
  Stacks.Sheaves.RingedToposModules.extendScalarsIsoFlatExtendScalars_inv_app_unit α H U z

open Stacks.SheafOfModules.RingedToposPullback in
/-- **The projection-formula map of Stacks 03CZ is the cancellation of a base change.** Composed
with the comparison `restrictScalarsTensorSheafificationIso` of restriction of scalars with the
sealed sheafification, the map

`H ⊗_{O₁} G|_{O₁} ⟶ ((O₂ ⊗_{O₁} H) ⊗_{O₂} G)|_{O₁}`

is the sheafification of `Stacks.FlatChangeOfRings.presheafCancelComparison'`, whose underlying
morphism of sheaves of abelian groups is
`Stacks.FlatChangeOfRings.cancelExtendScalarsTensorSheafIso'`, followed in the factor `O₂ ⊗_{O₁} H`
by the comparison `flatExtendScalarsIsoExtendScalars` of the extension of scalars that cancellation
is stated for with the one the projection-formula map is built from.

Both sides are morphisms out of a tensor product sheaf, so it is enough to compare them on the
image of a pure tensor `x ⊗ y` of local sections. There the left-hand side is the unit of
Stacks 03CZ followed by the base change of Stacks 03CU, which carries that image to the image of
`(1 ⊗ x) ⊗ (1 ⊗ y)`, followed by the counit in the second factor, which returns `y`; and the
right-hand side carries it to the image of `(1 ⊗ x) ⊗ y`. -/
theorem extendScalarsProjectionMap_comp_restrictScalarsSheafificationIso
    (H : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₁))
    (G : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₂)) :
    extendScalarsProjectionMap α H G ≫ (restrictScalarsTensorSheafificationIso α _).hom =
      (Stacks.SheafOfModules.Tensor.sheafification O₁).map
        (presheafCancelComparison' α H G ≫
          (PresheafOfModules.restrictScalars (ringSheafMap α).hom).map
            ((tensorRightOf O₂ G.val).map
              ((flatExtendScalarsIsoExtendScalars α).hom.app H).val)) := by
  refine Stacks.SheafOfModules.FlatSquareZero.tensorSheaf_hom_ext O₁ H
    ((SheafOfModules.restrictScalars (commRingSheafMap J α.hom
      (isSheaf_ringPresheaf_obj O₁) (isSheaf_ringPresheaf_obj O₂))).obj G) _ ?_
  intro U x y
  have key : extendScalarsProjectionMap α H G = _ :=
    adjunctionTensorMapSnd_uncurry
      (extendRestrictScalarsAdjunction J α.hom (isSheaf_ringPresheaf_obj O₁)
        (isSheaf_ringPresheaf_obj O₂)) _ _ (extendScalarsTensorNatTrans α) H G
  rw [key]
  have e1 :=
    Stacks.SheafOfModules.RingedToposPullback.extendScalarsTensorIso_hom_val_app_unit_tmul α.hom
    (isSheaf_ringPresheaf_obj O₁) (isSheaf_ringPresheaf_obj O₂) H
    ((SheafOfModules.restrictScalars (commRingSheafMap J α.hom
      (isSheaf_ringPresheaf_obj O₁) (isSheaf_ringPresheaf_obj O₂))).obj G) U x y
  have e2 := Stacks.SheafOfModules.FlatSquareZero.tensorLeft_map_tmul O₂
    ((Stacks.Sheaves.RingedToposModules.extendScalars J α.hom
      (isSheaf_ringPresheaf_obj O₁) (isSheaf_ringPresheaf_obj O₂)).obj H)
    ((extendRestrictScalarsAdjunction J α.hom (isSheaf_ringPresheaf_obj O₁)
      (isSheaf_ringPresheaf_obj O₂)).counit.app G) U
    (((extendRestrictScalarsAdjunction J α.hom (isSheaf_ringPresheaf_obj O₁)
      (isSheaf_ringPresheaf_obj O₂)).unit.app H).val.app U x)
    (((extendRestrictScalarsAdjunction J α.hom (isSheaf_ringPresheaf_obj O₁)
      (isSheaf_ringPresheaf_obj O₂)).unit.app
        ((SheafOfModules.restrictScalars (commRingSheafMap J α.hom
          (isSheaf_ringPresheaf_obj O₁) (isSheaf_ringPresheaf_obj O₂))).obj G)).val.app U y)
  have e3 : ((extendRestrictScalarsAdjunction J α.hom (isSheaf_ringPresheaf_obj O₁)
        (isSheaf_ringPresheaf_obj O₂)).counit.app G).val.app U
      (((extendRestrictScalarsAdjunction J α.hom (isSheaf_ringPresheaf_obj O₁)
        (isSheaf_ringPresheaf_obj O₂)).unit.app
          ((SheafOfModules.restrictScalars (commRingSheafMap J α.hom
            (isSheaf_ringPresheaf_obj O₁)
            (isSheaf_ringPresheaf_obj O₂))).obj G)).val.app U y) = y :=
    congrArg (fun k ↦ k.val.app U y)
      ((extendRestrictScalarsAdjunction J α.hom (isSheaf_ringPresheaf_obj O₁)
        (isSheaf_ringPresheaf_obj O₂)).right_triangle_components G)
  have e4 := (extendRestrictScalarsAdjunction_unit_val_app α.hom
      (isSheaf_ringPresheaf_obj O₁) (isSheaf_ringPresheaf_obj O₂) H U x).trans
    ((congrArg (fun z ↦ ((commRingSheafificationAdjunction J O₂.obj
        (isSheaf_ringPresheaf_obj O₂)).unit.app ((changeOfRings α.hom).obj H.val)).app U z)
      (changeOfRingsAdjunction_unit_app_apply α.hom H.val U x)).trans
    (flatExtendScalarsIsoExtendScalars_hom_app_toExtendScalarsVal_apply α H U _).symm)
  have e5 := congrArg (fun m ↦ m.app U (x ⊗ₜ[O₁.obj.obj U] y))
    ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction O₁).unit.naturality
      (presheafCancelComparison' α H G ≫
        (PresheafOfModules.restrictScalars (ringSheafMap α).hom).map
          ((tensorRightOf O₂ G.val).map ((flatExtendScalarsIsoExtendScalars α).hom.app H).val)))
  have e6 := presheafCancelComparison'_apply α H G U x y
  have chain := ((((congrArg (fun z ↦ (((Stacks.SheafOfModules.Tensor.sheafTensor (J := J) O₂).obj
                ((Stacks.Sheaves.RingedToposModules.extendScalars J α.hom
                  (isSheaf_ringPresheaf_obj O₁)
                  (isSheaf_ringPresheaf_obj O₂)).obj H)).map
              ((extendRestrictScalarsAdjunction J α.hom (isSheaf_ringPresheaf_obj O₁)
                (isSheaf_ringPresheaf_obj O₂)).counit.app G)).val.app U z) e1).trans e2).trans
          (congrArg (fun q ↦
              ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction O₂).unit.app
              (PresheafOfModules.tensorObj (O := O₂.obj)
                ((Stacks.Sheaves.RingedToposModules.extendScalars J α.hom
                  (isSheaf_ringPresheaf_obj O₁)
                  (isSheaf_ringPresheaf_obj O₂)).obj H).val G.val)).app U
            ((((extendRestrictScalarsAdjunction J α.hom (isSheaf_ringPresheaf_obj O₁)
              (isSheaf_ringPresheaf_obj O₂)).unit.app H).val.app U x) ⊗ₜ[O₂.obj.obj U] q))
            e3)).trans
        (congrArg (fun p ↦
            ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction O₂).unit.app
            (PresheafOfModules.tensorObj (O := O₂.obj)
              ((Stacks.Sheaves.RingedToposModules.extendScalars J α.hom
                (isSheaf_ringPresheaf_obj O₁)
                (isSheaf_ringPresheaf_obj O₂)).obj H).val G.val)).app U
          (p ⊗ₜ[O₂.obj.obj U] y)) e4)).trans
      ((congrArg (fun z ↦ ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction O₂).unit.app
          (PresheafOfModules.tensorObj (O := O₂.obj)
            ((Stacks.Sheaves.RingedToposModules.extendScalars J α.hom
              (isSheaf_ringPresheaf_obj O₁)
              (isSheaf_ringPresheaf_obj O₂)).obj H).val G.val)).app U
            (((PresheafOfModules.restrictScalars (ringSheafMap α).hom).map
              ((tensorRightOf O₂ G.val).map
                ((flatExtendScalarsIsoExtendScalars α).hom.app H).val)).app U z))
        e6.symm))
  exact (congrArg (fun z ↦ (restrictScalarsTensorSheafificationIso α _).hom.val.app U z)
      chain).trans ((restrictScalarsTensorSheafificationIso_hom_app_unit α _ U _).trans e5)

/-- **The projection-formula map of the adjunction of Stacks 03CZ is an isomorphism**:

`H ⊗_{O₁} G|_{O₁} ≅ ((O₂ ⊗_{O₁} H) ⊗_{O₂} G)|_{O₁}`

for every sheaf of `O₁`-modules `H` and every sheaf of `O₂`-modules `G`. No hypothesis on `α` and
none on `H` or `G` enters; sectionwise this is
`TensorProduct.AlgebraTensorModule.cancelBaseChange`.

By `extendScalarsProjectionMap_comp_restrictScalarsSheafificationIso` the map becomes, after
composition with an isomorphism, the sheafification of the cancellation comparison followed by
the sheafification of the comparison `flatExtendScalarsIsoExtendScalars` of the two extensions of
scalars; the first is invertible by `isIso_sheafification_map_presheafCancelComparison'`, and the
second is the image of an isomorphism. -/
theorem isIso_extendScalarsProjectionMap
    (H : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₁))
    (G : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₂)) :
    IsIso (extendScalarsProjectionMap α H G) := by
  have h1 : IsIso (extendScalarsProjectionMap α H G ≫
      (restrictScalarsTensorSheafificationIso α _).hom) := by
    rw [extendScalarsProjectionMap_comp_restrictScalarsSheafificationIso, Functor.map_comp]
    exact IsIso.comp_isIso' (isIso_sheafification_map_presheafCancelComparison' α H G)
      ((Stacks.SheafOfModules.Tensor.sheafification O₁).mapIso
        ((PresheafOfModules.restrictScalars (ringSheafMap α).hom).mapIso
          ((tensorRightOf O₂ G.val).mapIso ((SheafOfModules.forget _).mapIso
            ((flatExtendScalarsIsoExtendScalars α).app H))))).isIso_hom
  -- `IsIso` of the comparison is passed explicitly: the projection-formula map and the comparison
  -- are typed over two spellings of the sheaf of rings of `O₁`, which instance search does not
  -- identify
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Iso.isIso_hom _) h1

end Stacks.ExtendScalarsProjection

end
