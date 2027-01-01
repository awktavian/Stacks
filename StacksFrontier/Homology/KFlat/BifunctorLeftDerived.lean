module

public import StacksFrontier.Homology.KFlat.BifunctorLocalization
public import StacksFrontier.CategoryTheory.Localization.LeftDerivedByResolutions
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTwo
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Product

/-!
# The K-flat derived bifunctor is a left derived bifunctor

For an additive bifunctor `F : A ⥤ B ⥤ D` between abelian categories,
`CochainComplex.KFlatBifunctor.derivedBifunctor F : D(A) ⥤ D(B) ⥤ D(D)` is constructed by
descending `Tot(F(-, -))` along the localizations of the (left) K-flat objects
(`CategoryTheory.Localization.lift₂`). This file characterises it by Mathlib's universal
property: it is the left derived bifunctor (`CategoryTheory.Functor.IsLeftDerivedFunctor₂`) of
`Tot(F(-, -)) : K(A) ⥤ K(B) ⥤ D(D)` with respect to the quasi-isomorphisms in both variables.

The inclusions of the left K-flat objects of `K(A)` and of the K-flat objects of `K(B)` are left
derivability structures, hence so is their product (`CategoryTheory.LocalizerMorphism.prod`).
`Tot(F(-, -))` inverts the quasi-isomorphisms between (left) K-flat objects
(`CochainComplex.KFlatBifunctor.kFlatToDerived_inverts`), so its uncurried form has a total left
derived functor, and `derivedBifunctor F` is identified with it, because both restrict to
`Tot(F(-, -))` on pairs of (left) K-flat objects.

## Main definitions

* `CochainComplex.KFlatBifunctor.uncurryDerivedBifunctorIso`: `derivedBifunctor F`, uncurried, is
  the total left derived functor of `Tot(F(-, -))`.
* `CochainComplex.KFlatBifunctor.derivedBifunctorCounit`: the natural transformation from
  `derivedBifunctor F` precomposed with `Qh` in both variables to `Tot(F(-, -))`.

## Main results

* `CochainComplex.KFlatBifunctor.derivedBifunctor_isLeftDerivedFunctor₂` (instance):
  `derivedBifunctorCounit F` exhibits `derivedBifunctor F` as the left derived bifunctor of
  `Tot(F(-, -))` with respect to the quasi-isomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

/-- The inclusion of the K-flat objects of `K(B)` is a left derivability structure for the
quasi-isomorphisms, as soon as every object has a K-flat resolution. -/
instance kFlatLocalizer_isLeftDerivabilityStructure [(kFlatLocalizer F).HasLeftResolutions] :
    (kFlatLocalizer F).IsLeftDerivabilityStructure :=
  have : (LeftDerivedByResolutions.inclusionLocalizerMorphism
      (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)) (kFlatObjects F)).HasLeftResolutions :=
    ‹(kFlatLocalizer F).HasLeftResolutions›
  LeftDerivedByResolutions.isLeftDerivabilityStructure_inclusionLocalizerMorphism _ _

/-- The inclusion of the left K-flat objects of `K(A)` is a left derivability structure for the
quasi-isomorphisms, as soon as every object has a left K-flat resolution. -/
instance kFlatLocalizerLeft_isLeftDerivabilityStructure
    [(kFlatLocalizerLeft F).HasLeftResolutions] :
    (kFlatLocalizerLeft F).IsLeftDerivabilityStructure :=
  have : (LeftDerivedByResolutions.inclusionLocalizerMorphism
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) (kFlatObjectsLeft F)).HasLeftResolutions :=
    ‹(kFlatLocalizerLeft F).HasLeftResolutions›
  LeftDerivedByResolutions.isLeftDerivabilityStructure_inclusionLocalizerMorphism _ _

variable [HasDerivedCategory D]

/-- `Tot(F(-, -))` on the homotopy categories, landing in the derived category `D(D)`. -/
abbrev homotopyToDerivedBifunctor :
    HomotopyCategory A (ComplexShape.up ℤ) ⥤ HomotopyCategory B (ComplexShape.up ℤ) ⥤
      DerivedCategory D :=
  homotopyBifunctor F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Qh

/-- The product of the two K-flat inclusions derives `Tot(F(-, -))`: it inverts the
quasi-isomorphisms between pairs of (left) K-flat objects. -/
theorem derives_homotopyToDerivedBifunctor :
    ((kFlatLocalizerLeft F).prod (kFlatLocalizer F)).Derives
      (Functor.uncurry.obj (homotopyToDerivedBifunctor F)) :=
  kFlatToDerived_inverts F

variable [HasDerivedCategory A] [HasDerivedCategory B]
  [(kFlatLocalizerLeft F).HasLeftResolutions] [(kFlatLocalizer F).HasLeftResolutions]

/-- `Tot(F(-, -))`, uncurried, has a pointwise left derived functor with respect to the
quasi-isomorphisms in both variables. -/
instance hasPointwiseLeftDerivedFunctor_homotopyToDerivedBifunctor :
    (Functor.uncurry.obj (homotopyToDerivedBifunctor F)).HasPointwiseLeftDerivedFunctor
      ((HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).prod
        (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))) :=
  (derives_homotopyToDerivedBifunctor F).hasPointwiseLeftDerivedFunctor

/-- The counit of the total left derived functor of `Tot(F(-, -))` is an isomorphism on the pairs
of (left) K-flat objects. -/
theorem isIso_whiskerLeft_totalLeftDerivedCounit :
    IsIso (Functor.whiskerLeft ((kFlatLocalizerLeft F).prod (kFlatLocalizer F)).functor
      ((Functor.uncurry.obj (homotopyToDerivedBifunctor F)).totalLeftDerivedCounit
        ((DerivedCategory.Qh (C := A)).prod (DerivedCategory.Qh (C := B)))
        ((HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).prod
          (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))))) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun X ↦ (derives_homotopyToDerivedBifunctor F).isIso' _ X

/-- **The derived bifunctor, uncurried, is the total left derived functor of `Tot(F(-, -))`**:
both restrict to `Tot(F(-, -))` on the pairs of (left) K-flat objects, and these localize to
`D(A) × D(B)`. -/
def uncurryDerivedBifunctorIso :
    Functor.uncurry.obj (derivedBifunctor F) ≅
      (Functor.uncurry.obj (homotopyToDerivedBifunctor F)).totalLeftDerived
        ((DerivedCategory.Qh (C := A)).prod (DerivedCategory.Qh (C := B)))
        ((HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).prod
          (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))) :=
  haveI := isIso_whiskerLeft_totalLeftDerivedCounit F
  Localization.liftNatIso ((kFlatQLeft F).prod (kFlatQ F))
    ((kFlatQuasiIsoLeft F).prod (kFlatQuasiIso F)) (Functor.uncurry.obj (kFlatToDerived F))
    ((kFlatQLeft F).prod (kFlatQ F) ⋙
      (Functor.uncurry.obj (homotopyToDerivedBifunctor F)).totalLeftDerived
        ((DerivedCategory.Qh (C := A)).prod (DerivedCategory.Qh (C := B)))
        ((HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).prod
          (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))))
    _ _
    (asIso (Functor.whiskerLeft ((kFlatLocalizerLeft F).prod (kFlatLocalizer F)).functor
      ((Functor.uncurry.obj (homotopyToDerivedBifunctor F)).totalLeftDerivedCounit
        ((DerivedCategory.Qh (C := A)).prod (DerivedCategory.Qh (C := B)))
        ((HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).prod
          (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)))))).symm

/-- The counit of the left derived bifunctor `derivedBifunctor F`: the natural transformation
from `derivedBifunctor F`, precomposed with `Qh` in both variables, to `Tot(F(-, -))`. -/
def derivedBifunctorCounit :
    (((Functor.whiskeringLeft₂ (DerivedCategory D)).obj (DerivedCategory.Qh (C := A))).obj
      (DerivedCategory.Qh (C := B))).obj (derivedBifunctor F) ⟶ homotopyToDerivedBifunctor F :=
  Functor.whiskeringLeft₂HomEquiv.symm
    (Functor.whiskerLeft ((DerivedCategory.Qh (C := A)).prod (DerivedCategory.Qh (C := B)))
        (uncurryDerivedBifunctorIso F).hom ≫
      (Functor.uncurry.obj (homotopyToDerivedBifunctor F)).totalLeftDerivedCounit
        ((DerivedCategory.Qh (C := A)).prod (DerivedCategory.Qh (C := B)))
        ((HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).prod
          (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))))

/-- **`derivedBifunctor F` is the left derived bifunctor of `Tot(F(-, -))`** with respect to the
quasi-isomorphisms in both variables, with counit `derivedBifunctorCounit F`. -/
instance derivedBifunctor_isLeftDerivedFunctor₂ :
    (derivedBifunctor F).IsLeftDerivedFunctor₂ (derivedBifunctorCounit F)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
      (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)) := by
  rw [Functor.IsLeftDerivedFunctor₂, derivedBifunctorCounit, Equiv.apply_symm_apply,
    Functor.isLeftDerivedFunctor_iff_of_iso _
      ((Functor.uncurry.obj (homotopyToDerivedBifunctor F)).totalLeftDerivedCounit
        ((DerivedCategory.Qh (C := A)).prod (DerivedCategory.Qh (C := B)))
        ((HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).prod
          (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))))
      _ (uncurryDerivedBifunctorIso F) rfl]
  infer_instance

end CochainComplex.KFlatBifunctor
