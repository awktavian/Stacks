module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CohomologyPresheafLocallyZeroComparison
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Tactic.Ring
import StacksCore.Tactic.EgaSgaAttribute

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite Limits

namespace Stacks.Cohomology.Locality

universe u v w uC vC uA

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat]

/-- The coyoneda-side chain map (ℤ-indexed) induced by precomposition with `L g`, applied to
`I.cochainComplex`: `coyoneda(L U).mapHC.obj Ic ⟶ coyoneda(L Y).mapHC.obj Ic`. This is the
ℤ-extension building block of `homComplexMap`. -/
noncomputable def coyonedaPrecompZ (G : Sheaf J AddCommGrpCat.{u}) (I : InjectiveResolution G)
    {Y U : C} (g : Y ⟶ U) :
    ((preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) U))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I.cochainComplex ⟶
      ((preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) Y))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I.cochainComplex :=
  (NatTrans.mapHomologicalComplex
    (preadditiveCoyoneda.map (Quiver.Hom.op (freeYonedaMap (J := J) g)))
    (ComplexShape.up ℤ)).app I.cochainComplex

/-- **HomComplex precomposition chain map.** The map
`Hom(single (L U), Ic) ⟶ Hom(single (L Y), Ic)` induced by precomposition with `single (L g)`,
realized via transport of `coyonedaPrecompZ` through `homComplexSingleIsoCoyoneda`. By
construction the factor-C square commutes definitionally. -/
noncomputable def homComplexPrecomp (G : Sheaf J AddCommGrpCat.{u}) (I : InjectiveResolution G)
    {Y U : C} (g : Y ⟶ U) :
    ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
        (freeYonedaSheaf (J := J) U)).HomComplex I.cochainComplex ⟶
      ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
        (freeYonedaSheaf (J := J) Y)).HomComplex I.cochainComplex :=
  (homComplexSingleIsoCoyoneda (freeYonedaSheaf (J := J) U) I.cochainComplex).hom ≫
    coyonedaPrecompZ G I g ≫
    (homComplexSingleIsoCoyoneda (freeYonedaSheaf (J := J) Y) I.cochainComplex).inv

/-- The intrinsic HomComplex precomposition chain map by a chain map `φ : K' ⟶ K`:
on cochains it is `c ↦ (Cochain.ofHom φ).comp c`. Commutes with the Hom-complex differential
(no sign, since `δ` of a zero-cochain `ofHom φ` vanishes). -/
noncomputable def precompCM {C' : Type uC} [Category.{vC} C'] [Abelian C']
    {K K' L : CochainComplex C' ℤ} (φ : K' ⟶ K) :
    K.HomComplex L ⟶ K'.HomComplex L where
  f i := AddCommGrpCat.ofHom
    { toFun := fun (z : CochainComplex.HomComplex.Cochain K L i) =>
        (CochainComplex.HomComplex.Cochain.ofHom φ).comp z (zero_add i)
      map_zero' := by simp
      map_add' := by intro a b; simp [CochainComplex.HomComplex.Cochain.comp_add] }
  comm' := by
    intro i j hij
    have hij' : i + 1 = j := hij
    ext (z : CochainComplex.HomComplex.Cochain K L i)
    change (CochainComplex.HomComplex.δ i j ((CochainComplex.HomComplex.Cochain.ofHom φ).comp z
        (zero_add i)))
      = (CochainComplex.HomComplex.Cochain.ofHom φ).comp (CochainComplex.HomComplex.δ i j z)
          (zero_add j)
    rw [CochainComplex.HomComplex.δ_zero_cochain_comp _ _ j hij', CochainComplex.HomComplex.δ_ofHom]
    simp

/-- Precomposition by `φ : K' ⟶ K` as an additive map on `n`-cocycles. -/
noncomputable def cocyclePrecomp {C' : Type uC} [Category.{vC} C'] [Abelian C']
    {K K' L : CochainComplex C' ℤ} (φ : K' ⟶ K) (n : ℤ) :
    CochainComplex.HomComplex.Cocycle K L n →+ CochainComplex.HomComplex.Cocycle K' L n where
  toFun z := z.precomp φ
  map_zero' := by ext; simp [CochainComplex.HomComplex.Cocycle.precomp_coe]
  map_add' a b := by ext; simp [CochainComplex.HomComplex.Cocycle.precomp_coe,
    CochainComplex.HomComplex.Cochain.comp_add]

/-- Precomposition sends coboundaries to coboundaries, hence descends to cohomology classes. -/
lemma coboundaries_le_ker {C' : Type uC} [Category.{vC} C'] [Abelian C']
    {K K' L : CochainComplex C' ℤ} (φ : K' ⟶ K) (n : ℤ) :
    CochainComplex.HomComplex.coboundaries K L n
      ≤ ((CochainComplex.HomComplex.CohomologyClass.mkAddMonoidHom K' L n).comp
          (cocyclePrecomp φ n)).ker := by
  intro α hα
  obtain ⟨m, hm, β, hβ⟩ := hα
  rw [AddMonoidHom.mem_ker]
  show CochainComplex.HomComplex.CohomologyClass.mk (α.precomp φ) = 0
  rw [CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff,
    CochainComplex.HomComplex.mem_coboundaries_iff _ m hm]
  refine ⟨(CochainComplex.HomComplex.Cochain.ofHom φ).comp β (zero_add m), ?_⟩
  rw [CochainComplex.HomComplex.Cocycle.precomp_coe,
    CochainComplex.HomComplex.δ_zero_cochain_comp _ _ n hm, CochainComplex.HomComplex.δ_ofHom]
  simp [hβ]

/-- The `commi` square for the left-homology map data of `precompCM φ`. -/
lemma commi_helper {C' : Type uC} [Category.{vC} C'] [Abelian C']
    {K K' L : CochainComplex C' ℤ} (φ : K' ⟶ K) (n : ℤ) :
    AddCommGrpCat.ofHom (cocyclePrecomp φ n) ≫ (CochainComplex.HomComplex.leftHomologyData K' L n).i
      = (CochainComplex.HomComplex.leftHomologyData K L n).i ≫
        ((HomologicalComplex.shortComplexFunctor AddCommGrpCat (ComplexShape.up ℤ) n).map
          (precompCM (L := L) φ)).τ₂ := by
  ext (z : CochainComplex.HomComplex.Cocycle K L n)
  show ((z.precomp φ : CochainComplex.HomComplex.Cocycle K' L n) :
      CochainComplex.HomComplex.Cochain K' L n)
      = (CochainComplex.HomComplex.Cochain.ofHom φ).comp (z : CochainComplex.HomComplex.Cochain K L
          n) (zero_add n)
  rw [CochainComplex.HomComplex.Cocycle.precomp_coe]

/-- The `commf'` square for the left-homology map data of `precompCM φ`. -/
lemma commf'_helper {C' : Type uC} [Category.{vC} C'] [Abelian C']
    {K K' L : CochainComplex C' ℤ} (φ : K' ⟶ K) (n : ℤ) :
    (CochainComplex.HomComplex.leftHomologyData K L n).f' ≫ AddCommGrpCat.ofHom (cocyclePrecomp φ n)
      = ((HomologicalComplex.shortComplexFunctor AddCommGrpCat (ComplexShape.up ℤ) n).map
          (precompCM (L := L) φ)).τ₁ ≫ (CochainComplex.HomComplex.leftHomologyData K' L n).f' := by
  refine (cancel_mono (CochainComplex.HomComplex.leftHomologyData K' L n).i).mp ?_
  rw [Category.assoc, commi_helper (K := K) (K' := K') (L := L) φ n, ← Category.assoc,
    (CochainComplex.HomComplex.leftHomologyData K L n).f'_i,
    ← ((HomologicalComplex.shortComplexFunctor AddCommGrpCat (ComplexShape.up ℤ) n).map
      (precompCM (L := L) φ)).comm₁₂, Category.assoc,
    (CochainComplex.HomComplex.leftHomologyData K' L n).f'_i]

/-- The left-homology map data of `precompCM φ` realizing `homologyMap (precompCM φ) n` on the
`Cocycle`/`CohomologyClass` model: `φK` is cocycle precomposition, `φH` is class precomposition. -/
noncomputable def precompLHMD {C' : Type uC} [Category.{vC} C'] [Abelian C']
    {K K' L : CochainComplex C' ℤ} (φ : K' ⟶ K) (n : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor AddCommGrpCat (ComplexShape.up ℤ) n).map (precompCM
          φ))
      (CochainComplex.HomComplex.leftHomologyData K L n)
      (CochainComplex.HomComplex.leftHomologyData K' L n) where
  φK := AddCommGrpCat.ofHom (cocyclePrecomp φ n)
  φH := AddCommGrpCat.ofHom
    (CochainComplex.HomComplex.CohomologyClass.descAddMonoidHom
      ((CochainComplex.HomComplex.CohomologyClass.mkAddMonoidHom K' L n).comp (cocyclePrecomp φ n))
      (coboundaries_le_ker φ n))
  commi := commi_helper φ n
  commf' := commf'_helper φ n
  commπ := by
    ext (z : CochainComplex.HomComplex.Cocycle K L n)
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
    rfl

/-- **Homology-level precomposition (intrinsic).** `homologyMap (precompCM φ)` sends the homology
class of a cocycle `z` to the class of `z.precomp φ`, transported through Mathlib's
`homologyAddEquiv`.
This is the genuine `LeftHomologyMapData`-level computation of `homologyMap`. -/
lemma precompCM_homologyAddEquiv_symm {C' : Type uC} [Category.{vC} C'] [Abelian C']
    {K K' L : CochainComplex C' ℤ} (φ : K' ⟶ K) (n : ℤ) (z : CochainComplex.HomComplex.Cocycle K L
        n) :
    HomologicalComplex.homologyMap (precompCM φ) n
        ((CochainComplex.HomComplex.homologyAddEquiv K L n).symm
          (CochainComplex.HomComplex.CohomologyClass.mk z))
      = (CochainComplex.HomComplex.homologyAddEquiv K' L n).symm
          (CochainComplex.HomComplex.CohomologyClass.mk (z.precomp φ)) := by
  have hmap : HomologicalComplex.homologyMap (precompCM φ) n
      = (CochainComplex.HomComplex.leftHomologyData K L n).homologyIso.hom ≫ (precompLHMD φ n).φH
        ≫ (CochainComplex.HomComplex.leftHomologyData K' L n).homologyIso.inv :=
    (precompLHMD φ n).homologyMap_eq
  have hφH : (AddCommGrpCat.Hom.hom (precompLHMD φ n).φH)
      (CochainComplex.HomComplex.CohomologyClass.mk z)
      = CochainComplex.HomComplex.CohomologyClass.mk (z.precomp φ) := by
    show (CochainComplex.HomComplex.CohomologyClass.descAddMonoidHom
        ((CochainComplex.HomComplex.CohomologyClass.mkAddMonoidHom K' L n).comp (cocyclePrecomp φ
            n))
        (coboundaries_le_ker φ n)) (CochainComplex.HomComplex.CohomologyClass.mk z) = _
    rw [CochainComplex.HomComplex.CohomologyClass.descAddMonoidHom_cohomologyClass]; rfl
  show (AddCommGrpCat.Hom.hom (HomologicalComplex.homologyMap (precompCM φ) n))
      ((CochainComplex.HomComplex.leftHomologyData K L n).homologyIso.addCommGroupIsoToAddEquiv.symm
        (CochainComplex.HomComplex.CohomologyClass.mk z))
    = (CochainComplex.HomComplex.leftHomologyData K' L n).homologyIso.addCommGroupIsoToAddEquiv.symm
        (CochainComplex.HomComplex.CohomologyClass.mk (z.precomp φ))
  rw [hmap]
  show (AddCommGrpCat.Hom.hom ((CochainComplex.HomComplex.leftHomologyData K L n).homologyIso.hom
        ≫ (precompLHMD φ n).φH ≫ (CochainComplex.HomComplex.leftHomologyData K' L
            n).homologyIso.inv))
      ((CochainComplex.HomComplex.leftHomologyData K L n).homologyIso.inv
        (CochainComplex.HomComplex.CohomologyClass.mk z))
    = (CochainComplex.HomComplex.leftHomologyData K' L n).homologyIso.inv
        (CochainComplex.HomComplex.CohomologyClass.mk (z.precomp φ))
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, Iso.inv_hom_id_apply, hφH]

/-- **`SmallShiftedHom` precomposition compatibility.** Composing `mk₀ φ` (a degree-0 small shifted
hom) with `mk q s` equals `mk q (φ ≫ s)`. Proved by injectivity of `SmallShiftedHom.equiv` into the
derived category, using `ShiftedHom.mk₀_comp`. -/
lemma smallComp_mk₀_mk {C' : Type uC} [Category.{vC} C'] [Abelian C']
    {X Y Z : CochainComplex C' ℤ} (sg : Y ⟶ X) {n : ℤ} (s : ShiftedHom X Z n)
    [Localization.HasSmallLocalizedShiftedHom (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))
        ℤ Y X]
    [Localization.HasSmallLocalizedShiftedHom (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))
        ℤ X Z]
    [Localization.HasSmallLocalizedShiftedHom (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))
        ℤ Y Z]
    [Localization.HasSmallLocalizedShiftedHom (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))
        ℤ Z Z] :
    (Localization.SmallShiftedHom.mk₀ (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ)) 0 rfl
        sg).comp
        (Localization.SmallShiftedHom.mk _ s) (add_zero n)
      = Localization.SmallShiftedHom.mk _ (sg ≫ s) := by
  let : HasDerivedCategory C' := HasDerivedCategory.standard C'
  apply (Localization.SmallShiftedHom.equiv (HomologicalComplex.quasiIso C' (ComplexShape.up ℤ))
    (DerivedCategory.Q)).injective
  rw [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_mk₀,
    Localization.SmallShiftedHom.equiv_mk, Localization.SmallShiftedHom.equiv_mk,
    ShiftedHom.mk₀_comp]
  show DerivedCategory.Q.map sg ≫ ShiftedHom.map s DerivedCategory.Q
    = ShiftedHom.map (sg ≫ s) DerivedCategory.Q
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]

/-- **Obligation D2.** `homComplexPrecomp` (the coyoneda-transport precomposition chain map) equals
the intrinsic `HomComplex` precomposition `precompCM` by `single (L g)`. Proved from the degreewise
naturality of `Cochain.fromSingleEquiv` under precomposition (`Cochain.fromSingleMk_precomp`). -/
lemma factorD2 (G : Sheaf J AddCommGrpCat.{u}) (I : InjectiveResolution G) {Y U : C} (g : Y ⟶ U) :
    homComplexPrecomp G I g
      = precompCM ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).map
          (freeYonedaMap (J := J) g)) := by
  have hsq :
      precompCM ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).map (freeYonedaMap (J
          := J) g))
          ≫ (homComplexSingleIsoCoyoneda (freeYonedaSheaf (J := J) Y) I.cochainComplex).hom
        = (homComplexSingleIsoCoyoneda (freeYonedaSheaf (J := J) U) I.cochainComplex).hom
            ≫ coyonedaPrecompZ G I g := by
    ext j (c : CochainComplex.HomComplex.Cochain _ _ j)
    obtain ⟨f, rfl⟩ := CochainComplex.HomComplex.Cochain.fromSingleMk_surjective c j (by ring)
    simp only [HomologicalComplex.comp_f, homComplexSingleIsoCoyoneda, coyonedaPrecompZ, precompCM,
      HomologicalComplex.Hom.isoOfComponents_hom_f, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
      AddEquiv.toAddCommGrpIso_hom, AddEquiv.coe_toAddMonoidHom,
      NatTrans.mapHomologicalComplex_app_f, AddCommGrpCat.hom_ofHom]
    show (CochainComplex.HomComplex.Cochain.fromSingleEquiv (by ring : (0:ℤ)+j=j))
        ((CochainComplex.HomComplex.Cochain.ofHom
            ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).map (freeYonedaMap (J :=
                J) g))).comp
          (CochainComplex.HomComplex.Cochain.fromSingleMk f (by ring : (0:ℤ)+j=j)) (zero_add j))
      = freeYonedaMap (J := J) g ≫ (CochainComplex.HomComplex.Cochain.fromSingleEquiv (by ring :
          (0:ℤ)+j=j))
          (CochainComplex.HomComplex.Cochain.fromSingleMk f (by ring : (0:ℤ)+j=j))
    rw [← CochainComplex.HomComplex.Cochain.fromSingleMk_precomp,
      CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk,
      CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  rw [homComplexPrecomp, ← Category.assoc, ← hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Factor D, the analytic kernel of the naturality.** The Mathlib comparison `homologyAddEquiv`
intertwines the cohomology-class precomposition `clPrecomp g` (precomposition by `single (L g)`,
defined at the `SmallShiftedHom` level) with `homologyMap` of the Hom-complex precomposition chain
map `homComplexPrecomp g`. This is a `SmallShiftedHom`/`Cocycle`-level compatibility of
`equivOfIsKInjective`/`homologyAddEquiv` with precomposition, not a consequence of
`extEquivHomComplexHomology_naturality`, so the argument is not circular. -/
theorem factorD_clPrecomp (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) {Y U : C} (g : Y ⟶ U)
    (cls : CochainComplex.HomComplex.CohomologyClass
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
          (freeYonedaSheaf (J := J) U)) I.cochainComplex (↑n)) :
    (CochainComplex.HomComplex.homologyAddEquiv
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
          (freeYonedaSheaf (J := J) Y)) I.cochainComplex (↑n)).symm
        (clPrecomp G I n g cls)
      = HomologicalComplex.homologyMap (homComplexPrecomp G I g) (↑n)
          ((CochainComplex.HomComplex.homologyAddEquiv
            ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
              (freeYonedaSheaf (J := J) U)) I.cochainComplex (↑n)).symm cls) := by
  apply (CochainComplex.HomComplex.homologyAddEquiv
      ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
        (freeYonedaSheaf (J := J) Y)) I.cochainComplex (↑n)).injective
  rw [AddEquiv.apply_symm_apply]
  apply CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective.injective
  rw [clPrecomp, Equiv.apply_symm_apply]
  -- Pick a cocycle representative of `cls`.
  obtain ⟨z, rfl⟩ := CochainComplex.HomComplex.CohomologyClass.mk_surjective cls
  -- D2: replace the coyoneda-transport precomposition by the intrinsic one, then compute homology.
  rw [factorD2,
    precompCM_homologyAddEquiv_symm
      ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).map (freeYonedaMap (J := J) g))
          (↑n) z,
    AddEquiv.apply_symm_apply]
  -- Both sides are now `equivOfIsKInjective` of cohomology classes; convert to
  -- `SmallShiftedHom.mk`.
  rw [CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective_apply,
    CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective_apply,
    CochainComplex.HomComplex.CohomologyClass.toSmallShiftedHom_mk,
    CochainComplex.HomComplex.CohomologyClass.toSmallShiftedHom_mk,
    CochainComplex.HomComplex.Cocycle.equivHomShift_symm_precomp,
    smallComp_mk₀_mk]

/-- Auxiliary: `auxIso` transported along an equality of `Option`-indices, expressed via
`eqToHom` conjugation. -/
lemma auxIso_hom_congr
    {C' D : Type uC} [Category.{vC} C'] [Category.{vC} D] [Abelian C'] [Abelian D]
    (F : C' ⥤ D) [F.Additive] (X : CochainComplex C' ℕ) {o o' : Option ℕ} (h : o = o') :
    (auxIso F X o).hom = eqToHom (by rw [h]) ≫ (auxIso F X o').hom ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- Auxiliary: a natural transformation's component transported along an equality of objects,
expressed via `eqToHom` conjugation. -/
lemma tau_app_congr
    {C' D : Type uC} [Category.{vC} C'] [Category.{vC} D]
    {F F' : C' ⥤ D} (τ : F ⟶ F') {Y Z : C'}
    (h : Y = Z) (p1 : F.obj Y = F.obj Z) (p2 : F'.obj Z = F'.obj Y) :
    τ.app Y = eqToHom p1 ≫ τ.app Z ≫ eqToHom p2 := by
  subst h; simp

/-- **Factor B, chain-level helper.** Naturality of `mapExtendIso` in the additive-functor
variable along `τ : F ⟶ F'`: the comparison `mapExtendIso` intertwines `mapHomologicalComplex τ`
(ℤ-level, on the extension) with `extendMap` of `mapHomologicalComplex τ` (ℕ-level). The `none`
component is handled by the zero object; the `some a` component is the naturality of `τ` conjugated
by the `extend.XIso` identifications. -/
lemma mapExtendIso_naturality
    {C' D : Type uC} [Category.{vC} C'] [Category.{vC} D] [Abelian C'] [Abelian D]
    {F F' : C' ⥤ D} [F.Additive] [F'.Additive] (τ : F ⟶ F') (X : CochainComplex C' ℕ) :
    (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app
        (HomologicalComplex.extend X ComplexShape.embeddingUpNat) ≫ (mapExtendIso F' X).hom
      = (mapExtendIso F X).hom ≫
        HomologicalComplex.extendMap
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℕ)).app X)
          ComplexShape.embeddingUpNat := by
  ext i'
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  simp only [mapExtendIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    NatTrans.mapHomologicalComplex_app_f]
  show τ.app (HomologicalComplex.extend.X X (ComplexShape.embeddingUpNat.r i')) ≫
      (auxIso F' X (ComplexShape.embeddingUpNat.r i')).hom = _
  obtain (h | ⟨a, ha⟩) := (ComplexShape.embeddingUpNat.r i').eq_none_or_eq_some
  · exact (HomologicalComplex.extend.isZero_X
      ((F'.mapHomologicalComplex (ComplexShape.up ℕ)).obj X) h).eq_of_tgt _ _
  · have hf : ComplexShape.embeddingUpNat.f a = i' :=
      ComplexShape.embeddingUpNat.f_eq_of_r_eq_some ha
    subst hf
    rw [HomologicalComplex.extendMap_f _ _ rfl]
    rw [auxIso_hom_congr F X ha, auxIso_hom_congr F' X ha]
    simp only [auxIso, HomologicalComplex.extendXIso, HomologicalComplex.extend.XIso,
      Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
      NatTrans.mapHomologicalComplex_app_f,
      eqToHom_trans, eqToHom_map]
    have hY : HomologicalComplex.extend.X X
        (ComplexShape.embeddingUpNat.r (ComplexShape.embeddingUpNat.f a)) = X.X a := by rw [ha]; rfl
    rw [tau_app_congr τ hY (by rw [hY]) (by rw [hY])]
    generalize_proofs i1 i2 i3 i4 i5 i6 o1 o2 o3 i7 o4 o5 o6
    have m1 : eqToHom o4 ≫ eqToHom o5 = eqToHom o1 := by rw [eqToHom_trans]
    have m2 : eqToHom o2 ≫ eqToHom o3 = eqToHom o6 := by rw [eqToHom_trans]
    rw [Category.assoc, Category.assoc, m2]
    conv_rhs => rw [← Category.assoc]
    exact (congrArg (· ≫ τ.app (X.X a) ≫ eqToHom o6) m1).symm

end Stacks.Cohomology.Locality
