module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CohomologyPresheafLocallyZeroNaturality
import Mathlib.Algebra.Category.Grp.Zero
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

set_option maxHeartbeats 1000000 in
-- this proof's elaboration needs more than the default heartbeat budget
/-- Morphism-level `(†)`: the naturality square of `homComplexHomologyEquivSectionHomology`
as `AddCommGrpCat`-morphisms. -/
theorem homComplexHomologyEquivSectionHomology_naturality_hom (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) {Y U : C} (g : Y ⟶ U) :
    homComplexMap G I n g ≫
        ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).mapIso
          ((NatIso.mapHomologicalComplex (eFun (J := J) Y) (ComplexShape.up ℕ)).app I.cocomplex) ≪≫
          ShortComplex.mapHomologyIso ((sectionComplex G I).sc n)
            ((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op Y))).hom
      = ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).mapIso
          ((NatIso.mapHomologicalComplex (eFun (J := J) U) (ComplexShape.up ℕ)).app I.cocomplex) ≪≫
          ShortComplex.mapHomologyIso ((sectionComplex G I).sc n)
            ((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op U))).hom ≫
          ((sectionComplex G I).homology n).map g.op := by
  -- `βV.hom = NatTrans.mapHomologicalComplex (eFun V).hom`, applied at `I.cocomplex`.
  -- Step 1: lift `eFun_naturality` through `NatTrans.mapHomologicalComplex` and `homologyFunctor`.
  have hstep1 :
      homComplexMap G I n g ≫
          (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).map
            ((NatIso.mapHomologicalComplex (eFun (J := J) Y) (ComplexShape.up ℕ)).app
                I.cocomplex).hom
        = (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).map
            ((NatIso.mapHomologicalComplex (eFun (J := J) U) (ComplexShape.up ℕ)).app
                I.cocomplex).hom ≫
          (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).map
            ((NatTrans.mapHomologicalComplex
              (Functor.whiskerLeft (sheafToPresheaf J AddCommGrpCat)
                ((evaluation Cᵒᵖ AddCommGrpCat.{u}).map g.op)) (ComplexShape.up ℕ)).app
              I.cocomplex) := by
    rw [homComplexMap, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    have he : ((NatIso.mapHomologicalComplex (eFun (J := J) Y) (ComplexShape.up ℕ)).app
          I.cocomplex).hom
        = (NatTrans.mapHomologicalComplex (eFun (J := J) Y).hom (ComplexShape.up ℕ)).app
            I.cocomplex := rfl
    have heU : ((NatIso.mapHomologicalComplex (eFun (J := J) U) (ComplexShape.up ℕ)).app
          I.cocomplex).hom
        = (NatTrans.mapHomologicalComplex (eFun (J := J) U).hom (ComplexShape.up ℕ)).app
            I.cocomplex := rfl
    rw [he, heU, ← NatTrans.comp_app, ← NatTrans.comp_app,
      ← NatTrans.mapHomologicalComplex_comp, ← NatTrans.mapHomologicalComplex_comp,
      eFun_naturality]
  have hstep2 :
      (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).map
            ((NatTrans.mapHomologicalComplex
              (Functor.whiskerLeft (sheafToPresheaf J AddCommGrpCat)
                ((evaluation Cᵒᵖ AddCommGrpCat.{u}).map g.op)) (ComplexShape.up ℕ)).app
                    I.cocomplex) ≫
          (ShortComplex.mapHomologyIso ((sectionComplex G I).sc n)
            ((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op Y))).hom
        = (ShortComplex.mapHomologyIso ((sectionComplex G I).sc n)
            ((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op U))).hom ≫
          ((sectionComplex G I).homology n).map g.op :=
    mapHomologyIso_evaluation_naturality G I n g
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom,
    ← Category.assoc, hstep1, Category.assoc, hstep2, Category.assoc]

/-- `(†)`: the free-Yoneda corepresentability iso `homComplexHomologyEquivSectionHomology`
intertwines the Hom-complex-homology map `homComplexMap` with the section-cohomology
restriction `(homology n).map g.op`. -/
theorem homComplexHomologyEquivSectionHomology_naturality (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) {Y U : C} (g : Y ⟶ U)
    (η : (homComplex G I U).homology n) :
    homComplexHomologyEquivSectionHomology G I n Y (homComplexMap G I n g η)
      = ((sectionComplex G I).homology n).map g.op
          (homComplexHomologyEquivSectionHomology G I n U η) := by
  exact ConcreteCategory.congr_hom
    (homComplexHomologyEquivSectionHomology_naturality_hom G I n g) η

/-- Naturality of the bridge `extEquivSectionHomology` along `g : Y ⟶ U`: it intertwines
the `Ext`-precomposition `extRestrict` with the section-cohomology restriction
`(homology n).map g.op`. -/
theorem extEquivSectionHomology_naturality (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) {Y U : C} (g : Y ⟶ U)
    (ξ : Abelian.Ext (freeYonedaSheaf (J := J) U) G n) :
    extEquivSectionHomology G I n Y (extRestrict G n g ξ)
      = ((sectionComplex G I).homology n).map g.op (extEquivSectionHomology G I n U ξ) := by
  simp only [extEquivSectionHomology, AddEquiv.trans_apply]
  rw [extEquivHomComplexHomology_naturality G I n g ξ,
    homComplexHomologyEquivSectionHomology_naturality G I n g]

/-- **Lemma D, the analytic kernel of 01FW.** For an injective resolution `I` of `G` and `n > 0`,
the `n`-th homology *presheaf* of the section complex `I^•(-)` is locally zero: every section
`η` over `U` is killed on a covering `S` of `U`. Proof: the *sheaf* cohomology of `I^•`
vanishes in degree `n > 0` (it is a resolution), and presheaf cohomology sheafifies
to sheaf cohomology by exactness of sheafification, so the presheaf `Hⁿ(I^•(-))`
has zero sheafification; finally a section with zero image in the sheafification dies on a
cover, via `GrothendieckTopology.Plus.eq_mk_iff_exists` /
`Presheaf.isLocallySurjective_toSheafify`. Works entirely in the `.{u}` universe (no
sheafification of `G.cohomologyPresheaf n`, which is `.{w}`). -/
@[sga "4 V 3.1" "special case"]
theorem injectiveResolution_homology_presheaf_locally_zero
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{max u v}]
    (G : Sheaf J AddCommGrpCat.{max u v}) (I : InjectiveResolution G) (n : ℕ) (hn : 0 < n)
    (U : C) (η : ((sectionComplex G I).homology n).obj (op U)) :
    ∃ S : J.Cover U, ∀ g : S.Arrow,
      ((sectionComplex G I).homology n).map g.f.op η = 0 := by
  -- Abbreviate the homology presheaf `P = Hⁿ(I^•(-))`.
  let P : Cᵒᵖ ⥤ AddCommGrpCat.{max u v} := (sectionComplex G I).homology n
  show ∃ S : J.Cover U, ∀ g : S.Arrow, P.map g.f.op η = 0
  -- The sheafification of `P` is the zero sheaf: applying the exact functor
  -- `presheafToSheaf` to `P` recovers the (degree `n>0`, hence zero) homology of the
  -- exact complex of sheaves `I.cocomplex`.
  have hz : IsZero ((presheafToSheaf J AddCommGrpCat.{max u v}).obj P) := by
    have e1 : (presheafToSheaf J AddCommGrpCat.{max u v}).obj P ≅
        (((presheafToSheaf J AddCommGrpCat.{max u v}).mapHomologicalComplex _).obj
          (sectionComplex G I)).homology n :=
      (ShortComplex.mapHomologyIso ((sectionComplex G I).sc n)
        (presheafToSheaf J AddCommGrpCat.{max u v})).symm
    have ecpx : ((presheafToSheaf J AddCommGrpCat.{max u v}).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (sectionComplex G I) ≅ I.cocomplex := by
      refine (?_ : _ ≅ ((𝟭 (Sheaf J AddCommGrpCat.{max u v})).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj I.cocomplex) ≪≫ ?_
      · exact ((NatIso.mapHomologicalComplex (sheafificationNatIso J AddCommGrpCat.{max u v})
          (ComplexShape.up ℕ)).app I.cocomplex).symm
      · exact (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℕ)).app I.cocomplex
    have e2 : (((presheafToSheaf J AddCommGrpCat.{max u v}).mapHomologicalComplex _).obj
          (sectionComplex G I)).homology n ≅ I.cocomplex.homology n :=
      (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).mapIso ecpx
    have ezero : IsZero (I.cocomplex.homology n) := by
      rw [← HomologicalComplex.exactAt_iff_isZero_homology]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact I.cocomplex_exactAt_succ m
    exact IsZero.of_iso ezero (e1 ≪≫ e2)
  -- The section `η` maps to `0` in the (zero) sheafification of `P`.
  have h0 : (toSheafify J P).app (op U) η = 0 := by
    have hzsh : IsZero (sheafify J P) :=
      Functor.map_isZero (sheafToPresheaf J AddCommGrpCat.{max u v}) hz
    have hzU : IsZero ((sheafify J P).obj (op U)) :=
      Functor.map_isZero ((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (op U)) hzsh
    have hsub : Subsingleton ((sheafify J P).obj (op U)) := by
      rw [AddCommGrpCat.isZero_iff_subsingleton] at hzU; exact hzU
    apply Subsingleton.elim
  -- Local injectivity of the unit `toSheafify` turns "dies in the sheafification"
  -- into "dies on a cover": the equalizer sieve of `η` and `0` is `J`-covering.
  have hli : Presheaf.IsLocallyInjective J (toSheafify J P) := inferInstance
  have hmem : Presheaf.equalizerSieve (F := P) (X := op U) η 0 ∈ J U := by
    apply hli.equalizerSieve_mem η 0
    simp [h0]
  refine ⟨⟨_, hmem⟩, fun g => ?_⟩
  have hg := g.hf
  simp only [Presheaf.equalizerSieve] at hg
  rw [hg, map_zero]

/-- **Analytic kernel, Ext-native form.** For `n > 0`,
every positive-degree `Ext` class `ξ : Ext (L U) G n` out of the local generator
`L U = freeYonedaSheaf U` is killed, over some covering `S` of `U`, by precomposition with
`L g.f` for each member `g : S.Arrow`. Equivalently: the presheaf `V ↦ Extⁿ(L V, G)`
(`= G.cohomologyPresheaf n`) is locally zero for `n > 0`.

The proof transports `ξ` through the bridge `Extⁿ(L U, G) ≃+ Hⁿ(I^•(U))` for a chosen
injective resolution `I` of `G`, applies the kernel lemma
`injectiveResolution_homology_presheaf_locally_zero` to get the cover, and pulls the
vanishing back via the naturality of the bridge and its injectivity. -/
theorem ext_generator_locally_zero (G : Sheaf J AddCommGrpCat)
    (n : ℕ) (hn : 0 < n) (U : C) (ξ : Abelian.Ext (freeYonedaSheaf (J := J) U) G n) :
    ∃ S : J.Cover U, ∀ g : S.Arrow,
      (Abelian.Ext.mk₀ ((presheafToSheaf J AddCommGrpCat).map
        (((Functor.whiskeringRight Cᵒᵖ (Type u) AddCommGrpCat).obj AddCommGrpCat.free).map
          (yoneda.map g.f)))).comp ξ (zero_add n) = 0 := by
  -- Choose an injective resolution of `G` (enough injectives on the small site).
  obtain ⟨I⟩ : Nonempty (InjectiveResolution G) := ⟨InjectiveResolution.of G⟩
  -- Transport `ξ` to `η` in the section-cohomology presheaf and apply the kernel lemma.
  obtain ⟨S, hS⟩ :=
    injectiveResolution_homology_presheaf_locally_zero G I n hn U
      (extEquivSectionHomology G I n U ξ)
  refine ⟨S, fun g => ?_⟩
  show extRestrict G n g.f ξ = 0
  -- The bridge at `g.Y` sends the goal class to the kernel value `0`; conclude by injectivity.
  refine (extEquivSectionHomology G I n g.Y).injective ?_
  simpa [extEquivSectionHomology_naturality G I n g.f ξ] using hS g

/-- **The cohomology presheaf is locally zero in positive degree.** For `n > 0`, every class
`ξ ∈ Hⁿ(U, G) = (G.cohomologyPresheaf n).obj (op U)` is killed by restriction along the members
of some covering of `U`. This is `ext_generator_locally_zero` read through the definitional
description of `G.cohomologyPresheaf n` as `V ↦ Extⁿ(L V, G)`. -/
theorem cohomologyPresheaf_locally_zero (G : Sheaf J AddCommGrpCat)
    (n : ℕ) (hn : 0 < n) (U : C) (ξ : (G.cohomologyPresheaf n).obj (op U)) :
    ∃ S : J.Cover U, ∀ g : S.Arrow,
      (G.cohomologyPresheaf n).map g.f.op ξ = 0 := by
  -- Mathlib defines
  --   `G.cohomologyPresheaf n = ((yoneda ⋙ free ⋙ presheafToSheaf).op ⋙ extFunctor n).flip`,
  -- so writing `L V = freeYonedaSheaf V = presheafToSheaf.obj (free.obj (yoneda.obj V))`,
  -- we have *definitionally*:
  --   `(G.cohomologyPresheaf n).obj (op U)   = Abelian.Ext (L U) G n`, and
  --   `(G.cohomologyPresheaf n).map g.f.op ξ = (Ext.mk₀ (L g.f)).comp ξ (zero_add n)`.
  -- Hence this goal is defeq to `ext_generator_locally_zero`, applied below.
  let ξ' : Abelian.Ext (freeYonedaSheaf (J := J) U) G n := ξ
  obtain ⟨S, hS⟩ := ext_generator_locally_zero G n hn U ξ'
  exact ⟨S, hS⟩

/-- **Stacks Project, Tag 01FW (Lemma 21.7.3).** Locality of cohomology.

Let `(C, O)` be a ringed site (with `O = R : Sheaf J RingCat`), let `F` be a sheaf
of `O`-modules, let `U` be an object of `C`, let `n > 0` and let
`ξ ∈ H^n(U, F)`. Then there exists a covering `{U_i -> U}` of `U` such that the
restriction `ξ|_{U_i}` vanishes in `H^n(U_i, F)` for every member `i` of the
covering. -/
@[stacks 01FW]
theorem locality_of_cohomology (R : Sheaf J RingCat) (F : SheafOfModules R)
    (n : ℕ) (hn : 0 < n) (U : C) (ξ : cohomology R F n U) :
    ∃ S : J.Cover U, ∀ g : S.Arrow,
      (restriction R F n g.f) ξ = 0 := by
  -- Unfold `restriction` to the cohomology-presheaf map (`restriction_apply`, `rfl`)
  -- and apply the generic locality lemma to the underlying abelian sheaf of `F`.
  obtain ⟨S, hS⟩ :=
    cohomologyPresheaf_locally_zero ((SheafOfModules.toSheaf R).obj F) n hn U ξ
  refine ⟨S, fun g => ?_⟩
  rw [restriction_apply]
  exact hS g

end Stacks.Cohomology.Locality
