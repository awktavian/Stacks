module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CohomologyPresheafLocallyZeroPrecomposition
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

set_option maxHeartbeats 1600000 in
-- this proof's elaboration needs more than the default heartbeat budget
/-- **Factor C + B (glue).** The last two factors of `factorBCD` (the
`homComplexSingleIsoCoyoneda` factor C and the `mapExtendHomologyIso` factor B) intertwine
`homologyMap (homComplexPrecomp g)` with `homComplexMap g`. Factor C is definitional (by
construction of `homComplexPrecomp` as the transport of `coyonedaPrecompZ`) plus `homologyMap`
functoriality; factor B is the naturality of `mapExtendHomologyIso` in the additive-functor
variable along `preadditiveCoyoneda.map (op (L g))`. -/
theorem factorCB_homComplexMap (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) {Y U : C} (g : Y ⟶ U)
    (x : ((HomologicalComplex.homologyFunctor (AddCommGrpCat.{u}) (ComplexShape.up ℤ) (n : ℤ)).obj
        (((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
          (freeYonedaSheaf (J := J) U)).HomComplex I.cochainComplex))) :
    ((((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) (n:ℤ)).mapIso
        (homComplexSingleIsoCoyoneda (freeYonedaSheaf (J := J) Y)
          I.cochainComplex)).addCommGroupIsoToAddEquiv).trans
      (mapExtendHomologyIso (preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) Y)))
        I.cocomplex n).addCommGroupIsoToAddEquiv)
        (HomologicalComplex.homologyMap (homComplexPrecomp G I g) (↑n) x)
      = homComplexMap G I n g
          (((((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) (n:ℤ)).mapIso
            (homComplexSingleIsoCoyoneda (freeYonedaSheaf (J := J) U)
              I.cochainComplex)).addCommGroupIsoToAddEquiv).trans
          (mapExtendHomologyIso (preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) U)))
            I.cocomplex n).addCommGroupIsoToAddEquiv) x) := by
  have hmor :
      HomologicalComplex.homologyMap (homComplexPrecomp G I g) (↑n) ≫
          ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) (n:ℤ)).mapIso
            (homComplexSingleIsoCoyoneda (freeYonedaSheaf (J := J) Y) I.cochainComplex)).hom ≫
          (mapExtendHomologyIso (preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) Y)))
            I.cocomplex n).hom
        = ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) (n:ℤ)).mapIso
            (homComplexSingleIsoCoyoneda (freeYonedaSheaf (J := J) U) I.cochainComplex)).hom ≫
          (mapExtendHomologyIso (preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) U)))
            I.cocomplex n).hom ≫
          homComplexMap G I n g := by
    -- Factor C: definitional + homologyMap functoriality + inv_hom_id cancellation.
    have hC :
        HomologicalComplex.homologyMap (homComplexPrecomp G I g) (↑n) ≫
          ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) (n:ℤ)).mapIso
              (homComplexSingleIsoCoyoneda (freeYonedaSheaf (J := J) Y) I.cochainComplex)).hom
          = ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) (n:ℤ)).mapIso
              (homComplexSingleIsoCoyoneda (freeYonedaSheaf (J := J) U) I.cochainComplex)).hom ≫
            HomologicalComplex.homologyMap (coyonedaPrecompZ G I g) (↑n) := by
      rw [homComplexPrecomp, Functor.mapIso_hom, Functor.mapIso_hom,
        HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyFunctor_map,
        HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
        Category.assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp,
        Iso.inv_hom_id, HomologicalComplex.homologyMap_id, Category.comp_id]
    -- Factor B: naturality of mapExtendHomologyIso in the additive-functor variable.
    have hB :
        HomologicalComplex.homologyMap (coyonedaPrecompZ G I g) (↑n) ≫
            (mapExtendHomologyIso (preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) Y)))
              I.cocomplex n).hom
          = (mapExtendHomologyIso (preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) U)))
              I.cocomplex n).hom ≫
            homComplexMap G I n g := by
      have hnat := mapExtendIso_naturality
        (preadditiveCoyoneda.map (Quiver.Hom.op (freeYonedaMap (J := J) g))) I.cocomplex
      rw [coyonedaPrecompZ, mapExtendHomologyIso, mapExtendHomologyIso, Iso.trans_hom,
        Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom,
        HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyFunctor_map,
        ← Category.assoc, ← HomologicalComplex.homologyMap_comp]
      rw [show (NatTrans.mapHomologicalComplex
            (preadditiveCoyoneda.map (Quiver.Hom.op (freeYonedaMap (J := J) g)))
            (ComplexShape.up ℤ)).app I.cochainComplex ≫
              (mapExtendIso (preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) Y)))
                I.cocomplex).hom
          = (mapExtendIso (preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) U)))
                I.cocomplex).hom ≫
              HomologicalComplex.extendMap
                ((NatTrans.mapHomologicalComplex
                  (preadditiveCoyoneda.map (Quiver.Hom.op (freeYonedaMap (J := J) g)))
                  (ComplexShape.up ℕ)).app I.cocomplex) ComplexShape.embeddingUpNat
          from hnat,
        HomologicalComplex.homologyMap_comp, Category.assoc,
        HomologicalComplex.extendHomologyIso_hom_naturality, ← Category.assoc]
      rfl
    rw [Functor.mapIso_hom, Functor.mapIso_hom] at hC ⊢
    rw [← Category.assoc, hC, Category.assoc, hB]
  exact ConcreteCategory.congr_hom hmor x

set_option maxHeartbeats 1000000 in
-- this proof's elaboration needs more than the default heartbeat budget
/-- **Factors B+C+D together.** The composite comparison `factorBCD` intertwines the
cohomology-class precomposition `clPrecomp g` with the Hom-complex-homology map
`homComplexMap g`: chain factor D (`factorD_clPrecomp`) with factors C and B
(`factorCB_homComplexMap`). -/
theorem factorBCD_clPrecomp (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) {Y U : C} (g : Y ⟶ U)
    (cls : CochainComplex.HomComplex.CohomologyClass
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
          (freeYonedaSheaf (J := J) U)) I.cochainComplex (↑n)) :
    factorBCD G I n Y (clPrecomp G I n g cls)
      = homComplexMap G I n g (factorBCD G I n U cls) := by
  -- factorBCD V = D_V.trans (C_V.trans B_V) where D_V = homologyAddEquiv.symm.
  -- Chain factor D (factorD_clPrecomp) then factors C+B (factorCB_homComplexMap).
  rw [factorBCD, factorBCD, AddEquiv.trans_apply, AddEquiv.trans_apply,
    factorD_clPrecomp G I n g cls]
  exact factorCB_homComplexMap G I n g _

/-- **Factor-A naturality.** Mathlib's `extAddEquivCohomologyClass`
intertwines the `Ext`-precomposition `extRestrict` with the cohomology-class map `cohClassMap`.
Assembled, non-circularly, from `extAddEquivCohomologyClass_naturality_A` (pure
`SmallShiftedHom`) and `factorBCD_clPrecomp` (the `factorBCD`-factor naturalities):
`cohClassMap g (eq ξ) = (factorBCD Y).symm (homComplexMap g (factorBCD U (eq ξ)))
  = (factorBCD Y).symm (factorBCD Y (clPrecomp g (eq ξ))) = clPrecomp g (eq ξ)
  = eq (extRestrict g ξ)`. -/
theorem extAddEquivCohomologyClass_naturality (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) {Y U : C} (g : Y ⟶ U)
    (ξ : Abelian.Ext (freeYonedaSheaf (J := J) U) G n) :
    I.extAddEquivCohomologyClass (extRestrict G n g ξ)
      = cohClassMap G I n g (I.extAddEquivCohomologyClass ξ) := by
  rw [extAddEquivCohomologyClass_naturality_A, cohClassMap, ← factorBCD_clPrecomp,
    AddEquiv.symm_apply_apply]

/-- `(∗)`: the Ext-resolution comparison `extEquivHomComplexHomology` intertwines the
Ext-precomposition `extRestrict` with the Hom-complex-homology map `homComplexMap`. -/
theorem extEquivHomComplexHomology_naturality (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) {Y U : C} (g : Y ⟶ U)
    (ξ : Abelian.Ext (freeYonedaSheaf (J := J) U) G n) :
    extEquivHomComplexHomology G I n Y (extRestrict G n g ξ)
      = homComplexMap G I n g (extEquivHomComplexHomology G I n U ξ) := by
  rw [extEquivHomComplexHomology_eq_factorBCD, extEquivHomComplexHomology_eq_factorBCD,
    AddEquiv.trans_apply, AddEquiv.trans_apply,
    extAddEquivCohomologyClass_naturality G I n g ξ, factorBCD_naturality]

/-- **Sub-lemma (∗∗) — naturality of `ShortComplex.mapHomologyIso` in the *functor* variable.**
For the section complex `sectionComplex G I` and `g : Y ⟶ U`, the comparison iso
`ShortComplex.mapHomologyIso ((sectionComplex G I).sc n)
((evaluation Cᵒᵖ AddCommGrpCat).obj (op V))`
(homology commutes with evaluation at `op V`) is natural as the evaluation point varies along `g`:
the homology-of-(whiskered evaluation-restriction map) intertwines with the presheaf restriction
`((sectionComplex G I).homology n).map g.op`. Mathlib packages `mapHomologyIso_hom_naturality`
only in the short-complex variable; this is the functor-variable companion, obtained by unfolding
`ShortComplex.mapHomologyIso` through the naturality `ShortComplex.homologyMap_mapNatTrans` of
the evaluation natural transformation `ev.map g.op`. -/
theorem mapHomologyIso_evaluation_naturality
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (G : Sheaf J AddCommGrpCat.{max u v})
    (I : InjectiveResolution G) (n : ℕ) {Y U : C} (g : Y ⟶ U) :
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).map
          ((NatTrans.mapHomologicalComplex
            (Functor.whiskerLeft (sheafToPresheaf J AddCommGrpCat.{max u v})
              ((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).map g.op)) (ComplexShape.up ℕ)).app
                I.cocomplex) ≫
        (ShortComplex.mapHomologyIso ((sectionComplex G I).sc n)
          ((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (op Y))).hom
      = (ShortComplex.mapHomologyIso ((sectionComplex G I).sc n)
          ((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (op U))).hom ≫
        ((sectionComplex G I).homology n).map g.op := by
  set S := (sectionComplex G I).sc n with hS
  set α := (evaluation Cᵒᵖ AddCommGrpCat.{max u v}).map g.op with hα
  have key := ShortComplex.homologyMap_mapNatTrans S α
  rw [HomologicalComplex.homologyFunctor_map,
    show HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
          (Functor.whiskerLeft (sheafToPresheaf J AddCommGrpCat.{max u v}) α)
            (ComplexShape.up ℕ)).app
            I.cocomplex) n
      = ShortComplex.homologyMap (S.mapNatTrans α) from rfl, key,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end Stacks.Cohomology.Locality
