module

public import StacksFrontier.AlgebraicGeometry.Spaces.ChartSectionsSchemeReading
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedZariskiPullbackSection

/-!
# The chart sections of the reading and pullback of sections

`AlgebraicGeometry.Space.chartSectionsReadingEquiv` identifies the sections of a module over an
étale chart with the global sections of its reading on the scheme of the chart.  This file proves
that the identification is compatible with pullback: along a chart diagram over `f : X ⟶ Y`, the
chart section of `f^*N` attached to a section of `N` is, read on the scheme of the chart of `X`,
the comparison of readings `AlgebraicGeometry.Space.schemeReadingPullbackIso` applied to the
pullback, along the morphism of chart schemes, of the reading of that section.

## Main results

* `AlgebraicGeometry.Space.chartReadingSection_comp`: the chart section of the reading along a
  composite point is the comparison of readings applied to the pulled-back chart section, for any
  represented points.
* `AlgebraicGeometry.Space.chartSectionsReadingEquiv_modulePullbackChartSection`: the same at a
  chart diagram, for `θ`.

## Implementation notes

The global sections of the reading `schemeReading N ψ` are the sections of `ψ^*N` over
`readingTopChart T`, but checking it unfolds the reading, and the sections of an inverse image are
those of a sealed sheafification. The identification is therefore made only through
`AlgebraicGeometry.Space.readingTopSectionsAddEquiv` and its characterisations, which are stated
for a variable module: `representedZariskiModulePullbackIso_hom_pullbackSection_readingTop` reads
the base change of the Zariski reading on a pulled-back global section through it on both sides,
and `schemeReadingModulePullbackIso_hom_chartReadingSection` does the same for the identification
of the reading of an inverse image. The comparison of iterated inverse images is evaluated on chart
sections once, for a variable chart diagram, by `pullbackComparison_inv_modulePullbackChartSection`.
Each equation is a single chain of instances of these lemmas: a rewrite re-checks the crossings of
the whole goal, and unifying a global section of a reading against a section over the top chart of
an inverse image, as inlining the first of these lemmas would, reaches the maximum recursion depth.

From `schemeReadingPullbackIso_hom_app_top` on, the declarations are elaborated with
`AlgebraicGeometry.Space.representedSmallEtaleEquivalence` locally irreducible, as in
`StacksFrontier.AlgebraicGeometry.Spaces.ChartSectionsSchemeReadingUnit`. The statements kept for
their consumers equate a global section of a reading with a section over the top chart of an
inverse image, and no characterisation lemma shortens the elaboration of a statement. Without the
attribute the unifier unfolds that equivalence, down to `CategoryTheory.Over.iteratedSliceEquiv`,
while it compares the top charts of the two spellings, and one such statement alone then costs about
an order of magnitude more heartbeats than with the attribute. None of these comparisons needs the
construction of the equivalence.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section ChartDiagramMoves

attribute [-instance] CategoryTheory.catToReflQuiver

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- A chart diagram restricted along a morphism of charts of the source. -/
def ChartDiagram.precompU (d : ChartDiagram B S hS X.obj Y.obj f.hom) {U' : SmallEtale B S hS X.obj}
    (i : U' ⟶ d.U) : ChartDiagram B S hS X.obj Y.obj f.hom where
  U := U'
  V := d.V
  g := (SmallEtale.toOver B S hS X.obj).map i ≫ d.g
  comm := by
    rw [CategoryTheory.Functor.map_comp, Category.assoc, ← d.comm, ← Category.assoc]
    exact congrArg (· ≫ f.hom) (CostructuredArrow.w i.hom).symm

/-- The chart section at a restricted chart diagram is the restriction of the chart section. -/
theorem modulePullbackChartSection_precompU (M : Modules.{u, u} B S hS Y.obj Y.property)
    (d : ChartDiagram B S hS X.obj Y.obj f.hom) {U' : SmallEtale B S hS X.obj} (i : U' ⟶ d.U)
    (s : M.val.obj (op d.V)) :
    modulePullbackChartSection B S hS f M (d.precompU f i) s =
      ((modulePullback B S hS f).obj M).val.map i.op (modulePullbackChartSection B S hS f M d s) :=
  (congrArg (modulePullbackChartSection B S hS f M (d.precompU f i))
      (chartReading_presheaf_map_id_apply M.val _ s).symm).trans
    (modulePullbackChartSection_naturality B S hS f M d (d.precompU f i) i (𝟙 _)
      ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) ((SmallEtale.toOver B S hS Y.obj).map_id _).symm)) s)

/-- Chart sections at chart diagrams with equal vertical morphisms agree. -/
theorem modulePullbackChartSection_mk_congr_vertical (M : Modules.{u, u} B S hS Y.obj Y.property)
    {U : SmallEtale B S hS X.obj} {V : SmallEtale B S hS Y.obj}
    {g₁ g₂ : (SmallEtale.toOver B S hS X.obj).obj U ⟶ (SmallEtale.toOver B S hS Y.obj).obj V}
    (h₁ : U.obj.hom ≫ f.hom = yoneda.map g₁ ≫ V.obj.hom)
    (h₂ : U.obj.hom ≫ f.hom = yoneda.map g₂ ≫ V.obj.hom) (e : g₁ = g₂) (s : M.val.obj (op V)) :
    modulePullbackChartSection B S hS f M ⟨U, V, g₁, h₁⟩ s =
      modulePullbackChartSection B S hS f M ⟨U, V, g₂, h₂⟩ s := by
  subst e
  rfl

variable {Z : AlgebraicSpaces B S hS} (g : Y ⟶ Z)

/-- **The comparison of iterated inverse images carries a chart section of a chart section to
the chart section of the composite.** -/
theorem modulePullbackCompIso_hom_modulePullbackChartSection
    {U : SmallEtale B S hS X.obj} {V : SmallEtale B S hS Y.obj} {W : SmallEtale B S hS Z.obj}
    (a : (SmallEtale.toOver B S hS X.obj).obj U ⟶ (SmallEtale.toOver B S hS Y.obj).obj V)
    (b : (SmallEtale.toOver B S hS Y.obj).obj V ⟶ (SmallEtale.toOver B S hS Z.obj).obj W)
    (ha : U.obj.hom ≫ f.hom = yoneda.map a ≫ V.obj.hom)
    (hb : V.obj.hom ≫ g.hom = yoneda.map b ≫ W.obj.hom)
    (M : Modules.{u, u} B S hS Z.obj Z.property) (s : M.val.obj (op W)) :
    ((modulePullbackCompIso B S hS f g).hom.app M).val.app (op U)
        (modulePullbackChartSection B S hS f ((modulePullback B S hS g).obj M) ⟨U, V, a, ha⟩
          (modulePullbackChartSection B S hS g M ⟨V, W, b, hb⟩ s)) =
      modulePullbackChartSection B S hS (f ≫ g) M (ChartDiagram.comp B S hS f g a b ha hb) s := by
  refine Eq.trans ?_ ((modulePullbackCompIso_hom_val_app_modulePullbackUnitSection B S hS f g a b
    ha hb M s).trans (modulePullbackUnitSection_eq_modulePullbackChartSection B S hS (f ≫ g) M
      (ChartDiagram.comp B S hS f g a b ha hb) s))
  refine congrArg (fun z => ((modulePullbackCompIso B S hS f g).hom.app M).val.app (op U) z) ?_
  exact (congrArg (modulePullbackChartSection B S hS f ((modulePullback B S hS g).obj M)
      ⟨U, V, a, ha⟩) (modulePullbackUnitSection_eq_modulePullbackChartSection B S hS g M
        ⟨V, W, b, hb⟩ s).symm).trans
    (modulePullbackUnitSection_eq_modulePullbackChartSection B S hS f
      ((modulePullback B S hS g).obj M) ⟨U, V, a, ha⟩ _).symm

/-- **The comparison of the inverse image along a composite with the iterated inverse image, on
a chart section of a chart section**: `modulePullbackCompIso_hom_modulePullbackChartSection` read
through `AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison_rfl`, for a chart
diagram `d` over `f` and a chart diagram over `g` out of the target chart of `d`. -/
theorem pullbackComparison_inv_modulePullbackChartSection (M : Modules.{u, u} B S hS Z.obj
    Z.property)
    (d : ChartDiagram B S hS X.obj Y.obj f.hom) {W : SmallEtale B S hS Z.obj}
    (b : (SmallEtale.toOver B S hS Y.obj).obj d.V ⟶ (SmallEtale.toOver B S hS Z.obj).obj W)
    (hb : d.V.obj.hom ≫ g.hom = yoneda.map b ≫ W.obj.hom) (s : M.val.obj (op W)) :
    (QuasiCoherentDescent.pullbackComparison B S hS f g (f ≫ g) rfl M).inv.val.app (op d.U)
        (modulePullbackChartSection B S hS f ((modulePullback B S hS g).obj M) d
          (modulePullbackChartSection B S hS g M ⟨d.V, W, b, hb⟩ s)) =
      modulePullbackChartSection B S hS (f ≫ g) M (ChartDiagram.comp B S hS f g d.g b d.comm hb)
        s :=
  (congrArg (fun e : (modulePullback B S hS (f ≫ g)).obj M ≅
        (modulePullback B S hS f).obj ((modulePullback B S hS g).obj M) =>
      e.inv.val.app (op d.U)
        (modulePullbackChartSection B S hS f ((modulePullback B S hS g).obj M) d
          (modulePullbackChartSection B S hS g M ⟨d.V, W, b, hb⟩ s)))
    (QuasiCoherentDescent.pullbackComparison_rfl f g M)).trans
    (modulePullbackCompIso_hom_modulePullbackChartSection f g d.g b d.comm hb M s)

end ChartDiagramMoves

section Pullback

attribute [-instance] CategoryTheory.catToReflQuiver

variable {Y : AlgebraicSpaces B S hS}

/-- The vertical morphism of the restricted base-changed diagram, followed by the top chart of `T`,
is the top chart of `T'` followed by `g`. -/
theorem representedTopBaseChangeChartHom_comp_eq {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
    (K : topRepChart T' ⟶ (smallBaseChange B S hS (representedSpaceMap B S hS g)
      (relativelyRepresentable_yoneda_map B S hS g)).obj (topRepChart T)) :
    (SmallEtale.toOver B S hS (yoneda.obj T')).map K ≫
        (relativelyRepresentable_yoneda_map B S hS g).snd (topRepChart T).obj.hom ≫
          readingTopChartMap T =
      readingTopChartMap T' ≫ g := by
  apply yoneda.map_injective
  have h1 := (relativelyRepresentable_yoneda_map B S hS g).w (topRepChart T).obj.hom
  have h2 := CostructuredArrow.w K.hom
  refine (yoneda.map_comp _ _).trans ?_
  refine (congrArg (yoneda.map ((SmallEtale.toOver B S hS (yoneda.obj T')).map K) ≫ ·)
    ((yoneda.map_comp _ _).trans (congrArg (_ ≫ ·) (yoneda.map_preimage _)))).trans ?_
  refine (congrArg (yoneda.map ((SmallEtale.toOver B S hS (yoneda.obj T')).map K) ≫ ·)
    h1.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ yoneda.map g) h2).trans ?_
  exact (congrArg (· ≫ yoneda.map g) (yoneda.map_preimage _).symm).trans (yoneda.map_comp _ _).symm

/-! ### Global sections of the readings

The declarations below compare global sections of readings with sections over the top charts of
inverse images. They are elaborated with `AlgebraicGeometry.Space.representedSmallEtaleEquivalence`
locally irreducible; the implementation notes of this file say why. -/

attribute [local irreducible] AlgebraicGeometry.Space.representedSmallEtaleEquivalence

/-- The comparison of readings, on global sections: the comparison
`r^*(F|_{T_Zar}) ≅ (φ^*F)|_{T'_Zar}`, followed by the comparison of Stacks 03LU read on the small
Zariski site. -/
theorem schemeReadingPullbackIso_hom_app_top (N : Modules.{u, u} B S hS Y.obj Y.property)
    (hN : N.IsQuasicoherentOnSite) {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
    (ψ : representedAlgebraicSpace B S hS T ⟶ Y)
    (z : Γ((Scheme.Modules.pullback
      (_root_.AlgebraicGeometry.SmallEtale.schemeHom (associatedBigEtaleSite B) g.left)).obj
        (schemeReading N ψ), ⊤)) :
    (schemeReadingPullbackIso N hN g (ψ := ψ) rfl).hom.app ⊤ z =
      ((SmallEtale.restrictModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj T') T'.left.property).map
        ((representedSmallEtaleModuleEquivalence B S hS T').inverse.map
          (QuasiCoherentDescent.pullbackComparison B S hS (representedSpaceMap B S hS g) ψ
            (representedSpaceMap B S hS g ≫ ψ) rfl N).inv)).app ⊤
        ((representedZariskiModulePullbackIso B S hS g (relativelyRepresentable_yoneda_map B S hS g)
          ((modulePullback B S hS ψ).obj N)
          (isQuasicoherentOnSite_modulePullback_schemeReading N hN ψ)).hom.app ⊤ z) :=
  (congrArg (fun e => e.hom.app ⊤ z) (schemeReadingPullbackIso_eq N hN g (ψ := ψ)
    (ψ' := representedSpaceMap B S hS g ≫ ψ) rfl)).trans
    (scheme_modules_iso_trans_hom_app _ _ ⊤ z)

/-- **The comparison `r^*(P|_{T_Zar}) ≅ (φ^*P)|_{T'_Zar}` on the pullback of the global section
attached to a section over `readingTopChart T`** is the global section attached to the chart
section of `φ^*P` at the base-changed chart, restricted to the top chart of `T'`.  This is
`representedZariskiModulePullbackIso_hom_pullbackSection_eq_restrict` with both sides read through
`AlgebraicGeometry.Space.readingTopSectionsAddEquiv`. -/
theorem representedZariskiModulePullbackIso_hom_pullbackSection_readingTop
    {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
    (P : SheafOfModules.{u} (representedStructureRingSheaf B S hS T))
    (hP : P.IsQuasicoherentOnSite) (s : P.val.obj (op (readingTopChart T))) :
    (representedZariskiModulePullbackIso B S hS g (relativelyRepresentable_yoneda_map B S hS g) P
        hP).hom.app ⊤
      (pullbackSectionHom
        (_root_.AlgebraicGeometry.SmallEtale.schemeHom (associatedBigEtaleSite B) g.left)
        (representedZariskiModule B S hS T P) ⊤ ⊤ le_top (readingTopSectionsAddEquiv T P s)) =
      readingTopSectionsAddEquiv T' ((modulePullback B S hS (representedSpaceMap B S hS g)).obj P)
        (modulePullbackChartSection B S hS (representedSpaceMap B S hS g) P
          ((chartDiagramOfSmallBaseChange (representedSpaceMap B S hS g)
            (relativelyRepresentable_yoneda_map B S hS g) (topRepChart T)).precompU
            (representedSpaceMap B S hS g)
            (representedTopBaseChangeChartHom g (relativelyRepresentable_yoneda_map B S hS g)))
          s) :=
  (representedZariskiModulePullbackIso_hom_pullbackSection_eq_restrict g
      (relativelyRepresentable_yoneda_map B S hS g) P hP s).trans
    (modulePullbackChartSection_precompU (representedSpaceMap B S hS g) P
      (chartDiagramOfSmallBaseChange (representedSpaceMap B S hS g)
        (relativelyRepresentable_yoneda_map B S hS g) (topRepChart T))
      (representedTopBaseChangeChartHom g (relativelyRepresentable_yoneda_map B S hS g)) s).symm

/-- **The chart section of the reading along a composite point is the comparison of readings
applied to the pulled-back chart section.** -/
theorem chartReadingSection_comp (N : Modules.{u, u} B S hS Y.obj Y.property)
    (hN : N.IsQuasicoherentOnSite) (V : SmallEtale B S hS Y.obj) {T' T : BigFppfOver B S hS}
    (g : T' ⟶ T) (v : T ⟶ (SmallEtale.toOver B S hS Y.obj).obj V)
    {ψ : representedAlgebraicSpace B S hS T ⟶ Y} (hψ : ψ.hom = yoneda.map v ≫ V.obj.hom)
    {ψ' : representedAlgebraicSpace B S hS T' ⟶ Y} (w : representedSpaceMap B S hS g ≫ ψ = ψ')
    (hψ' : ψ'.hom = yoneda.map (g ≫ v) ≫ V.obj.hom) (x : N.val.obj (op V)) :
    chartReadingSection N V (g ≫ v) hψ' x =
      (schemeReadingPullbackIso N hN g w).hom.app ⊤
        (pullbackSectionHom
          (_root_.AlgebraicGeometry.SmallEtale.schemeHom (associatedBigEtaleSite B) g.left)
          (schemeReading N ψ) ⊤ ⊤ le_top (chartReadingSection N V v hψ x)) := by
  subst w
  refine (chartReadingSection_eq N V (g ≫ v) hψ' x).trans ?_
  refine Eq.trans ?_ (schemeReadingPullbackIso_hom_app_top N hN g ψ _).symm
  refine Eq.trans ?_ (congrArg (fun z => ((SmallEtale.restrictModule
        (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T') T'.left.property).map
        ((representedSmallEtaleModuleEquivalence B S hS T').inverse.map
          (QuasiCoherentDescent.pullbackComparison B S hS (representedSpaceMap B S hS g) ψ
            (representedSpaceMap B S hS g ≫ ψ) rfl N).inv)).app ⊤ z)
      (representedZariskiModulePullbackIso_hom_pullbackSection_readingTop g
        ((modulePullback B S hS ψ).obj N)
        (isQuasicoherentOnSite_modulePullback_schemeReading N hN ψ)
        (modulePullbackChartSection B S hS ψ N (readingChartDiagram V v hψ) x))).symm
  refine Eq.trans ?_ (readingTopSectionsAddEquiv_naturality T' _ _)
  refine congrArg (readingTopSectionsAddEquiv T' _) ?_
  refine Eq.trans ?_ (pullbackComparison_inv_modulePullbackChartSection
    (representedSpaceMap B S hS g) ψ N
    ((chartDiagramOfSmallBaseChange (representedSpaceMap B S hS g)
      (relativelyRepresentable_yoneda_map B S hS g) (topRepChart T)).precompU
      (representedSpaceMap B S hS g)
      (representedTopBaseChangeChartHom g (relativelyRepresentable_yoneda_map B S hS g)))
    (readingTopChartMap T ≫ v) (readingChartDiagram_comm V v hψ) x).symm
  exact modulePullbackChartSection_mk_congr_vertical (representedSpaceMap B S hS g ≫ ψ) N _ _
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ v) (representedTopBaseChangeChartHom_comp_eq g
        (representedTopBaseChangeChartHom g
          (relativelyRepresentable_yoneda_map B S hS g))).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
          (Category.assoc _ _ _).symm)))) x

/-- The identification of the reading of an inverse image with the reading along the composite,
on global sections. -/
theorem schemeReadingModulePullbackIso_hom_app_top {X : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (N : Modules.{u, u} B S hS Y.obj Y.property) {T : BigFppfOver B S hS}
    (ψ : representedAlgebraicSpace B S hS T ⟶ X)
    (z : Γ(schemeReading ((modulePullback B S hS f).obj N) ψ, ⊤)) :
    (schemeReadingModulePullbackIso f N ψ).hom.app ⊤ z =
      (QuasiCoherentDescent.pullbackComparison B S hS ψ f (ψ ≫ f) rfl N).inv.val.app
        (op (readingTopChart T)) z :=
  (readingTopSectionsAddEquiv_naturality T
    (QuasiCoherentDescent.pullbackComparison B S hS ψ f (ψ ≫ f) rfl N).inv z).symm

/-- The comparison of iterated inverse images on the chart section of the reading. -/
theorem pullbackComparison_inv_chartReadingSection {X : AlgebraicSpaces B S hS}
    (f : X ⟶
        Y) (N : Modules.{u, u} B S hS Y.obj Y.property) (d : ChartDiagram B S hS X.obj Y.obj f.hom)
    {T : BigFppfOver B S hS} (v : T ⟶ (SmallEtale.toOver B S hS X.obj).obj d.U)
    {ψ : representedAlgebraicSpace B S hS T ⟶ X} (hψ : ψ.hom = yoneda.map v ≫ d.U.obj.hom)
    (x : N.val.obj (op d.V)) :
    (QuasiCoherentDescent.pullbackComparison B S hS ψ f (ψ ≫ f) rfl N).inv.val.app
        (op (readingTopChart T))
        (chartReadingSection ((modulePullback B S hS f).obj N) d.U v hψ
          (modulePullbackChartSection B S hS f N d x)) =
      modulePullbackChartSection B S hS (ψ ≫ f) N
        (ChartDiagram.comp B S hS ψ f (readingTopChartMap T ≫ v) d.g
          (readingChartDiagram_comm d.U v hψ) d.comm) x :=
  pullbackComparison_inv_modulePullbackChartSection ψ f N (readingChartDiagram d.U v hψ) d.g
    d.comm x

/-- The identification of the reading of an inverse image with the reading along the composite,
on the chart section of the reading of a chart section: the global section attached to the chart
section of the composite diagram. -/
theorem schemeReadingModulePullbackIso_hom_chartReadingSection {X : AlgebraicSpaces B S hS}
    (f : X ⟶
        Y) (N : Modules.{u, u} B S hS Y.obj Y.property) (d : ChartDiagram B S hS X.obj Y.obj f.hom)
    {T : BigFppfOver B S hS} (v : T ⟶ (SmallEtale.toOver B S hS X.obj).obj d.U)
    {ψ : representedAlgebraicSpace B S hS T ⟶ X} (hψ : ψ.hom = yoneda.map v ≫ d.U.obj.hom)
    (x : N.val.obj (op d.V)) :
    (schemeReadingModulePullbackIso f N ψ).hom.app ⊤
        (chartReadingSection ((modulePullback B S hS f).obj N) d.U v hψ
          (modulePullbackChartSection B S hS f N d x)) =
      readingTopSectionsAddEquiv T ((modulePullback B S hS (ψ ≫ f)).obj N)
        (modulePullbackChartSection B S hS (ψ ≫ f) N
          (ChartDiagram.comp B S hS ψ f (readingTopChartMap T ≫ v) d.g
            (readingChartDiagram_comm d.U v hψ) d.comm) x) :=
  (readingTopSectionsAddEquiv_naturality T _ _).symm.trans
    (congrArg (readingTopSectionsAddEquiv T ((modulePullback B S hS (ψ ≫ f)).obj N))
      (pullbackComparison_inv_modulePullbackChartSection ψ f N (readingChartDiagram d.U v hψ) d.g
        d.comm x))

/-- θ on a chart section of an inverse image, read along the composite. -/
theorem schemeReadingModulePullbackIso_hom_chartSectionsReadingEquiv {X : AlgebraicSpaces B S hS}
    (f : X ⟶
        Y) (N : Modules.{u, u} B S hS Y.obj Y.property) (d : ChartDiagram B S hS X.obj Y.obj f.hom)
    (x : N.val.obj (op d.V)) :
    (schemeReadingModulePullbackIso f N (chartToSpace B S hS X d.U)).hom.app ⊤
        (chartSectionsReadingEquiv ((modulePullback B S hS f).obj N) d.U
          (modulePullbackChartSection B S hS f N d x)) =
      modulePullbackChartSection B S hS (chartToSpace B S hS X d.U ≫ f) N
        (ChartDiagram.comp B S hS (chartToSpace B S hS X d.U) f
          (readingTopChartMap (chartFppfObject B S hS X d.U) ≫ 𝟙 _) d.g
          (readingChartDiagram_comm d.U (𝟙 _) (chartToSpace_hom_eq d.U)) d.comm) x :=
  (congrArg (fun z => (schemeReadingModulePullbackIso f N (chartToSpace B S hS X d.U)).hom.app ⊤ z)
      (chartSectionsReadingEquiv_apply ((modulePullback B S hS f).obj N) d.U
        (modulePullbackChartSection B S hS f N d x))).trans <|
    (schemeReadingModulePullbackIso_hom_chartReadingSection f N d (𝟙 _)
      (chartToSpace_hom_eq d.U) x).trans
    (readingTopSectionsAddEquiv_apply _ _ _)

/-- **θ carries the chart section of an inverse image to the comparison of readings applied to the
pulled-back θ.**  For a chart diagram `d` over `f : X ⟶ Y`, with `g = d.g`, the section of
`f^*N` over `d.U` attached to `x ∈ N(d.V)`, read on the scheme of `d.U`, is the comparison
`g^* N_{d.V} ≅ N_{d.U}` of readings applied to the pullback along `g` of the reading of `x`, read
back through the identification of the reading of `f^*N` with the reading of `N` along the
composite. -/
theorem chartSectionsReadingEquiv_modulePullbackChartSection {X : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (N : Modules.{u, u} B S hS Y.obj Y.property) (hN : N.IsQuasicoherentOnSite)
    (d : ChartDiagram B S hS X.obj Y.obj f.hom)
    (w : representedSpaceMap B S hS d.g ≫ chartToSpace B S hS Y d.V =
      chartToSpace B S hS X d.U ≫ f)
    (x : N.val.obj (op d.V)) :
    chartSectionsReadingEquiv ((modulePullback B S hS f).obj N) d.U
        (modulePullbackChartSection B S hS f N d x) =
      (schemeReadingModulePullbackIso f N (chartToSpace B S hS X d.U)).inv.app ⊤
        ((schemeReadingPullbackIso N hN d.g w).hom.app ⊤
          (pullbackSectionHom
            (_root_.AlgebraicGeometry.SmallEtale.schemeHom (associatedBigEtaleSite B) d.g.left)
            (schemeReading N (chartToSpace B S hS Y d.V)) ⊤ ⊤ le_top
            (chartSectionsReadingEquiv N d.V x))) := by
  have hψ' : (chartToSpace B S hS X d.U ≫ f).hom = yoneda.map (d.g ≫ 𝟙 _) ≫ d.V.obj.hom := by
    rw [Category.comp_id]
    exact d.comm
  refine (scheme_modules_iso_inv_hom_app
    (schemeReadingModulePullbackIso f N (chartToSpace B S hS X d.U)) ⊤ _).symm.trans ?_
  refine congrArg (fun z => (schemeReadingModulePullbackIso f N
    (chartToSpace B S hS X d.U)).inv.app ⊤ z) ?_
  refine (congrArg (fun z => (schemeReadingModulePullbackIso f N
      (chartToSpace B S hS X d.U)).hom.app ⊤ z)
    (chartSectionsReadingEquiv_apply ((modulePullback B S hS f).obj N) d.U
      (modulePullbackChartSection B S hS f N d x))).trans ?_
  refine (schemeReadingModulePullbackIso_hom_chartReadingSection f N d (𝟙 _)
    (chartToSpace_hom_eq d.U) x).trans ?_
  refine Eq.trans ?_ ((chartReadingSection_comp N hN d.V d.g (𝟙 _) (chartToSpace_hom_eq d.V) w hψ'
    x).trans (congrArg (fun z => (schemeReadingPullbackIso N hN d.g w).hom.app ⊤
      (pullbackSectionHom
        (_root_.AlgebraicGeometry.SmallEtale.schemeHom (associatedBigEtaleSite B) d.g.left)
        (schemeReading N (chartToSpace B S hS Y d.V)) ⊤ ⊤ le_top z))
      (chartSectionsReadingEquiv_apply N d.V x).symm))
  refine Eq.trans ?_ (chartReadingSection_eq N d.V (d.g ≫ 𝟙 _) hψ' x).symm
  exact congrArg (readingTopSectionsAddEquiv _ _)
    (modulePullbackChartSection_mk_congr_vertical (chartToSpace B S hS X d.U ≫ f) N _ _
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.id_comp _).trans (Category.comp_id _).symm))) x)

end Pullback

end AlgebraicGeometry.Space

end
