module

public import StacksFrontier.AlgebraicGeometry.RelativeProjQuadrupleTilde.ChartData
public import
  StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.RelativeProjModuleSheafDegreeZeroMap
public import StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.BaseSectionDictionary

/-!
# The charts of a relative projective spectrum lie over the base, on sections

For an affine open `W` of the base and a section `c` of `𝒜_d` over `W`, `d ≥ 1`, the chart over
`W` followed by the structure morphism acts on a function `r` on `W` as the degree-zero fraction
`r / 1` over `D₊(c)`. Consequently a morphism `h` into the relative projective spectrum lying over
`f` and factoring as `g ≫ chart W` satisfies the base identity of a chart datum.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.RelativeProj.Situation.QuadrupleChart Stacks.RelativeProj.Situation

universe u


namespace Stacks.AlgebraicGeometry.RelativeProjQuadrupleTilde

variable {s : Stacks.RelativeProj.Situation.{u}} (W : s.base.affineOpens) {d : ℕ}
  (c : s.sectionPieces W.val d)

/-- The chart over `W` followed by the structure morphism maps all of `Proj` into `W`. -/
theorem le_preimage_chart_toBase :
    (⊤ : (AlgebraicGeometry.Proj (s.sectionRingGrading W.val)).Opens) ≤
      (relativeProjChart s W ≫ relativeProjToBase s) ⁻¹ᵁ W.val := by
  intro x _
  have hw := (relativeProjChart_isPullback s W).w
  change (relativeProjChart s W ≫ relativeProjToBase s).base x ∈ W.val
  rw [hw]
  exact ((projInclusionToOpen s W.val W.property).base x).property

private alias appLE_congr_of_eq := Stacks.RelativeProj.Situation.appLE_eq_of_eq

/-- **The chart over `W` followed by the structure morphism, on sections over `D₊(c)`.** -/
theorem chart_toBase_appLE_hom (hd : 0 < d)
    (e : Proj.basicOpen (s.sectionRingGrading W.val) (cHom W.val c) ≤
      (relativeProjChart s W ≫ relativeProjToBase s) ⁻¹ᵁ W.val) :
    (relativeProjChart s W ≫ relativeProjToBase s).appLE W.val _ e =
      sectionRingZeroMap s W.val ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (s.sectionRingGrading W.val)
          (Submonoid.powers (cHom W.val c))) ≫ Proj.awayToSection _ _ := by
  rw [appLE_congr_of_eq (relativeProjChart_comp_relativeProjToBase s W)]
  have e1 : (⊤ : (Spec Γ(s.base, W.val)).Opens) ≤ W.property.fromSpec ⁻¹ᵁ W.val :=
    W.property.fromSpec_preimage_self.ge
  have e2 : (⊤ : (Spec (CommRingCat.of (s.sectionRingGrading W.val 0))).Opens) ≤
      (Spec.map (sectionRingZeroMap s W.val) ≫ W.property.fromSpec) ⁻¹ᵁ W.val :=
    fun x _ => e1 (Set.mem_univ ((Spec.map (sectionRingZeroMap s W.val)).base x))
  rw [← Scheme.Hom.appLE_comp_appLE (Proj.toSpecZero (s.sectionRingGrading W.val))
    (Spec.map (sectionRingZeroMap s W.val) ≫ W.property.fromSpec) W.val ⊤
    (Proj.basicOpen (s.sectionRingGrading W.val) (cHom W.val c)) e2 le_top,
    ← Scheme.Hom.appLE_comp_appLE (Spec.map (sectionRingZeroMap s W.val)) W.property.fromSpec
        W.val ⊤ ⊤ e1
      le_top]
  have h1 := Stacks.BaseSectionDictionary.fromSpec_appLE_top W.property e1
  have h3 := Stacks.BaseSectionDictionary.toSpecZero_appLE_basicOpen (s.sectionRingGrading W.val)
    (cHom_mem W.val c) hd le_top
  have e3 : (Spec.map (sectionRingZeroMap s W.val)).appLE ⊤ ⊤ le_top =
      (Spec.map (sectionRingZeroMap s W.val)).appTop := by
    change (Spec.map (sectionRingZeroMap s W.val)).app ⊤ ≫ (Spec _).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of (s.sectionRingGrading W.val 0))).Opens) ≤
        _)).op = (Spec.map (sectionRingZeroMap s W.val)).app ⊤
    rw [show (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of (s.sectionRingGrading W.val 0))).Opens) ≤
        _)).op = 𝟙 _ from Subsingleton.elim _ _]
    exact (congrArg (Scheme.Hom.app (Spec.map (sectionRingZeroMap s W.val)) ⊤ ≫ ·)
      ((Spec (CommRingCat.of (s.sectionRingGrading W.val 0))).presheaf.map_id _)).trans
        (Category.comp_id _)
  have e4 := Scheme.ΓSpecIso_naturality (sectionRingZeroMap s W.val)
  have e5 : ((Scheme.ΓSpecIso Γ(s.base, W.val)).inv ≫
        (Spec.map (sectionRingZeroMap s W.val)).appTop) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (s.sectionRingGrading W.val 0))).hom ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (s.sectionRingGrading W.val)
          (Submonoid.powers (cHom W.val c))) ≫ Proj.awayToSection _ _ =
      sectionRingZeroMap s W.val ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (s.sectionRingGrading W.val)
          (Submonoid.powers (cHom W.val c))) ≫ Proj.awayToSection _ _ := by
    rw [Category.assoc, reassoc_of% e4, Iso.inv_hom_id_assoc]
  exact (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) h1 e3) h3).trans e5

/-- The image of a function `r` on `W` in degree zero of the localization at `c` is the fraction
`baseFrac W c r`, that is `r / 1`. -/
theorem fromZero_sectionRingZeroMap (r : s.base.ringCatSheaf.obj.obj (op W.val)) :
    HomogeneousLocalization.fromZeroRingHom (s.sectionRingGrading W.val)
        (Submonoid.powers (cHom W.val c)) (sectionRingZeroMap s W.val r) = baseFrac W c r := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk]
  change (Localization.mk ((sectionRingZeroMap s W.val r : s.sectionRingGrading W.val 0) :
      s.sectionRing W.val) 1 : Localization.Away (cHom W.val c)) = _
  have hmem := sectionRingBaseMap_mem_zero s W.val r
  have e : ((sectionRingZeroMap s W.val r : s.sectionRingGrading W.val 0) : s.sectionRing W.val) =
      s.sectionRingBaseMap W.val r :=
    DirectSum.decompose_of_mem_same _ hmem
  rw [e]
  congr 1

/-- **The chart over `W` followed by the structure morphism, on a function**: `r ↦ r / 1`. -/
theorem chart_toBase_appLE (hd : 0 < d)
    (e : Proj.basicOpen (s.sectionRingGrading W.val) (cHom W.val c) ≤
      (relativeProjChart s W ≫ relativeProjToBase s) ⁻¹ᵁ W.val)
    (r : s.base.ringCatSheaf.obj.obj (op W.val)) :
    (relativeProjChart s W ≫ relativeProjToBase s).appLE W.val _ e r =
      Proj.awayToSection _ _ (baseFrac W c r) :=
  (congrArg (fun φ => φ r) (chart_toBase_appLE_hom W c hd e)).trans
    (congrArg (Proj.awayToSection _ _) (fromZero_sectionRingZeroMap W c r))

/-- **A morphism into `Proj_S(𝒜)` over `f`, factoring through the chart over `W`, satisfies the
base identity of a chart datum.** -/
theorem hgf_of_fac (hd : 0 < d) {T : Scheme.{u}} (f : T ⟶ s.base) {h : T ⟶ relativeProj s}
    (hπ : h ≫ relativeProjToBase s = f)
    (g : T ⟶ AlgebraicGeometry.Proj (s.sectionRingGrading W.val))
    (fac : h = g ≫ relativeProjChart s W) (hf : (⊤ : T.Opens) ≤ f ⁻¹ᵁ W.val)
    (hg : (⊤ : T.Opens) ≤ g ⁻¹ᵁ Proj.basicOpen (s.sectionRingGrading W.val) (cHom W.val c))
    (r : s.base.ringCatSheaf.obj.obj (op W.val)) :
    f.appLE W.val ⊤ hf r = g.appLE _ ⊤ hg (Proj.awayToSection _ _ (baseFrac W c r)) := by
  have hfg : f = g ≫ (relativeProjChart s W ≫ relativeProjToBase s) := by
    rw [← hπ, fac, Category.assoc]
  have e := (le_preimage_chart_toBase W).trans' (le_top :
    Proj.basicOpen (s.sectionRingGrading W.val) (cHom W.val c) ≤ ⊤)
  refine (congrArg (fun φ => φ r) (appLE_congr_of_eq hfg W.val ⊤ hf)).trans ?_
  refine (congrArg (fun φ => φ r) (Scheme.Hom.appLE_comp_appLE g
    (relativeProjChart s W ≫ relativeProjToBase s) W.val _ ⊤ e hg).symm).trans ?_
  exact congrArg (g.appLE _ ⊤ hg) (chart_toBase_appLE W c hd e r)

end Stacks.AlgebraicGeometry.RelativeProjQuadrupleTilde

end
