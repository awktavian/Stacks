module

public import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.RelativeProjModuleBaseChangeNested

/-!
# Shrinking the affine open of `S'` in the base-change comparison of `ℳ̃`

Let `g : S' ⟶ S`, let `s` and `s'` be relative `Proj` situations over `S` and `S'`, let `Φ`
identify the graded algebra of `s'` with the pullback of that of `s`, let `Ψ` identify `ℳ'` with
the pullback of `ℳ` degreewise, and let `r = relativeProjBaseChange g Φ hΦ`.

`StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/RelativeProjModuleBaseChangeNested.lean`
settles the nested case of the glueing compatibility of the base-change comparison of `ℳ̃` in the
direction where the affine open of `S` shrinks. This file settles the other direction, where the
affine open of `S'` shrinks, by instantiating
`Stacks.ProjModuleComparison.moduleMap_chartMember_pullback_eq`.

## Implementation notes

That instantiation is where the chain used to die: stated at
`Stacks.RelativeProj.Situation.projInclusionMap`, the comparison morphism of the charts of `s'`,
it exhausts the elaborator's heartbeats, and in the arrangement that does elaborate it exhausts
the kernel's budget. The generic lemma is stated at `AlgebraicGeometry.Proj.map`, and
`projInclusionMap` is *definitionally* that — the same morphism read through the identification of
its domain with the whole of the smaller homogeneous spectrum — so the two spellings differ by an
unfolding of `AlgebraicGeometry.Proj.map` which the elaborator is otherwise left to rediscover at
each of the four places the morphism occurs, inside a statement that also carries eleven
occurrences of `Stacks.RelativeProj.Situation.moduleSheaf`.

What makes it checkable is to pay that unfolding **once**, in a declaration of its own:
`Stacks.RelativeProj.Situation.projInclusionMap_eq_projMap` is the identity, by `rfl`, and the
statements below are written at `AlgebraicGeometry.Proj.map` so that nothing is unified against
`projInclusionMap` again. The morphism does not occur in the conclusion of
`Stacks.AlgebraicGeometry.ModuleHomGlue.localApp_ofPullback_eq`, only in its hypotheses, so the
glueing compatibility this file ends with is stated in neither spelling and needs no transport
back.

Heartbeats are counted per declaration, so the chain is split as well: the chart member is put
into the generic shape by
`Stacks.RelativeProj.Situation.moduleSheafBaseChangePullbackHom_eq`, the chart-refinement law is
restated at `AlgebraicGeometry.Proj.map` by
`pullbackIsoOfRestrictIso_comp_moduleMap_projMap`, and only then is the generic lemma applied.

The chart member is a `Stacks.AlgebraicGeometry.ModuleHomGlue.comp₃ToPullback` of three factors, and
the generic shape writes the first two of them at other spellings. Comparing the two composites as
wholes makes the kernel evaluate them, so
`Stacks.RelativeProj.Situation.moduleSheafBaseChangePullbackHom_eq` compares them factor by factor
through `Stacks.AlgebraicGeometry.ModuleHomGlue.comp₃ToPullback_inv_eq`, each factor at its own
head.

## Main results

* `Stacks.RelativeProj.Situation.projInclusionMap_eq_projMap`: the comparison morphism of the
  charts is `AlgebraicGeometry.Proj.map` of the restriction of graded section rings.
* `Stacks.AlgebraicGeometry.ModuleHomGlue.comp₃ToPullback_inv_eq` and
  `Stacks.AlgebraicGeometry.ModuleHomGlue.eq_hom_comp_of_eq`: rewriting a composite factor by
  factor, the comparison of the two spellings of each factor being a hypothesis.
* `Stacks.RelativeProj.Situation.moduleSheafBaseChangeChartHom_eq`: the chart comparison at the
  `pullbackIsoOfRestrictIso` and `moduleMap` spellings.
* `Stacks.RelativeProj.Situation.moduleSheafBaseChangePullbackHom_eq`: the chart member of the
  base-change comparison, in the shape the generic nested lemma is stated at.
* `Stacks.RelativeProj.Situation.moduleSheafBaseChangePullbackHom_source_le`: **the chart member
  over `(W, W₁')` is the inverse image of the one over `(W, W₂')`** along the comparison morphism
  of the charts of `s'`, for `W₁' ≤ W₂'` inside the preimage of `W`.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Stacks.SheafOfModules Stacks.ProjModuleComparison

universe u

attribute [local instance] Stacks.RelativeProj.Situation.sectionModuleDecomposition

namespace Stacks.AlgebraicGeometry.ModuleHomGlue

section Comp₃Eq

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {M N : Y.Modules} {P Q R : X.Modules}

/-- **`Stacks.AlgebraicGeometry.ModuleHomGlue.comp₃ToPullback` against a composite ending in the
identification of the inverse image at the target**: if `a = a'` and `b = i.hom ≫ m`, then
`comp₃ToPullback f a b e.inv` is
`a' ≫ i.hom ≫ m ≫ (((restrictFunctorIsoPullback f).app N).symm ≪≫ e).inv`.

The hypotheses carry the comparison of two spellings of each factor, so that the kernel compares
the factors one by one, each at its own head. -/
public theorem comp₃ToPullback_inv_eq {a a' : (Scheme.Modules.pullback f).obj M ⟶ P}
    {b : P ⟶ Q} {i : P ≅ R} {m : R ⟶ Q} (e : N.restrict f ≅ Q) (ha : a = a')
    (hb : b = i.hom ≫ m) :
    comp₃ToPullback f a b e.inv = a' ≫ i.hom ≫ m ≫
      (((Scheme.Modules.restrictFunctorIsoPullback f).app N).symm ≪≫ e).inv := by
  subst ha hb
  simp [comp₃ToPullback]

end Comp₃Eq

/-- **An equation `φ = i.hom ≫ m` transported along equations of its two factors.** It is used
with the defining equation of a definition as `hφ`, so that `i` and `m` are read off the
definition's value, and with `rfl` for `hi` and `hm`. -/
public theorem eq_hom_comp_of_eq {X : Scheme.{u}} {A B C : X.Modules} {φ : A ⟶ C}
    {i i' : A ≅ B} {m m' : B ⟶ C} (hφ : φ = i.hom ≫ m) (hi : i = i') (hm : m = m') :
    φ = i'.hom ≫ m' := by
  subst hi hm
  exact hφ

end Stacks.AlgebraicGeometry.ModuleHomGlue

namespace Stacks.RelativeProj.Situation

open Stacks.AlgebraicGeometry.ModuleHomGlue

/-! ### The comparison morphism of charts at the spelling the generic lemmas use -/

/-- **The comparison morphism of the charts over an inclusion of affine opens is
`AlgebraicGeometry.Proj.map` of the restriction of graded section rings.** True by unfolding
`Stacks.RelativeProj.Situation.projInclusionMap`, which reads that morphism through the
identification of its domain with the whole of the smaller homogeneous spectrum.

It is worth a declaration of its own: the generic lemmas about morphisms of homogeneous spectra
are stated at `AlgebraicGeometry.Proj.map`, and leaving the elaborator to rediscover this identity
at each occurrence of the morphism in a large statement is what exhausts the heartbeat budget. -/
public theorem projInclusionMap_eq_projMap {t : Situation.{u}} {W W' : t.base.affineOpens}
    (h : W ≤ W') :
    projInclusionMap t W.val W'.val h W.property W'.property
      = AlgebraicGeometry.Proj.map (gradedSectionRestriction t W.val W'.val h)
          (irrelevant_le_map_gradedSectionRestriction t W.val W'.val h W.property W'.property) :=
  rfl

/-- The chart transition law of a relative projective spectrum, written at
`AlgebraicGeometry.Proj.map`: `Stacks.RelativeProj.Situation.relativeProjChart_transition`
transported along `Stacks.RelativeProj.Situation.projInclusionMap_eq_projMap`. -/
public theorem projMap_comp_relativeProjChart {t : Situation.{u}} {W W' : t.base.affineOpens}
    (h : W ≤ W') :
    AlgebraicGeometry.Proj.map (gradedSectionRestriction t W.val W'.val h)
          (irrelevant_le_map_gradedSectionRestriction t W.val W'.val h W.property W'.property)
        ≫ relativeProjChart t W'
      = relativeProjChart t W :=
  (congrArg (· ≫ relativeProjChart t W') (projInclusionMap_eq_projMap h)).symm.trans
    (relativeProjChart_transition t h)

/-- The chart-refinement law of the glueing of `ℳ̃`, written at `AlgebraicGeometry.Proj.map`. This
is `Stacks.RelativeProj.Situation.pullbackIsoOfRestrictIso_comp_moduleMap` at the other spelling
of the comparison morphism of charts; the two statements are the same term, and stating this one
separately is what keeps that unfolding out of the proof below. -/
public theorem pullbackIsoOfRestrictIso_comp_moduleMap_projMap {t : Situation.{u}}
    (𝒬 : SheafOfModules.LeftGradedModule.{u, u, u} t.algebra)
    [∀ n : ℤ, (𝒬.piece n).IsQuasicoherent] {W W' : t.base.affineOpens} (h : W ≤ W') :
    (Scheme.Modules.pullbackIsoOfRestrictIso (relativeProjChart t W') (moduleSheafChartIso 𝒬 W')
          (AlgebraicGeometry.Proj.map (gradedSectionRestriction t W.val W'.val h)
            (irrelevant_le_map_gradedSectionRestriction t W.val W'.val h W.property W'.property))
          (projMap_comp_relativeProjChart h).symm).hom
        ≫ moduleMap (gradedSectionRestriction t W.val W'.val h)
            (irrelevant_le_map_gradedSectionRestriction t W.val W'.val h W.property W'.property)
            (sectionModuleRestrictₛₗ 𝒬 h) (sectionModuleRestrictₛₗ_mem_grading 𝒬 h)
      = (((Scheme.Modules.restrictFunctorIsoPullback (relativeProjChart t W)).app
            (moduleSheaf 𝒬)).symm ≪≫ moduleSheafChartIso 𝒬 W).hom :=
  pullbackIsoOfRestrictIso_comp_moduleMap 𝒬 h

/-! ### The chart member of the base-change comparison, in the generic shape -/

variable {s s' : Situation.{u}} (g : s'.base ⟶ s.base)
  (Φ : SheafOfModules.GradedAlgebra.UnitalHom
    (Stacks.Conormal.gradedPullback g s.algebra) s'.algebra)
  (hΦ : ∀ m : ℕ, IsIso (Φ.app (m : ℤ)))
  {ℳ : SheafOfModules.LeftGradedModule.{u, u, u} s.algebra}
  {ℳ' : SheafOfModules.LeftGradedModule.{u, u, u} s'.algebra}
  (Ψ : ∀ n : ℤ, (Scheme.Modules.pullback g).obj (ℳ.piece n) ⟶ ℳ'.piece n)
  (hΨ : ∀ (i : ℕ) (n : ℤ) (W : s.base.Opens) (W' : s'.base.Opens) (h : W' ≤ g ⁻¹ᵁ W)
    (a : s.sectionPieces W i) (x : sectionModulePieces ℳ W n),
    pieceSectionModuleHom g Ψ ((i : ℤ) + n) W W' h (ℳ.smul (i : ℤ) n (op W) a x)
      = ℳ'.smul (i : ℤ) n (op W') (pieceSectionHom g Φ i W W' h a)
          (pieceSectionModuleHom g Ψ n W W' h x))

variable [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] [∀ n : ℤ, (ℳ'.piece n).IsQuasicoherent]

/-- The chart square of the base-change morphism over a pair of affine opens, stated at the pair
rather than at an index of the chart cover. This is
`Stacks.RelativeProj.Situation.relativeProjChart_comp_relativeProjBaseChange_eq`, and its purpose
is to spend the reduction of the cover index's projections here, once, instead of inside the
statements below. -/
public theorem relativeProjChart_comp_projMap (W : s.base.affineOpens)
    (W' : s'.base.affineOpens) (h : W'.val ≤ g ⁻¹ᵁ W.val) :
    relativeProjChart s' W' ≫ relativeProjBaseChange g Φ hΦ
      = AlgebraicGeometry.Proj.map (gradedBaseChange g Φ W.val W'.val h)
            (irrelevant_le_gradedBaseChange g Φ W W' h hΦ)
        ≫ relativeProjChart s W :=
  relativeProjChart_comp_relativeProjBaseChange_eq g Φ hΦ ⟨(W', W), h⟩

include hΨ in
omit [∀ n : ℤ, (ℳ'.piece n).IsQuasicoherent] in
/-- **The chart comparison of the base change of `ℳ̃`, at the spellings the generic nested lemma
is stated at**: `AlgebraicGeometry.Scheme.Modules.pullbackIsoOfRestrictIso` for the identification
of the inverse image with the chart sheaf, and `Stacks.ProjModuleComparison.moduleMap` for the
comparison of chart sheaves, which are the values of the two factors of
`Stacks.RelativeProj.Situation.moduleSheafBaseChangeChartHom`. The factors are read off its
defining equation. -/
public theorem moduleSheafBaseChangeChartHom_eq (p : (baseChangeCover g).I₀) :
    moduleSheafBaseChangeChartHom g Φ hΦ Ψ hΨ p
      = (Scheme.Modules.pullbackIsoOfRestrictIso (relativeProjChart s p.val.2)
              (moduleSheafChartIso ℳ p.val.2)
              (AlgebraicGeometry.Proj.map (gradedBaseChange g Φ p.val.2.val p.val.1.val p.property)
                (irrelevant_le_gradedBaseChange g Φ p.val.2 p.val.1 p.property hΦ))
              (relativeProjChart_comp_projMap g Φ hΦ p.val.2 p.val.1 p.property)).hom
        ≫ moduleMap (gradedBaseChange g Φ p.val.2.val p.val.1.val p.property)
            (irrelevant_le_gradedBaseChange g Φ p.val.2 p.val.1 p.property hΦ)
            (sectionModuleBaseChangeₛₗ g Φ Ψ hΨ p.val.2.val p.val.1.val p.property)
            (fun i {_} hz =>
              sectionModuleBaseChange_mem_grading g Ψ p.val.2.val p.val.1.val p.property i hz) :=
  eq_hom_comp_of_eq (moduleSheafBaseChangeChartHom.eq_1 g Φ hΦ Ψ hΨ p) rfl rfl

include hΨ in
/-- **The chart member of the base-change comparison of `ℳ̃`, in the shape the generic nested
lemma is stated at.** `Stacks.RelativeProj.Situation.moduleSheafBaseChangePullbackHom` is
`Stacks.AlgebraicGeometry.ModuleHomGlue.comp₃ToPullback` of three factors and the generic shape is
a composite of four morphisms: the first factor is the component of
`AlgebraicGeometry.Scheme.Modules.pullbackComp` read through `CategoryTheory.Iso.app_hom`, and the
second splits into two by `moduleSheafBaseChangeChartHom_eq`.

The index of the chart cover is a *variable* here, and the pair of affine opens appears only
through its projections. Writing it instead as the pair, with the index built by its constructor,
makes the kernel reduce that constructor inside a statement with eleven occurrences of
`Stacks.RelativeProj.Situation.moduleSheaf`, and that exhausts its budget; against a variable the
projections are inert. -/
public theorem moduleSheafBaseChangePullbackHom_eq (p : (baseChangeCover g).I₀) :
    moduleSheafBaseChangePullbackHom g Φ hΦ Ψ hΨ p
      = (Scheme.Modules.pullbackComp (relativeProjChart s' p.val.1)
            (relativeProjBaseChange g Φ hΦ)).hom.app (moduleSheaf ℳ)
        ≫ (Scheme.Modules.pullbackIsoOfRestrictIso (relativeProjChart s p.val.2)
              (moduleSheafChartIso ℳ p.val.2)
              (AlgebraicGeometry.Proj.map (gradedBaseChange g Φ p.val.2.val p.val.1.val p.property)
                (irrelevant_le_gradedBaseChange g Φ p.val.2 p.val.1 p.property hΦ))
              (relativeProjChart_comp_projMap g Φ hΦ p.val.2 p.val.1 p.property)).hom
        ≫ moduleMap (gradedBaseChange g Φ p.val.2.val p.val.1.val p.property)
            (irrelevant_le_gradedBaseChange g Φ p.val.2 p.val.1 p.property hΦ)
            (sectionModuleBaseChangeₛₗ g Φ Ψ hΨ p.val.2.val p.val.1.val p.property)
            (fun i {_} hz =>
              sectionModuleBaseChange_mem_grading g Ψ p.val.2.val p.val.1.val p.property i hz)
        ≫ (((Scheme.Modules.restrictFunctorIsoPullback
              (relativeProjChart s' p.val.1)).app (moduleSheaf ℳ')).symm
            ≪≫ moduleSheafChartIso ℳ' p.val.1).inv :=
  -- The chart, the chart identification and the first factor are given explicitly, so that the
  -- implicit arguments are read off this statement rather than off the definition's value.
  comp₃ToPullback_inv_eq (relativeProjChart s' p.val.1) (moduleSheafChartIso ℳ' p.val.1)
    (Iso.app_hom (Scheme.Modules.pullbackComp (relativeProjChart s' p.val.1)
      (relativeProjBaseChange g Φ hΦ)) (moduleSheaf ℳ))
    (moduleSheafBaseChangeChartHom_eq g Φ hΦ Ψ hΨ p)

/-! ### Shrinking the affine open of `S'` -/

section SourceLe

variable (W : s.base.affineOpens) {W₁' W₂' : s'.base.affineOpens} (h' : W₁' ≤ W₂')
  (h₂ : W₂'.val ≤ g ⁻¹ᵁ W.val) (h₁ : W₁'.val ≤ g ⁻¹ᵁ W.val)

include hΨ in
/-- **The chart member of the base-change comparison over `(W, W₁')` is the inverse image of the
one over `(W, W₂')`** along the comparison morphism of the charts of `s'` attached to `W₁' ≤ W₂'`,
for two affine opens of `S'` inside the preimage of one affine open `W` of `S`.

This is `Stacks.ProjModuleComparison.moduleMap_chartMember_pullback_eq` for the chart of `S` over
`W` and the two charts of `S'`: the chart-refinement law of the glueing of `ℳ̃` on `S'` is
`pullbackIsoOfRestrictIso_comp_moduleMap_projMap`, and the factorization of the graded base change
is `Stacks.RelativeProj.Situation.gradedRestrict_comp_gradedBaseChange` with its module companion
`Stacks.RelativeProj.Situation.sectionModuleRestrict_sectionModuleBaseChange`.

Both sides are morphisms of inverse images along the chart over `W₁'`, so this is the hypothesis
`hφ` of `Stacks.AlgebraicGeometry.ModuleHomGlue.localApp_ofPullback_eq`.

The two chart members are written out rather than named by
`Stacks.RelativeProj.Situation.moduleSheafBaseChangePullbackHom`, whose argument is an index of
the chart cover: naming them would put that index's constructor inside this statement, and
reducing it here is what exhausts the kernel's budget.
`Stacks.RelativeProj.Situation.moduleSheafBaseChangePullbackHom_eq` relates the two spellings at a
*variable* index, which is where that step belongs. With both members written out this proof is a
single application, with nothing to rewrite. -/
public theorem moduleSheafBaseChangePullbackHom_source_le :
    (Scheme.Modules.pullbackCongr (projMap_comp_relativeProjChart h')).inv.app
          ((Scheme.Modules.pullback (relativeProjBaseChange g Φ hΦ)).obj (moduleSheaf ℳ))
        ≫ (Scheme.Modules.pullbackComp
              (AlgebraicGeometry.Proj.map (gradedSectionRestriction s' W₁'.val W₂'.val h')
                (irrelevant_le_map_gradedSectionRestriction s' W₁'.val W₂'.val h' W₁'.property
                    W₂'.property))
              (relativeProjChart s' W₂')).inv.app
            ((Scheme.Modules.pullback (relativeProjBaseChange g Φ hΦ)).obj (moduleSheaf ℳ))
        ≫ (Scheme.Modules.pullback
              (AlgebraicGeometry.Proj.map (gradedSectionRestriction s' W₁'.val W₂'.val h')
                (irrelevant_le_map_gradedSectionRestriction s' W₁'.val W₂'.val h' W₁'.property
                    W₂'.property))).map
            ((Scheme.Modules.pullbackComp (relativeProjChart s' W₂')
                  (relativeProjBaseChange g Φ hΦ)).hom.app (moduleSheaf ℳ)
              ≫ (Scheme.Modules.pullbackIsoOfRestrictIso (relativeProjChart s W)
                    (moduleSheafChartIso ℳ W)
                    (AlgebraicGeometry.Proj.map (gradedBaseChange g Φ W.val W₂'.val h₂)
                      (irrelevant_le_gradedBaseChange g Φ W W₂' h₂ hΦ))
                    (relativeProjChart_comp_projMap g Φ hΦ W W₂' h₂)).hom
              ≫ moduleMap (gradedBaseChange g Φ W.val W₂'.val h₂)
                  (irrelevant_le_gradedBaseChange g Φ W W₂' h₂ hΦ)
                  (sectionModuleBaseChangeₛₗ g Φ Ψ hΨ W.val W₂'.val h₂)
                  (fun i {_} hz => sectionModuleBaseChange_mem_grading g Ψ W.val W₂'.val h₂ i hz)
              ≫ (((Scheme.Modules.restrictFunctorIsoPullback
                    (relativeProjChart s' W₂')).app (moduleSheaf ℳ')).symm
                  ≪≫ moduleSheafChartIso ℳ' W₂').inv)
        ≫ (Scheme.Modules.pullbackComp
              (AlgebraicGeometry.Proj.map (gradedSectionRestriction s' W₁'.val W₂'.val h')
                (irrelevant_le_map_gradedSectionRestriction s' W₁'.val W₂'.val h' W₁'.property
                    W₂'.property))
              (relativeProjChart s' W₂')).hom.app (moduleSheaf ℳ')
        ≫ (Scheme.Modules.pullbackCongr
              (projMap_comp_relativeProjChart h')).hom.app (moduleSheaf ℳ')
      = (Scheme.Modules.pullbackComp (relativeProjChart s' W₁')
            (relativeProjBaseChange g Φ hΦ)).hom.app (moduleSheaf ℳ)
        ≫ (Scheme.Modules.pullbackIsoOfRestrictIso (relativeProjChart s W)
              (moduleSheafChartIso ℳ W)
              (AlgebraicGeometry.Proj.map (gradedBaseChange g Φ W.val W₁'.val h₁)
                (irrelevant_le_gradedBaseChange g Φ W W₁' h₁ hΦ))
              (relativeProjChart_comp_projMap g Φ hΦ W W₁' h₁)).hom
        ≫ moduleMap (gradedBaseChange g Φ W.val W₁'.val h₁)
            (irrelevant_le_gradedBaseChange g Φ W W₁' h₁ hΦ)
            (sectionModuleBaseChangeₛₗ g Φ Ψ hΨ W.val W₁'.val h₁)
            (fun i {_} hz => sectionModuleBaseChange_mem_grading g Ψ W.val W₁'.val h₁ i hz)
        ≫ (((Scheme.Modules.restrictFunctorIsoPullback
              (relativeProjChart s' W₁')).app (moduleSheaf ℳ')).symm
            ≪≫ moduleSheafChartIso ℳ' W₁').inv :=
  moduleMap_chartMember_pullback_eq
    (gradedBaseChange g Φ W.val W₂'.val h₂) (irrelevant_le_gradedBaseChange g Φ W W₂' h₂ hΦ)
    (sectionModuleBaseChangeₛₗ g Φ Ψ hΨ W.val W₂'.val h₂)
    (fun i {_} hz => sectionModuleBaseChange_mem_grading g Ψ W.val W₂'.val h₂ i hz)
    (gradedSectionRestriction s' W₁'.val W₂'.val h')
    (irrelevant_le_map_gradedSectionRestriction s' W₁'.val W₂'.val h' W₁'.property W₂'.property)
    (sectionModuleRestrictₛₗ ℳ' h') (sectionModuleRestrictₛₗ_mem_grading ℳ' h')
    (gradedBaseChange g Φ W.val W₁'.val h₁) (irrelevant_le_gradedBaseChange g Φ W W₁' h₁ hΦ)
    (sectionModuleBaseChangeₛₗ g Φ Ψ hΨ W.val W₁'.val h₁)
    (fun i {_} hz => sectionModuleBaseChange_mem_grading g Ψ W.val W₁'.val h₁ i hz)
    (relativeProjBaseChange g Φ hΦ) (relativeProjChart s W) (moduleSheafChartIso ℳ W)
    (relativeProjChart s' W₂') (moduleSheafChartIso ℳ' W₂')
    (projMap_comp_relativeProjChart h') (moduleSheafChartIso ℳ' W₁')
    (relativeProjChart_comp_projMap g Φ hΦ W W₂' h₂)
    (relativeProjChart_comp_projMap g Φ hΦ W W₁' h₁)
    (pullbackIsoOfRestrictIso_comp_moduleMap_projMap ℳ' h')
    (gradedRestrict_comp_gradedBaseChange g Φ W.val h' h₂ h₁).symm
    (fun m => (sectionModuleRestrict_sectionModuleBaseChange g Ψ W.val h' h₂ h₁ m).symm)

end SourceLe

end Stacks.RelativeProj.Situation

end
