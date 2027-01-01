module

public import StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaRestrictionSections
public import StacksFrontier.AlgebraicGeometry.RelativeProjLeftGradedTensorGlue

/-!
# The chart comparison of property (6) of Tag 01O7, transported onto the glued sheaves

Let `s` be a relative `Proj` situation and let `ℳ`, `𝒩` be left graded modules over its graded
algebra with quasi-coherent homogeneous pieces. Property (6) of Tag 01O7 asks for a morphism
`ℳ̃ ⊗_𝒪 𝒩̃ ⟶ (ℳ ⊗_𝒜 𝒩)~` on the relative projective spectrum, and
`Stacks.RelativeProj.Situation.moduleSheafTensorChartMap` is the member of that morphism over an
affine open `W` of the base: the chart comparison
`Stacks.RelativeProj.Situation.moduleChartTensorMap`, conjugated by the identification of the
restriction of a tensor product with the tensor product of the restrictions
(`Stacks.ProjectionFormula.restrictTensorIso` and
`Stacks.ProjectionFormula.tensorSheafIsoMk`) and by the chart identifications
`Stacks.RelativeProj.Situation.moduleSheafChartIso` of the two factors and of the target.

This file reads that conjugated morphism on a pure tensor of honest sections of `ℳ̃` and `𝒩̃`,
which is what the glueing of the chart members has to compare.

## Main results

* `RelativeProj.Situation.moduleSheafChartIso_moduleSheafTensorChartMap_toTensorSheafSection_tmul`:
  **the chart comparison of property (6), read through the chart identification of the target,
  carries the image of a pure tensor of sections of `ℳ̃` and `𝒩̃` over the image of an open of the
  chart to the image under the chart comparison of the pure tensor of the chart readings of those
  sections.** The three conjugating isomorphisms are discharged here: the target's chart
  identification cancels, and the two factors cross the restriction comparison unchanged.
* `Stacks.RelativeProj.Situation.modulePushforwardMap_chartSectionsIso`: **reading a section of
  `ℳ̃` on the chart over the larger of two nested affine opens of the base and then comparing the
  chart sheaves is reading it on the chart over the smaller one.** This identifies the transition
  of the glueing datum of `ℳ̃` with `Stacks.RelativeProj.Situation.modulePushforwardMap`.
* `Stacks.ProjectionFormula.restrictTensorIso_hom_app_toTensorSheafSection_tmul` and
  `Stacks.ProjectionFormula.tensorSheafIsoMk_hom_app_toTensorSheafSection_tmul`: the restriction
  comparison of a tensor product and the tensor product of two isomorphisms on the image of a pure
  tensor of sections.
* `Stacks.AlgebraicGeometry.ModuleHomGlue.localApp_apply`: the action of
  `Stacks.AlgebraicGeometry.ModuleHomGlue.localApp` on a section, as
  `Stacks.AlgebraicGeometry.ModuleHomGlue.appImage` conjugated by the restriction maps along the
  equality of opens that `localApp` transports along.

## Implementation notes

The two comparisons named `restrictTensorIso` — `Stacks.ProjectionFormula.restrictTensorIso`,
which the chart member is built from, and
`Stacks.AlgebraicGeometry.RestrictionSections.restrictTensorIso`, which has the description on
local sections — are the same term, and the second one's description applies to the first with no
bridge. The equality of the two *isomorphisms* is not provable within the heartbeat budget, but
the equality of their values on the image of a pure tensor is, and that is all that is used:
`Stacks.ProjectionFormula.restrictTensorIso_hom_app_toTensorSheafSection_tmul` states it at the
`Stacks.ProjectionFormula` spelling, for an arbitrary open immersion, and proves it by the
`RestrictionSections` lemma.

The main result reads the chart member through its defining equation
`Stacks.RelativeProj.Situation.moduleSheafTensorChartMap.eq_1`, never through a composite written
out again here. The value of `Stacks.RelativeProj.Situation.moduleSheafTensorChartMap` spells the
proofs among its implicit arguments (the `AddSubgroupClass` argument of the chart's `Proj`, the
sheaf condition of the structure sheaf) by auxiliary theorems of its own module, while a statement
of this file spells them as written; on sections, under `.val.app` and `.hom`, the two spellings
are compared by evaluating the restriction comparison. So the factors are taken from the defining
equation by `val_app_hom_apply_of_eq_comp_inv`, and the two section-level lemmas applied to them,
`Stacks.ProjectionFormula.restrictTensorIso_hom_app_toTensorSheafSection_tmul` and
`Stacks.ProjectionFormula.tensorSheafIsoMk_hom_app_toTensorSheafSection_tmul`, are stated for
arbitrary data, so that unification reads their arguments off the factors.

`AlgebraicGeometry.ProjectiveSpectrum.isPrime` is installed as a local instance at file scope, as
in the files proving the fibre and glue identities: an `attribute [local instance]` inside a
namespace does not survive the `end`.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01MK](https://stacks.math.columbia.edu/tag/01MK)
* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)

## Not done here

No Stacks tag is carried. The morphism of property (6) of Tag 01O7 is not constructed: the
identity proved here is about one chart member on the image of a pure tensor, and the hypothesis
`hψ` of `Stacks.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover` compares two
chart members on an arbitrary section. Nothing here passes from pure tensors to arbitrary
sections.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.GradedLocalization Stacks.ProjModuleComparison
open Stacks.AlgebraicGeometry.ProjSheafFunctoriality
open scoped TensorProduct

universe u

attribute [local instance] ProjectiveSpectrum.isPrime

namespace Stacks.AlgebraicGeometry.ModuleHomGlue

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {M N : Y.Modules}
  (ψ : M.restrict f ⟶ N.restrict f)

/-- `localApp` is `appImage` conjugated by the restriction maps along the equality of opens. -/
public theorem localApp_apply {W : X.Opens} {V : Y.Opens} (hWV : f ''ᵁ W = V)
    (x : ToType (M.val.obj (op V))) :
    localApp f ψ hWV x =
      N.presheaf.map (eqToHom hWV.symm).op
        (appImage f ψ W (M.presheaf.map (eqToHom hWV).op x)) := by
  subst hWV
  simp
  rfl

end Stacks.AlgebraicGeometry.ModuleHomGlue

namespace Stacks.ProjectionFormula

open Stacks.SheafOfModules

/-- **The restriction-of-a-tensor-product comparison carries the image of a pure tensor of
sections over the image open to the image of the same pure tensor**, for an arbitrary open
immersion `j`. This is
`Stacks.AlgebraicGeometry.RestrictionSections.restrictTensorIso_hom_unit_tmul` read at the
`Stacks.ProjectionFormula.restrictTensorIso` spelling. -/
public theorem restrictTensorIso_hom_app_toTensorSheafSection_tmul {X Y : Scheme.{u}}
    (j : X ⟶ Y) [IsOpenImmersion j] (F G : Y.Modules) (U : X.Opens)
    (a : ToType (F.val.obj (op (j ''ᵁ U)))) (b : ToType (G.val.obj (op (j ''ᵁ U)))) :
    (((restrictTensorIso j F G).hom.val.app (op U)).hom
        (TensorStalkRingedSpace.toTensorSheafSection Y.toRingedSpace F G (op (j ''ᵁ U))
          (a ⊗ₜ[_] b)))
      = TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace
          ((Scheme.Modules.restrictFunctor j).obj F) ((Scheme.Modules.restrictFunctor j).obj G)
          (op U) (a ⊗ₜ[_] b) :=
  Stacks.AlgebraicGeometry.RestrictionSections.restrictTensorIso_hom_unit_tmul j F G U a b

/-- **`tensorSheafIsoMk e d` carries the image of a pure tensor of sections to the image of the
pure tensor of their images under `e` and `d`.** This is
`Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheafMap_app_toTensorSheafSection` for the
forward maps. -/
public theorem tensorSheafIsoMk_hom_app_toTensorSheafSection_tmul {X : RingedSpace.{u, u}}
    {F F' G G' : _root_.SheafOfModules.{u} (structureSheafRing X)} (e : F ≅ F') (d : G ≅ G')
    (U : TopologicalSpace.Opens X.carrier) (m : F.val.obj (op U)) (n : G.val.obj (op U)) :
    (((tensorSheafIsoMk e d).hom.val.app (op U)).hom
        (TensorStalkRingedSpace.toTensorSheafSection X F G (op U)
          (m ⊗ₜ[X.presheaf.obj (op U)] n)))
      = TensorStalkRingedSpace.toTensorSheafSection X F' G' (op U)
          ((e.hom.val.app (op U)).hom m ⊗ₜ[X.presheaf.obj (op U)]
            (d.hom.val.app (op U)).hom n) :=
  TensorStalkRingedSpace.tensorSheafMap_app_toTensorSheafSection X F G F' G' e.hom d.hom U m n

end Stacks.ProjectionFormula

namespace Stacks.RelativeProj.Situation

open Stacks.SheafOfModules

/-- **A morphism of sheaves of modules on a scheme defined as `a ≫ b ≫ c ≫ e.inv`, followed by
`e.hom`, is `a ≫ b ≫ c` on sections.** It takes the defining equation `hφ` of the morphism, so
that the factors are read off the definition's value rather than elaborated again. -/
private theorem val_app_hom_apply_of_eq_comp_inv {X : Scheme.{u}} {A B D E F : X.Modules}
    {φ : A ⟶ F} {a : A ⟶ B} {b : B ⟶ D} {c : D ⟶ E} {e : F ≅ E} (hφ : φ = a ≫ b ≫ c ≫ e.inv)
    (Z : (TopologicalSpace.Opens X)ᵒᵖ) (x : ToType (A.val.obj Z)) :
    (e.hom.val.app Z).hom ((φ.val.app Z).hom x) =
      (c.val.app Z).hom ((b.val.app Z).hom ((a.val.app Z).hom x)) := by
  subst hφ
  have h : (a ≫ b ≫ c ≫ e.inv) ≫ e.hom = a ≫ b ≫ c := by simp
  exact congrArg (fun k : A ⟶ E => (k.val.app Z).hom x) h

variable {s : Situation.{u}} (ℳ : SheafOfModules.LeftGradedModule.{u, u, u} s.algebra)
  [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent]

/-- Reading a section of `ℳ̃` on the chart over the bigger open and then comparing the chart
sheaves is reading it on the chart over the smaller open. -/
public theorem modulePushforwardMap_chartSectionsIso {W W' : s.base.affineOpens} (h : W ≤ W')
    {V : (relativeProj s).Opens} (hV : V ≤ (relativeProjChart s W).opensRange)
    (x : ToType ((moduleSheaf ℳ).val.obj (op V))) :
    ((modulePushforwardMap ℳ h).val.app (op V)).hom
        (((modulesDirectedGlueData ℳ).chartSectionsIso W'
          (hV.trans (opensRange_relativeProjChart_mono s h))).hom x)
      = ((modulesDirectedGlueData ℳ).chartSectionsIso W hV).hom x := by
  refine Eq.trans ?_ ((modulesDirectedGlueData ℳ).toModulesGlueData.trans_chartSectionsIso
    W' W (hV.trans (opensRange_relativeProjChart_mono s h)) hV x)
  refine Eq.trans ?_ ((modulesDirectedGlueData ℳ).pairTrans_eq_trans_symm h hV
    (((modulesDirectedGlueData ℳ).chartSectionsIso W'
      (hV.trans (opensRange_relativeProjChart_mono s h))).hom x)).symm
  exact (LinearEquiv.eq_symm_apply _).mpr
    ((LinearEquiv.ofBijective _ (bijective_modulePushforwardMap_app ℳ h hV)).symm_apply_apply _)


attribute [local instance] sectionModuleDecomposition

variable (𝒩 : SheafOfModules.LeftGradedModule.{u, u, u} s.algebra)
  [∀ n : ℤ, (𝒩.piece n).IsQuasicoherent]

/-- **The restriction-of-a-tensor-product comparison carries the image of a pure tensor of
sections over the image open to the image of the same pure tensor.** This is
`Stacks.AlgebraicGeometry.RestrictionSections.restrictTensorIso_hom_unit_tmul` read at the
`Stacks.ProjectionFormula.restrictTensorIso` spelling, which the chart comparison of property
(6) is built from; the two comparisons are the same term, and no bridge is needed. -/
public theorem restrictTensorIso_app_toTensorSheafSection_tmul (W : s.base.affineOpens)
    (U₁ : (AlgebraicGeometry.Proj (s.sectionRingGrading W.val)).Opens)
    (a : ToType ((moduleSheaf ℳ).val.obj (op (relativeProjChart s W ''ᵁ U₁))))
    (b : ToType ((moduleSheaf 𝒩).val.obj (op (relativeProjChart s W ''ᵁ U₁)))) :
    (((Stacks.ProjectionFormula.restrictTensorIso (relativeProjChart s W)
          (moduleSheaf ℳ) (moduleSheaf 𝒩)).hom.val.app (op U₁)).hom
        (TensorStalkRingedSpace.toTensorSheafSection (relativeProj s).toRingedSpace
          (moduleSheaf ℳ) (moduleSheaf 𝒩) (op (relativeProjChart s W ''ᵁ U₁)) (a ⊗ₜ[_] b)))
      = TensorStalkRingedSpace.toTensorSheafSection
          (AlgebraicGeometry.Proj (s.sectionRingGrading W.val)).toRingedSpace
          ((Scheme.Modules.restrictFunctor (relativeProjChart s W)).obj (moduleSheaf ℳ))
          ((Scheme.Modules.restrictFunctor (relativeProjChart s W)).obj (moduleSheaf 𝒩))
          (op U₁) (a ⊗ₜ[_] b) :=
  Stacks.ProjectionFormula.restrictTensorIso_hom_app_toTensorSheafSection_tmul
    (relativeProjChart s W) (moduleSheaf ℳ) (moduleSheaf 𝒩) U₁ a b

/-- **The chart comparison of property (6), read through the chart identification of the target**,
on the image of a pure tensor of sections of `ℳ̃` and `𝒩̃` over the image of an open of the
chart. -/
public theorem moduleSheafChartIso_moduleSheafTensorChartMap_toTensorSheafSection_tmul
    (W : s.base.affineOpens) (U₁ : (AlgebraicGeometry.Proj (s.sectionRingGrading W.val)).Opens)
    (a : ToType ((moduleSheaf ℳ).val.obj (op (relativeProjChart s W ''ᵁ U₁))))
    (b : ToType ((moduleSheaf 𝒩).val.obj (op (relativeProjChart s W ''ᵁ U₁)))) :
    letI := tensorGrading_decomposition (S := s.sectionRing W.val) (s.sectionRingGrading W.val)
      (sectionModuleGrading ℳ W.val) (sectionModuleGrading 𝒩 W.val)
    letI := tensorGrading_gradedSMul (S := s.sectionRing W.val) (s.sectionRingGrading W.val)
      (sectionModuleGrading ℳ W.val) (sectionModuleGrading 𝒩 W.val)
    (((moduleSheafChartIso (s.leftGradedTensor ℳ 𝒩) W).hom.val.app (op U₁)).hom
        (((moduleSheafTensorChartMap ℳ 𝒩 W).val.app (op U₁)).hom
          (TensorStalkRingedSpace.toTensorSheafSection (relativeProj s).toRingedSpace
            (moduleSheaf ℳ) (moduleSheaf 𝒩) (op (relativeProjChart s W ''ᵁ U₁)) (a ⊗ₜ[_] b))))
      = ((moduleChartTensorMap ℳ 𝒩 W).val.app (op U₁)).hom
          (TensorStalkRingedSpace.toTensorSheafSection
            (AlgebraicGeometry.Proj (s.sectionRingGrading W.val)).toRingedSpace
            (moduleChart ℳ W) (moduleChart 𝒩 W) (op U₁)
            (((moduleSheafChartIso ℳ W).hom.val.app (op U₁)).hom a ⊗ₜ[_]
              ((moduleSheafChartIso 𝒩 W).hom.val.app (op U₁)).hom b)) := by
  let := tensorGrading_decomposition (S := s.sectionRing W.val) (s.sectionRingGrading W.val)
    (sectionModuleGrading ℳ W.val) (sectionModuleGrading 𝒩 W.val)
  let := tensorGrading_gradedSMul (S := s.sectionRing W.val) (s.sectionRingGrading W.val)
    (sectionModuleGrading ℳ W.val) (sectionModuleGrading 𝒩 W.val)
  refine (val_app_hom_apply_of_eq_comp_inv (moduleSheafTensorChartMap.eq_1 ℳ 𝒩 W)
    (op U₁) _).trans ?_
  refine congrArg _ ?_
  refine (congrArg _
    (Stacks.ProjectionFormula.restrictTensorIso_hom_app_toTensorSheafSection_tmul
      _ _ _ _ _ _)).trans ?_
  exact Stacks.ProjectionFormula.tensorSheafIsoMk_hom_app_toTensorSheafSection_tmul _ _ _ _ _

end Stacks.RelativeProj.Situation

end
