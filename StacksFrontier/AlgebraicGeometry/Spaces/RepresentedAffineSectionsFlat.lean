module

public import StacksFrontier.AlgebraicGeometry.Spaces.AffineQuasicoherentDerivedBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.FlatModuleEtaleChartTransport
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedQuasicoherentSelfChart
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedZariskiRestrictionBaseChange
public import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningStratification.AffineFlatness

/-!
# Flatness over the base of the sections over an affine étale chart

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `𝒢` a quasi-coherent `𝒪_X`-module flat
over `Y` (Stacks 05VV). For étale morphisms `a : U ⟶ X` and `b : V ⟶ Y` from affine schemes and
`f₀ : U ⟶ V` over `f`, the `Γ(U, 𝒪)`-module `Γ(U, a^*𝒢)` is flat over `Γ(V, 𝒪)`.

## Main definitions

* `AlgebraicGeometry.Space.representedAffineSectionsLinearEquiv`: the sections
  `(representedAffineSections U).obj N` are the global sections of the Zariski restriction of
  `N`, linearly over `Γ(U, 𝒪)`.

## Main results

* `AlgebraicGeometry.Space.flat_representedAffineSections_modulePullback_of_isFlatOver`

## Implementation notes

The two readings of the sections over the chart, `(representedAffineSections U).obj N` and
`Γ(U, N|_U)`, are compared once, for an arbitrary module `N`, by
`AlgebraicGeometry.Space.representedAffineSectionsLinearEquiv`, and the flatness statements only
transport along that equivalence. It is assembled from `Stacks.Modules.pushforwardHomTopEquiv`
and the sections functor applied to
`AlgebraicGeometry.Space.restrictToChartSelfChartIsoRestrictModule`, so its pieces meet the
statement only in spellings of one and the same module. An equivalence written out element by
element instead has to match the addition of `(representedAffineSections U).obj N` with that of
the sections of a different module with the same carrier. When the sections of `N` do not
reduce, as for the inverse image `a^*𝒢`, whose sections are those of the sealed sheafification in
which extension of scalars ends, the elaborator then unfolds both presentations through all
their restrictions of scalars before the two additions meet.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The sections over an affine represented algebraic space are the global sections of the
Zariski restriction.** For an `𝒪`-module `N` on the algebraic space represented by `U`, with `U`
affine, the `Γ(U, 𝒪)`-module `(representedAffineSections U).obj N` is linearly equivalent to the
global sections of `AlgebraicGeometry.Space.representedZariskiRestriction` of `N`: the sections
are read through `U ≅ Spec Γ(U, 𝒪)` by `Stacks.Modules.pushforwardHomTopEquiv`, and then across
`AlgebraicGeometry.Space.restrictToChartSelfChartIsoRestrictModule`. -/
def representedAffineSectionsLinearEquiv (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (N : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)) :
    (representedAffineSections B S hS U).obj N ≃ₗ[Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)]
      Γ(representedZariskiRestriction B S hS U (isAlgebraicSpace_yoneda B S hS U) N, ⊤) :=
  (Stacks.Modules.pushforwardHomTopEquiv (T := (BigFppfOver.toScheme B S hS).obj U)
      ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj N))).symm.trans
    ((Stacks.Cohomology.sectionsFunctor ((BigFppfOver.toScheme B S hS).obj U) ⊤).mapIso
      (restrictToChartSelfChartIsoRestrictModule B S hS U N).symm).toLinearEquiv

/-- **Sections over an affine étale chart of a module flat over the target are flat.** For a
quasi-coherent `𝒪_X`-module `𝒢` flat over `Y` along `f`, étale `a : U ⟶ X`, `b : V ⟶ Y` with
`U`, `V` affine and `f₀ : U ⟶ V` over `f`, the sections `Γ(U, a^*𝒢)` are a flat
`Γ(V, 𝒪)`-module.

Flatness over `Y` on the chart square is flatness of the global sections of the Zariski
restriction of `a^*𝒢`, and `AlgebraicGeometry.Space.representedAffineSectionsLinearEquiv`
carries it to the sections. -/
theorem flat_representedAffineSections_modulePullback_of_isFlatOver
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (G : Modules.{u, u} B S hS X.obj X.property)
    (hGq : G.IsQuasicoherentOnSite) (hG : IsFlatOver B S hS X.property f.hom G)
    {U V : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    (a : (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS) ⟶ X)
    (ha : IsEtale B S hS a.hom)
    (b : (⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ : AlgebraicSpaces B S hS) ⟶ Y)
    (hb : IsEtale B S hS b.hom) (f₀ : U ⟶ V) (hf₀ : representedSpaceMap B S hS f₀ ≫ b = a ≫ f) :
    Module.Flat Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)
      ((ModuleCat.restrictScalars.{u} (representedAffineCommRingCatHom B S hS f₀).hom).obj
        ((representedAffineSections B S hS U).obj ((modulePullback B S hS a).obj G))) := by
  let d : ChartDiagram B S hS X.obj Y.obj f.hom :=
    { U := etaleChartOfIsEtale B S hS a.hom ha
      V := etaleChartOfIsEtale B S hS b.hom hb
      g := f₀
      comm := (congrArg (fun k => k.hom) hf₀).symm }
  let P := (modulePullback B S hS a).obj G
  have h2 := (AlgebraicGeometry.isFlatOver_iff_of_moduleIso _
    (restrictToChartIsoRepresentedZariskiRestrictionPullback B S hS a.hom ha G hGq)).1
    (hG d : IsFlatOverOnChartDiagram B S hS X.property G d)
  have := isQuasicoherent_representedZariskiRestriction B S hS U P
    (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS a G hGq)
  have h3 := (AlgebraicGeometry.isFlatOver_iff_flat_sections
    ((BigFppfOver.toScheme B S hS).map f₀)
    (representedZariskiRestriction B S hS U (isAlgebraicSpace_yoneda B S hS U) P)).1 h2
  let : Module Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)
      Γ(representedZariskiRestriction B S hS U (isAlgebraicSpace_yoneda B S hS U) P, ⊤) :=
    Module.compHom _ ((BigFppfOver.toScheme B S hS).map f₀).appTop.hom
  let L := representedAffineSectionsLinearEquiv B S hS U P
  exact Module.Flat.of_semilinearEquiv (RingEquiv.refl _) L.toAddEquiv
    (fun r m => L.map_smul ((representedAffineCommRingCatHom B S hS f₀).hom r) m)

end AlgebraicGeometry.Space
