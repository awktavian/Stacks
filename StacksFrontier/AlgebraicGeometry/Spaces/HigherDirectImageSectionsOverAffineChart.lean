module

public import StacksFrontier.AlgebraicGeometry.Spaces.AffineBaseHigherDirectImageAcyclic
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineBasePushforwardInjectiveAcyclic
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineEtaleSite
public import StacksFrontier.AlgebraicGeometry.Spaces.MapDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiSeparatedCriteria
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedEtaleLocal
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentPushforwardReduction
import StacksCore.Tactic.StacksAttribute

/-!
# Stacks 08EX at an affine étale chart of the target

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces over a
scheme `S` contained in a big fppf site `B`, let `F` be a quasi-coherent `𝒪_X`-module and let
`V` be an **affine** étale chart of `Y`.  Stacks 08EX asserts

`H^q(V ×_Y X, F) = H^0(V, R^q f_*F)`

in every degree.  This file proves it at exactly those data, with nothing left over.

The isomorphism is `AlgebraicGeometry.Space.cohomologyChartIsoSectionsHigherDirectImage` with its
two named inputs supplied: `h072Z` (Stacks 072Z through part (3) of Stacks 0731) by
`AlgebraicGeometry.Space.acyclicPushforwardOfInjective_of_isAffineSpace`, and `hcoh` (Stacks 0720
together with Stacks 01XB on the small étale site) by
`AlgebraicGeometry.Space.acyclicHigherDirectImages_of_isAffineSpace_of_affineTarget`, both at the
base change `f' : V ×_Y X ⟶ V`, whose target is the affine algebraic space represented by `V`.
The `@[stacks 08EX]` attribute therefore sits here.

## Main results

* `AlgebraicGeometry.Space.isAffineSpace_chartBaseChangeTarget`: the algebraic space represented
  by an affine étale chart is an affine algebraic space.
* `AlgebraicGeometry.Space.cohomologyAffineChartIsoSectionsHigherDirectImage`: **Stacks 08EX**,
  at the source's own data and with no input left open.

## Implementation notes

*No restriction on the degree.*  The source states 08EX for `q ∈ ℤ`; the degree below runs over
`ℕ` in the injective-resolution convention `CategoryTheory.Functor.rightDerived`, in which the
negative degrees are zero on both sides.

## References

* [Stacks Project, Lemma 50.6.3 (Tag 08EX)](https://stacks.math.columbia.edu/tag/08EX)
* [Stacks Project, Tag 0720](https://stacks.math.columbia.edu/tag/0720)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 072Z](https://stacks.math.columbia.edu/tag/072Z)
* [Stacks Project, Tag 0731](https://stacks.math.columbia.edu/tag/0731)
* [Stacks Project, Tag 03HF](https://stacks.math.columbia.edu/tag/03HF)
* [Stacks Project, Tag 03KL](https://stacks.math.columbia.edu/tag/03KL)
-/

attribute [local instance] AlgebraicGeometry.Space.modulePushforward_additive
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Stacks.Cohomology.SiteModules

noncomputable section

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- **The algebraic space represented by an affine étale chart is affine.** -/
theorem isAffineSpace_chartBaseChangeTarget (V : SmallEtale B S hS Y.obj)
    (hV : IsAffineChart B S hS Y.obj V) :
    IsAffineSpace B S hS (chartBaseChangeTarget B S hS V).obj :=
  isAffineSpace_yoneda B S hS ((SmallEtale.toOver B S hS Y.obj).obj V) hV

/-- **Stacks 08EX.** Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of
algebraic spaces over `S`, let `F` be a quasi-coherent `𝒪_X`-module and let `V` be an affine
étale chart of `Y`.  Then the cohomology of `F` over `U = V ×_Y X` agrees with the module of
sections over `V` of the degree-`q` higher direct image `R^q f_*F`, in every degree:

`H^q(V ×_Y X, F) = H^0(V, R^q f_*F)`. -/
@[stacks 08EX "the complete statement at the source's own data, with no extra hypothesis: f
quasi-compact and quasi-separated, F quasi-coherent, V an affine object of Y_etale. The three
inputs of the source's proof (03F3(1) for the etale inclusion, 072Z via 0731(3), and 0720 with
01XB on the small etale site) are theorems of the library, applied here. The cohomology over
V times_Y X is read as the right derived functor of the composite Gamma(V, f'_* -), as in the
library's form of Stacks 0D2U. The degree q ranges over the natural numbers, which loses
nothing: in the right-derived-functor convention both sides vanish in negative degrees. This is
the sole registration of 08EX"]
def cohomologyAffineChartIsoSectionsHigherDirectImage (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (F : Modules.{u, u} B S hS X.obj X.property) (hF : F.IsQuasicoherentOnSite)
    (V : SmallEtale B S hS Y.obj) (hV : IsAffineChart B S hS Y.obj V) (q : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.obj X.property
    have := hasInjectiveResolutions_modules B S hS (chartBaseChangeSpace B S hS f V).obj
      (chartBaseChangeSpace B S hS f V).property
    have := enoughInjectives_modules B S hS (chartBaseChangeTarget B S hS V).obj
      (chartBaseChangeTarget B S hS V).property
    ((modulePushforward B S hS (chartBaseChangeProjection B S hS f V) ⋙
            globalSectionsFunctor.{u + 1, u, u, u}
              ((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
                (chartBaseChangeTarget B S hS V).obj
                (chartBaseChangeTarget B S hS V).property).O))).rightDerived q).obj
        ((chartBaseChangeModulePullback B S hS f V).obj F) ≅
      (globalSectionsFunctor.{u + 1, u, u, u}
          ((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
            (chartBaseChangeTarget B S hS V).obj
            (chartBaseChangeTarget B S hS V).property).O))).obj
        ((etaleModulePullback B S hS (chartToSpace B S hS Y V)
            (isEtale_chartToSpace B S hS Y V)).obj
          (((modulePushforward B S hS f).rightDerived q).obj F)) :=
  haveI : ((chartBaseChangeModulePullback B S hS f V).obj F).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_etaleModulePullback B S hS (chartBaseChangeInclusion B S hS f V)
      (isEtale_chartBaseChangeInclusion B S hS f V) F hF
  cohomologyChartIsoSectionsHigherDirectImage B S hS f F V q
    (preservesInjectiveObjects_etaleModulePullback B S hS
      (chartBaseChangeInclusion B S hS f V) (isEtale_chartBaseChangeInclusion B S hS f V))
    (acyclicPushforwardOfInjective_of_isAffineSpace B S hS
      (chartBaseChangeProjection B S hS f V)
      (isAffineSpace_chartBaseChangeTarget B S hS V hV))
    (acyclicHigherDirectImages_of_isAffineSpace_of_affineTarget B S hS
      (chartBaseChangeProjection B S hS f V)
      (isAffineSpace_chartBaseChangeTarget B S hS V hV)
      (isQuasiCompact_chartBaseChangeProjection B S hS f V hfqc)
      (isQuasiSeparated_chartBaseChangeProjection B S hS f V hfqs)
      ((chartBaseChangeModulePullback B S hS f V).obj F))

end AlgebraicGeometry.Space

end

end
