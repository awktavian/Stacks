module

public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.QuasicoherentDerivedEquivalenceCriterion
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPushforwardQuasicoherentSquare
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedCoheratorQuasiInverse
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeQuasicoherentSubobjectExtensionAffine
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiSeparatedCriteria
import StacksCore.Tactic.StacksAttribute

/-!
# The derived category of quasi-coherent modules: Stacks 09TG and 08H1

Let `X` be a quasi-compact and quasi-separated algebraic space over a scheme `S` contained in a
big fppf site `B`.

* **[Stacks, Tag 09TG], equivalence clause.**  If for every étale `j : V ⟶ W` with `W ⊆ X` a
  quasi-compact open and `V` affine the right derived functor `Φ` of
  `j_* : QCoh(𝒪_V) ⥤ QCoh(𝒪_W)` fits into the commutative square with `Rj_*` and the comparison
  functors (`AlgebraicGeometry.Space.ExistsAffineEtaleDerivedPushforwardSquare`), then the
  comparison functor `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` of Stacks 08F1 is an equivalence.
  The quasi-inverse clause is `AlgebraicGeometry.Space.derivedCoherator_isoInv`.
* **[Stacks, Tag 08H1].**  If `X` is quasi-compact with affine diagonal over `ℤ`, then `i_X` is an
  equivalence with quasi-inverse `RQ_X`.

## Main results

* `quasicoherentDerivedComparison_isEquivalence_of_affineEtaleDerivedPushforwardSquareCommutes`
  (in `AlgebraicGeometry.Space`) — Stacks 09TG, the equivalence.
* `AlgebraicGeometry.Space.affineEtaleDerivedPushforwardSquareCommutes_of_isAffineHom_diag` —
  the hypothesis of 09TG on a quasi-compact space with affine diagonal.
* `AlgebraicGeometry.Space.quasicoherentDerivedComparison_isEquivalence_of_isAffineHom_diag` —
  Stacks 08H1, the equivalence.
* `AlgebraicGeometry.Space.exists_equivalence_functor_eq_and_inverse_eq_derivedCoherator` —
  Stacks 08H1: an equivalence whose functor is `i_X` and whose inverse is `RQ_X` on
  `D_QCoh(𝒪_X)`, realised by
  `AlgebraicGeometry.Space.quasicoherentDerivedEquivalenceOfIsAffineHomDiag`.

## References

* [Stacks Project, Tag 09TG](https://stacks.math.columbia.edu/tag/09TG)
* [Stacks Project, Tag 08H1](https://stacks.math.columbia.edu/tag/08H1)
* [Stacks Project, Tag 08GB](https://stacks.math.columbia.edu/tag/08GB)
* [Stacks Project, Tag 08GY](https://stacks.math.columbia.edu/tag/08GY)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 073B](https://stacks.math.columbia.edu/tag/073B)
-/

attribute [local instance] AlgebraicGeometry.Space.abelian_quasicoherentSheaves_algebraicSpace
attribute [local instance]
  AlgebraicGeometry.Space.isClosedUnderCokernels_quasicoherentSheaves_algebraicSpace
attribute [local instance]
  AlgebraicGeometry.Space.isClosedUnderKernels_quasicoherentSheaves_algebraicSpace
attribute [local instance] AlgebraicGeometry.Space.modulePushforward_additive
attribute [local instance 10000] AlgebraicGeometry.Space.modules_abelian
attribute [local instance] AlgebraicGeometry.Space.quasicoherentPushforward_additive
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [-instance] Stacks.ModulesOnACategory.ChaoticComparison.sheafOfModules_hasDerivedCategory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))

/-! ### Stacks 09TG -/

section Criterion

/-- The direct image along an étale morphism from an affine algebraic space to a quasi-separated
one preserves quasi-coherence (Stacks 03M9). -/
theorem pushforwardPreservesQuasicoherence_of_isAffineSpace_of_isAbsolutelyQuasiSeparated
    {V : AlgebraicSpaces B S hS} (g : V ⟶ X) (hV : IsAffineSpace B S hS V.obj)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.obj) :
    PushforwardPreservesQuasicoherence B S hS g := fun M hM =>
  isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS g
    (isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.property hXqs hV.isQuasiCompactSpace g.hom)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ V.property
      (isAbsolutelyQuasiSeparated_of_isAffineSpace B S hS hZ hV) g.hom) M hM

/-- Let `X` be a quasi-compact and quasi-separated algebraic space over `S`.  Suppose that for
every étale morphism `j : V ⟶ W` with `W ⊆ X` a quasi-compact open and `V` affine, the right
derived functor `Φ` of `j_* : QCoh(𝒪_V) ⥤ QCoh(𝒪_W)` fits into the commutative square
`i_W ∘ Φ ≅ Rj_* ∘ i_V` (`AlgebraicGeometry.Space.ExistsAffineEtaleDerivedPushforwardSquare`).
Then the comparison functor `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` of Stacks 08F1 is an
equivalence. -/
@[stacks 09TG "equivalence clause"]
theorem quasicoherentDerivedComparison_isEquivalence_of_affineEtaleDerivedPushforwardSquareCommutes
    (hXqc : IsQuasiCompactSpace B S hS X.obj) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.obj)
    (h : ExistsAffineEtaleDerivedPushforwardSquare B S hS X.obj X.property) :
    (quasicoherentDerivedComparison B S hS X.obj X.property).IsEquivalence := by
  refine quasicoherentDerivedComparison_isEquivalence_of_forall_affineEtale B S hS X hZ
    hXqc hXqs fun V g hg hV => ?_
  have hpush := pushforwardPreservesQuasicoherence_of_isAffineSpace_of_isAbsolutelyQuasiSeparated
    B S hS X hZ g hV hXqs
  obtain ⟨Φ, βΦ, hΦ, Rj, βj, hRj, hsq⟩ := h X (𝟙 _)
    (isOpenImmersion_of_isIso B S hS _) hXqc V g hg hV hpush
  exact ⟨hpush, Rj, βj, hRj,
    (derivedPushforwardSquareCommutes_iff B S hS g hpush Φ βΦ hΦ Rj βj).1 hsq⟩

end Criterion

/-! ### Stacks 08H1 -/

section AffineDiagonal

/-- **The hypothesis of [Stacks, Tag 09TG] holds on a quasi-compact algebraic space with affine
diagonal over `ℤ`.** -/
theorem affineEtaleDerivedPushforwardSquareCommutes_of_isAffineHom_diag
    (hXqc : IsQuasiCompactSpace B S hS X.obj)
    (hXdiag : IsAffineHom B (⊤_ Scheme.{u}) hZ (diag (viewOverIntegers B S hS hZ X.obj))) :
    ExistsAffineEtaleDerivedPushforwardSquare B S hS X.obj X.property := by
  refine affineEtaleDerivedPushforwardSquareCommutes_of_kInjectives B S hS X.obj X.property
    fun W jW hjW hWqc V j _ hV _ => ?_
  have hW : IsQuasiCompactWithAffineDiagonal B S hS hZ W.obj :=
    IsQuasiCompactWithAffineDiagonal.of_openImmersion B S hS hZ X
      ⟨Over.mk (𝟙 X),
          by intro T φ hφ; simpa using hφ⟩ W.obj jW.hom ⟨hXqc, hXdiag⟩ W.property hjW hWqc
  exact ⟨derivedModulePushforwardTotal B S hS j, derivedModulePushforwardTotalUnit B S hS j,
    inferInstance, fun I hI => (pushforwardComputesDerived_iff_isIso B S hS j _ _ _).1
      (pushforwardComputesDerivedOnQuasicoherentKInjectives_of_isAffineSpace B S hS hZ V hV W hW
        j I hI)⟩

/-- On a quasi-compact algebraic space with affine diagonal over `ℤ` the comparison functor
`i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` of Stacks 08F1 is an equivalence. -/
@[stacks 08H1 "equivalence"]
theorem quasicoherentDerivedComparison_isEquivalence_of_isAffineHom_diag
    (hXqc : IsQuasiCompactSpace B S hS X.obj)
    (hXdiag : IsAffineHom B (⊤_ Scheme.{u}) hZ (diag (viewOverIntegers B S hS hZ X.obj))) :
    (quasicoherentDerivedComparison B S hS X.obj X.property).IsEquivalence :=
  quasicoherentDerivedComparison_isEquivalence_of_affineEtaleDerivedPushforwardSquareCommutes
    B S hS X hZ hXqc
    (isAbsolutelyQuasiSeparated_of_isQuasiCompactWithAffineDiagonal B S hS hZ X ⟨hXqc, hXdiag⟩)
    (affineEtaleDerivedPushforwardSquareCommutes_of_isAffineHom_diag B S hS X hZ hXqc hXdiag)

/-- The equivalence of Stacks 08H1: its functor is the comparison functor `i_X`
(`AlgebraicGeometry.Space.quasicoherentDerivedEquivalenceOfIsAffineHomDiag_functor`) and its
inverse is `RQ_X` on `D_QCoh(𝒪_X)`
(`AlgebraicGeometry.Space.quasicoherentDerivedEquivalenceOfIsAffineHomDiag_inverse`). -/
def quasicoherentDerivedEquivalenceOfIsAffineHomDiag
    (hXqc : IsQuasiCompactSpace B S hS X.obj)
    (hXdiag : IsAffineHom B (⊤_ Scheme.{u}) hZ (diag (viewOverIntegers B S hS hZ X.obj)))
    (CF : Modules.{u, u} B S hS X.obj X.property ⥤ QuasicoherentSheaves.{u, u} B S hS X.obj
        X.property)
    (adjF : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.obj X.property).O))).ι ⊣ CF)
    [CF.Additive]
    (RQ : DerivedCategory (Modules.{u, u} B S hS X.obj X.property) ⥤
      DerivedCategory (QuasicoherentSheaves.{u, u} B S hS X.obj X.property))
    (RQUnit : CF.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS X.obj X.property) ⟶
      DerivedCategory.Q (C := Modules.{u, u} B S hS X.obj X.property) ⋙ RQ)
    [RQ.IsRightDerivedFunctor RQUnit
      (HomologicalComplex.quasiIso (Modules.{u, u} B S hS X.obj X.property) (ComplexShape.up ℤ))] :
    DerivedCategory (QuasicoherentSheaves.{u, u} B S hS X.obj X.property) ≌
      QuasicoherentDerivedCategory.{u, u} B S hS X.obj X.property :=
  have := quasicoherentDerivedComparison_isEquivalence_of_isAffineHom_diag B S hS X hZ hXqc
    hXdiag
  (quasicoherentDerivedComparison B S hS X.obj X.property).asEquivalence.changeInverse
    (derivedCoherator_isoInv B S hS X.obj X.property CF adjF RQ RQUnit).symm

/-- The functor of the equivalence of Stacks 08H1 is the comparison functor `i_X`. -/
lemma quasicoherentDerivedEquivalenceOfIsAffineHomDiag_functor
    (hXqc : IsQuasiCompactSpace B S hS X.obj)
    (hXdiag : IsAffineHom B (⊤_ Scheme.{u}) hZ (diag (viewOverIntegers B S hS hZ X.obj)))
    (CF : Modules.{u, u} B S hS X.obj X.property ⥤ QuasicoherentSheaves.{u, u} B S hS X.obj
        X.property)
    (adjF : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.obj X.property).O))).ι ⊣ CF)
    [CF.Additive]
    (RQ : DerivedCategory (Modules.{u, u} B S hS X.obj X.property) ⥤
      DerivedCategory (QuasicoherentSheaves.{u, u} B S hS X.obj X.property))
    (RQUnit : CF.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS X.obj X.property) ⟶
      DerivedCategory.Q (C := Modules.{u, u} B S hS X.obj X.property) ⋙ RQ)
    [RQ.IsRightDerivedFunctor RQUnit
      (HomologicalComplex.quasiIso (Modules.{u, u} B S hS X.obj X.property) (ComplexShape.up ℤ))] :
    (quasicoherentDerivedEquivalenceOfIsAffineHomDiag B S hS X hZ hXqc hXdiag CF adjF RQ
      RQUnit).functor = quasicoherentDerivedComparison B S hS X.obj X.property :=
  rfl

/-- The inverse of the equivalence of Stacks 08H1 is `RQ_X` on `D_QCoh(𝒪_X)`. -/
lemma quasicoherentDerivedEquivalenceOfIsAffineHomDiag_inverse
    (hXqc : IsQuasiCompactSpace B S hS X.obj)
    (hXdiag : IsAffineHom B (⊤_ Scheme.{u}) hZ (diag (viewOverIntegers B S hS hZ X.obj)))
    (CF : Modules.{u, u} B S hS X.obj X.property ⥤ QuasicoherentSheaves.{u, u} B S hS X.obj
        X.property)
    (adjF : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.obj X.property).O))).ι ⊣ CF)
    [CF.Additive]
    (RQ : DerivedCategory (Modules.{u, u} B S hS X.obj X.property) ⥤
      DerivedCategory (QuasicoherentSheaves.{u, u} B S hS X.obj X.property))
    (RQUnit : CF.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS X.obj X.property) ⟶
      DerivedCategory.Q (C := Modules.{u, u} B S hS X.obj X.property) ⋙ RQ)
    [RQ.IsRightDerivedFunctor RQUnit
      (HomologicalComplex.quasiIso (Modules.{u, u} B S hS X.obj X.property) (ComplexShape.up ℤ))] :
    (quasicoherentDerivedEquivalenceOfIsAffineHomDiag B S hS X hZ hXqc hXdiag CF adjF RQ
      RQUnit).inverse =
      (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          ((Stacks.SheafOfModules.Tensor.ringSheaf
              (smallEtaleRingedSite B S hS X.obj X.property).O)))).ι ⋙
        RQ :=
  rfl

/-- Let `X` be a quasi-compact algebraic space with affine diagonal over `ℤ`, `C_X` a coherator
of `X` and `RQ_X` a total right derived functor of it.  Then the comparison functor
`i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` of Stacks 08F1 is an equivalence with quasi-inverse `RQ_X`
restricted to `D_QCoh(𝒪_X)`: there is an equivalence whose functor is `i_X` and whose inverse is
`J ⋙ RQ_X`, for `J : D_QCoh(𝒪_X) ⥤ D(𝒪_X)` the inclusion. -/
@[stacks 08H1 "equivalence with quasi-inverse RQ_X"]
theorem exists_equivalence_functor_eq_and_inverse_eq_derivedCoherator
    (hXqc : IsQuasiCompactSpace B S hS X.obj)
    (hXdiag : IsAffineHom B (⊤_ Scheme.{u}) hZ (diag (viewOverIntegers B S hS hZ X.obj)))
    (CF : Modules.{u, u} B S hS X.obj X.property ⥤ QuasicoherentSheaves.{u, u} B S hS X.obj
        X.property)
    (adjF : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.obj X.property).O))).ι ⊣ CF)
    [CF.Additive]
    (RQ : DerivedCategory (Modules.{u, u} B S hS X.obj X.property) ⥤
      DerivedCategory (QuasicoherentSheaves.{u, u} B S hS X.obj X.property))
    (RQUnit : CF.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS X.obj X.property) ⟶
      DerivedCategory.Q (C := Modules.{u, u} B S hS X.obj X.property) ⋙ RQ)
    [RQ.IsRightDerivedFunctor RQUnit
      (HomologicalComplex.quasiIso (Modules.{u, u} B S hS X.obj X.property) (ComplexShape.up ℤ))] :
    ∃ e : DerivedCategory (QuasicoherentSheaves.{u, u} B S hS X.obj X.property) ≌
        QuasicoherentDerivedCategory.{u, u} B S hS X.obj X.property,
      e.functor = quasicoherentDerivedComparison B S hS X.obj X.property ∧
        e.inverse =
          (DerivedCategoryB.derivedCategoryB
            (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
              ((Stacks.SheafOfModules.Tensor.ringSheaf
                (smallEtaleRingedSite B S hS X.obj X.property).O)))).ι ⋙ RQ :=
  ⟨quasicoherentDerivedEquivalenceOfIsAffineHomDiag B S hS X hZ hXqc hXdiag CF adjF RQ RQUnit,
    quasicoherentDerivedEquivalenceOfIsAffineHomDiag_functor B S hS X hZ hXqc hXdiag CF adjF RQ
      RQUnit,
    quasicoherentDerivedEquivalenceOfIsAffineHomDiag_inverse B S hS X hZ hXqc hXdiag CF adjF RQ
      RQUnit⟩

end AffineDiagonal

end AlgebraicGeometry.Space

end
