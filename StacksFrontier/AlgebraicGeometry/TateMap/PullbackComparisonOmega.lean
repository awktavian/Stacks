module

public import StacksFrontier.AlgebraicGeometry.TateMap.BaseChangeChartsPrescribed
public import StacksFrontier.AlgebraicGeometry.TateMap.Objects
public import StacksFrontier.AlgebraicGeometry.TateMap.DualizingRestriction
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine
public import StacksFrontier.RingTheory.TateMap.DualizingBaseChange
public import StacksFrontier.AlgebraicGeometry.TateMap.PullbackCharts

/-!
# The pullback comparison of the relative dualizing module

For a morphism `b/a : Y'/X' → Y/X` of the category of Stacks, Section 0FKB, the canonical
isomorphism `b^* ω_{Y/X} ≅ ω_{Y'/X'}` is the one which, on compatible affine charts on which the
square is a chart base change `D`, is the base-change isomorphism `B' ⊗_B ω_{B/A} ≅ ω_{B'/A'}` of
Tag 0BVB.

## Main definitions

* `AlgebraicGeometry.TateMap.omegaChartPullbackEquiv`: on one chart quadruple, the identification
  of the sections of `b^* ω_{Y/X}` with those of `ω_{Y'/X'}` through the base change of the
  affine dualizing modules.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings
open Stacks.Discriminant Stacks.TateMap

universe u

namespace AlgebraicGeometry.TateMap

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {f' : Y' ⟶ X'} (hf : IsQuasiFiniteSyntomic f)
  (hf' : IsQuasiFiniteSyntomic f') (sq : OpenBaseChangeSquare f f') [IsLocallyNoetherian X]
  [IsLocallyNoetherian X']

/-- The relative dualizing module `ω_{Y/X}` of a quasi-finite syntomic morphism `f : Y → X` with
`X` locally Noetherian is quasi-coherent. -/
instance omega_isQuasicoherent : (omega f hf).IsQuasicoherent :=
  letI := isLocallyNoetherian_source f hf
  letI := hf.1
  (omegaData f hf).isQuasicoherent

section Chart

variable (U : X.affineOpens) (V : Y.affineOpens) (U' : X'.affineOpens) (V' : Y'.affineOpens)
  (hVU : V.val ≤ f ⁻¹ᵁ U.val) (hU'U : U'.val ≤ sq.base ⁻¹ᵁ U.val) (hV'U' : V'.val ≤ f' ⁻¹ᵁ U'.val)
  (hV'V : V'.val ≤ sq.cover ⁻¹ᵁ V.val)

/-- **The comparison on one chart quadruple.** On affine opens `U ⊆ X`, `V ⊆ Y`, `U' ⊆ X'`,
`V' ⊆ Y'` compatible with the four maps and a chart base change `D` between their coordinate
rings, the sections of `b^* ω_{Y/X}` over `V'` are identified with those of `ω_{Y'/X'}`: the
sections of the pullback are `Γ(V') ⊗_{Γ(V)} Γ(ω, V)`, and the base change of the affine
dualizing modules carries this to `ω_{Γ(V')/Γ(U')}`. -/
def omegaChartPullbackEquiv :
    letI := isLocallyNoetherian_source f hf
    letI := isLocallyNoetherian_source f' hf'
    letI := hf.1
    letI := hf'.1
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    letI : Algebra Γ(X, U.val) Γ(X', U'.val) := (sq.base.appLE U.val U'.val hU'U).hom.toAlgebra
    letI : Algebra Γ(X', U'.val) Γ(Y', V'.val) := (f'.appLE U'.val V'.val hV'U').hom.toAlgebra
    letI : Algebra Γ(Y, V.val) Γ(Y', V'.val) := (sq.cover.appLE V.val V'.val hV'V).hom.toAlgebra
    haveI : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
    haveI : IsNoetherianRing Γ(X', U'.val) := IsLocallyNoetherian.component_noetherian U'
    haveI : Flat f := AlgebraicGeometry.flat hf.2
    haveI : Module.Flat Γ(X, U.val) Γ(Y, V.val) :=
      RingHom.flat_algebraMap_iff.mp (f.flat_appLE U.property V.property hVU)
    ChartBaseChange Γ(X, U.val) Γ(Y, V.val) Γ(X', U'.val) Γ(Y', V'.val) →
      FiniteOpenFactorization.{u, u, u} Γ(X, U.val) Γ(Y, V.val) →
      FiniteOpenFactorization.{u, u, u} Γ(X', U'.val) Γ(Y', V'.val) →
      Γ((Scheme.Modules.pullback sq.cover).obj (omega f hf), V'.val) ≃ₗ[Γ(Y', V'.val)]
        Γ(omega f' hf', V'.val) := fun D F G ↦
  letI := isLocallyNoetherian_source f hf
  letI := isLocallyNoetherian_source f' hf'
  letI := hf.1
  letI := hf'.1
  letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  letI : Algebra Γ(X, U.val) Γ(X', U'.val) := (sq.base.appLE U.val U'.val hU'U).hom.toAlgebra
  letI : Algebra Γ(X', U'.val) Γ(Y', V'.val) := (f'.appLE U'.val V'.val hV'U').hom.toAlgebra
  letI : Algebra Γ(Y, V.val) Γ(Y', V'.val) := (sq.cover.appLE V.val V'.val hV'V).hom.toAlgebra
  haveI : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
  haveI : IsNoetherianRing Γ(X', U'.val) := IsLocallyNoetherian.component_noetherian U'
  haveI : Flat f := AlgebraicGeometry.flat hf.2
  haveI : Module.Flat Γ(X, U.val) Γ(Y, V.val) :=
    RingHom.flat_algebraMap_iff.mp (f.flat_appLE U.property V.property hVU)
  (pullbackSectionsTensorEquiv sq.cover (omega f hf) V V' hV'V).symm
    ≪≫ₗ ((omegaData f hf).localEquiv U V hVU F).baseChange Γ(Y, V.val) Γ(Y', V'.val) _ _
    ≪≫ₗ omegaBaseChange D F G ≪≫ₗ ((omegaData f' hf').localEquiv U' V' hV'U' G).symm

/-- **The comparison on a chart quadruple, on pulled-back sections.** The comparison carries the
pullback of a section `t` of `ω_{Y/X}` over `V` to the section of `ω_{Y'/X'}` whose affine
dualizing module image is the base change of that of `t`. -/
theorem omegaChartPullbackEquiv_pullbackSection :
    letI := isLocallyNoetherian_source f hf
    letI := isLocallyNoetherian_source f' hf'
    letI := hf.1
    letI := hf'.1
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    letI : Algebra Γ(X, U.val) Γ(X', U'.val) := (sq.base.appLE U.val U'.val hU'U).hom.toAlgebra
    letI : Algebra Γ(X', U'.val) Γ(Y', V'.val) := (f'.appLE U'.val V'.val hV'U').hom.toAlgebra
    letI : Algebra Γ(Y, V.val) Γ(Y', V'.val) := (sq.cover.appLE V.val V'.val hV'V).hom.toAlgebra
    haveI : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
    haveI : IsNoetherianRing Γ(X', U'.val) := IsLocallyNoetherian.component_noetherian U'
    haveI : Flat f := AlgebraicGeometry.flat hf.2
    haveI : Module.Flat Γ(X, U.val) Γ(Y, V.val) :=
      RingHom.flat_algebraMap_iff.mp (f.flat_appLE U.property V.property hVU)
    ∀ (D : ChartBaseChange Γ(X, U.val) Γ(Y, V.val) Γ(X', U'.val) Γ(Y', V'.val))
      (F : FiniteOpenFactorization.{u, u, u} Γ(X, U.val) Γ(Y, V.val))
      (G : FiniteOpenFactorization.{u, u, u} Γ(X', U'.val)
          Γ(Y', V'.val)) (t : Γ(omega f hf, V.val)),
      (omegaData f' hf').localEquiv U' V' hV'U' G
          (omegaChartPullbackEquiv hf hf' sq U V U' V' hVU hU'U hV'U' hV'V D F G
            (Scheme.Modules.pullbackSection sq.cover (omega f hf) V.val V'.val hV'V t)) =
        omegaBaseChange D F G (1 ⊗ₜ (omegaData f hf).localEquiv U V hVU F t) := by
  intro D F G t
  let := isLocallyNoetherian_source f hf
  let := isLocallyNoetherian_source f' hf'
  let := hf.1
  let := hf'.1
  let : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  let : Algebra Γ(X, U.val) Γ(X', U'.val) := (sq.base.appLE U.val U'.val hU'U).hom.toAlgebra
  let : Algebra Γ(X', U'.val) Γ(Y', V'.val) := (f'.appLE U'.val V'.val hV'U').hom.toAlgebra
  let : Algebra Γ(Y, V.val) Γ(Y', V'.val) := (sq.cover.appLE V.val V'.val hV'V).hom.toAlgebra
  have : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
  have : IsNoetherianRing Γ(X', U'.val) := IsLocallyNoetherian.component_noetherian U'
  have : Flat f := AlgebraicGeometry.flat hf.2
  have : Module.Flat Γ(X, U.val) Γ(Y, V.val) :=
    RingHom.flat_algebraMap_iff.mp (f.flat_appLE U.property V.property hVU)
  change (omegaData f' hf').localEquiv U' V' hV'U' G (((omegaData f' hf').localEquiv U' V' hV'U'
    G).symm (omegaBaseChange D F G (LinearEquiv.baseChange Γ(Y, V.val) Γ(Y', V'.val) _ _
      ((omegaData f hf).localEquiv U V hVU F)
        ((pullbackSectionsTensorEquiv sq.cover (omega f hf) V V' hV'V).symm
          (Scheme.Modules.pullbackSection sq.cover (omega f hf) V.val V'.val hV'V t))))) = _
  have h1 : (pullbackSectionsTensorEquiv sq.cover (omega f hf) V V' hV'V).symm
      (Scheme.Modules.pullbackSection sq.cover (omega f hf) V.val V'.val hV'V t) =
      (1 : Γ(Y', V'.val)) ⊗ₜ t :=
    (LinearEquiv.symm_apply_eq _).mpr
      (pullbackSectionsTensorEquiv_one_tmul sq.cover (omega f hf) V V' hV'V t).symm
  rw [LinearEquiv.apply_symm_apply, h1, LinearEquiv.baseChange_tmul]

end Chart

end AlgebraicGeometry.TateMap
