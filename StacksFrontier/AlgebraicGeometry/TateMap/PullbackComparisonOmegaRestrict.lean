module

public import StacksFrontier.AlgebraicGeometry.TateMap.PullbackComparisonOmega
public import StacksFrontier.AlgebraicGeometry.ConormalAlgebra.AffineGenerators

/-!
# The chart comparison of `b^* ω_{Y/X}` with `ω_{Y'/X'}` commutes with restriction

For a morphism `b/a : Y'/X' → Y/X` of the category of Stacks, Section 0FKB, the comparison
`AlgebraicGeometry.TateMap.omegaChartPullbackEquiv` of the sections of `b^* ω_{Y/X}` and of
`ω_{Y'/X'}` over a chart quadruple `(U, V, U', V')` commutes with restriction to a quadruple of
principal opens `(D(a), D(b), D(a'), D(b'))` inside it.

## Main results

* `AlgebraicGeometry.TateMap.omegaChartPullbackEquiv_restrict`: the statement above, and
  `AlgebraicGeometry.TateMap.omegaChartPullbackEquiv_restrict_of_eq` with the smaller quadruple
  given by equations.

## Implementation notes

Sections of `b^* ω_{Y/X}` over `V'` are generated over `Γ(V')` by the pullbacks of sections of
`ω_{Y/X}` over `V`, so it suffices to compare the two sides on those. There both sides are base
changes of the image of the section in `ω_{Γ(V)/Γ(U)}`, along the two paths around the square
of chart base changes from `(U, V)` to `(D(a'), D(b'))`, which agree by the composition law of
`Stacks.TateMap.omegaBaseChange`.

## References

* [Stacks Project, Section 0FKB](https://stacks.math.columbia.edu/tag/0FKB)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings
open Stacks.Discriminant Stacks.TateMap Stacks.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace AlgebraicGeometry.TateMap

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {f' : Y' ⟶ X'} (hf : IsQuasiFiniteSyntomic f)
  (hf' : IsQuasiFiniteSyntomic f') (sq : OpenBaseChangeSquare f f') [IsLocallyNoetherian X]
  [IsLocallyNoetherian X']

/-- **The chart comparison commutes with restriction to principal opens.** For a chart quadruple
`(U, V, U', V')` of the square and principal opens `D(a) ⊆ U`, `D(b) ⊆ V`, `D(a') ⊆ U'`,
`D(b') ⊆ V'` forming a chart quadruple again, the comparison over `D(b')` of the restriction of
a section of `b^* ω_{Y/X}` over `V'` is the restriction of its comparison over `V'`, for any chart
base change data and factorizations on the two quadruples. -/
theorem omegaChartPullbackEquiv_restrict (U : X.affineOpens) (V : Y.affineOpens)
    (U' : X'.affineOpens) (V' : Y'.affineOpens) (hVU : V.val ≤ f ⁻¹ᵁ U.val)
    (hU'U : U'.val ≤ sq.base ⁻¹ᵁ U.val) (hV'U' : V'.val ≤ f' ⁻¹ᵁ U'.val)
    (hV'V : V'.val ≤ sq.cover ⁻¹ᵁ V.val) (a : Γ(X, U.val)) (b : Γ(Y, V.val)) (a' : Γ(X', U'.val))
    (b' : Γ(Y', V'.val)) (hba : Y.basicOpen b ≤ f ⁻¹ᵁ X.basicOpen a)
    (ha'a : X'.basicOpen a' ≤ sq.base ⁻¹ᵁ X.basicOpen a)
    (hb'a' : Y'.basicOpen b' ≤ f' ⁻¹ᵁ X'.basicOpen a')
    (hb'b : Y'.basicOpen b' ≤ sq.cover ⁻¹ᵁ Y.basicOpen b) :
    let Ua : X.affineOpens := ⟨X.basicOpen a, U.property.basicOpen a⟩
    let Vb : Y.affineOpens := ⟨Y.basicOpen b, V.property.basicOpen b⟩
    let Ua' : X'.affineOpens := ⟨X'.basicOpen a', U'.property.basicOpen a'⟩
    let Vb' : Y'.affineOpens := ⟨Y'.basicOpen b', V'.property.basicOpen b'⟩
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    letI : Algebra Γ(X, U.val) Γ(X', U'.val) := (sq.base.appLE U.val U'.val hU'U).hom.toAlgebra
    letI : Algebra Γ(X', U'.val) Γ(Y', V'.val) := (f'.appLE U'.val V'.val hV'U').hom.toAlgebra
    letI : Algebra Γ(Y, V.val) Γ(Y', V'.val) := (sq.cover.appLE V.val V'.val hV'V).hom.toAlgebra
    letI : Algebra Γ(X, Ua.val) Γ(Y, Vb.val) := (f.appLE Ua.val Vb.val hba).hom.toAlgebra
    letI : Algebra Γ(X, Ua.val) Γ(X', Ua'.val) := (sq.base.appLE Ua.val Ua'.val ha'a).hom.toAlgebra
    letI : Algebra Γ(X', Ua'.val) Γ(Y', Vb'.val) := (f'.appLE Ua'.val Vb'.val hb'a').hom.toAlgebra
    letI : Algebra Γ(Y, Vb.val) Γ(Y', Vb'.val) := (sq.cover.appLE Vb.val Vb'.val hb'b).hom.toAlgebra
    ∀ (D : ChartBaseChange Γ(X, U.val) Γ(Y, V.val) Γ(X', U'.val) Γ(Y', V'.val))
      (D₀ : ChartBaseChange Γ(X, Ua.val) Γ(Y, Vb.val) Γ(X', Ua'.val) Γ(Y', Vb'.val))
      (F : FiniteOpenFactorization.{u, u, u} Γ(X, U.val) Γ(Y, V.val))
      (G : FiniteOpenFactorization.{u, u, u} Γ(X', U'.val) Γ(Y', V'.val))
      (F₀ : FiniteOpenFactorization.{u, u, u} Γ(X, Ua.val) Γ(Y, Vb.val))
      (G₀ : FiniteOpenFactorization.{u, u, u} Γ(X', Ua'.val) Γ(Y', Vb'.val))
      (s : Γ((Scheme.Modules.pullback sq.cover).obj (omega f hf), V'.val)),
      omegaChartPullbackEquiv hf hf' sq Ua Vb Ua' Vb' hba ha'a hb'a' hb'b D₀ F₀ G₀
          (((Scheme.Modules.pullback sq.cover).obj (omega f hf)).presheaf.map
            (homOfLE (Y'.basicOpen_le b')).op s) =
        (omega f' hf').presheaf.map (homOfLE (Y'.basicOpen_le b')).op
          (omegaChartPullbackEquiv hf hf' sq U V U' V' hVU hU'U hV'U' hV'V D F G s) := by
  intro Ua Vb Ua' Vb' D D₀ F G F₀ G₀ s
  let := isLocallyNoetherian_source f hf
  let := isLocallyNoetherian_source f' hf'
  let := hf.1
  let := hf'.1
  have : Flat f := AlgebraicGeometry.flat hf.2
  have : Flat f' := AlgebraicGeometry.flat hf'.2
  let : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  let : Algebra Γ(X, U.val) Γ(X', U'.val) := (sq.base.appLE U.val U'.val hU'U).hom.toAlgebra
  let : Algebra Γ(X', U'.val) Γ(Y', V'.val) := (f'.appLE U'.val V'.val hV'U').hom.toAlgebra
  let : Algebra Γ(Y, V.val) Γ(Y', V'.val) := (sq.cover.appLE V.val V'.val hV'V).hom.toAlgebra
  let : Algebra Γ(X, Ua.val) Γ(Y, Vb.val) := (f.appLE Ua.val Vb.val hba).hom.toAlgebra
  let : Algebra Γ(X, Ua.val) Γ(X', Ua'.val) := (sq.base.appLE Ua.val Ua'.val ha'a).hom.toAlgebra
  let : Algebra Γ(X', Ua'.val) Γ(Y', Vb'.val) := (f'.appLE Ua'.val Vb'.val hb'a').hom.toAlgebra
  let : Algebra Γ(Y, Vb.val) Γ(Y', Vb'.val) := (sq.cover.appLE Vb.val Vb'.val hb'b).hom.toAlgebra
  have : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
  have : IsNoetherianRing Γ(X', U'.val) := IsLocallyNoetherian.component_noetherian U'
  have : IsNoetherianRing Γ(X, Ua.val) := IsLocallyNoetherian.component_noetherian Ua
  have : IsNoetherianRing Γ(X', Ua'.val) := IsLocallyNoetherian.component_noetherian Ua'
  have : Module.Flat Γ(X, U.val) Γ(Y, V.val) :=
    RingHom.flat_algebraMap_iff.mp (f.flat_appLE U.property V.property hVU)
  have : Module.Flat Γ(X', U'.val) Γ(Y', V'.val) :=
    RingHom.flat_algebraMap_iff.mp (f'.flat_appLE U'.property V'.property hV'U')
  have : Module.Flat Γ(X, Ua.val) Γ(Y, Vb.val) :=
    RingHom.flat_algebraMap_iff.mp (f.flat_appLE Ua.property Vb.property hba)
  -- reduction to pulled-back sections
  have hkey : ∀ t : Γ(omega f hf, V.val),
      omegaChartPullbackEquiv hf hf' sq Ua Vb Ua' Vb' hba ha'a hb'a' hb'b D₀ F₀ G₀
          (((Scheme.Modules.pullback sq.cover).obj (omega f hf)).presheaf.map
            (homOfLE (Y'.basicOpen_le b')).op
            (Scheme.Modules.pullbackSection sq.cover (omega f hf) V.val V'.val hV'V t)) =
        (omega f' hf').presheaf.map (homOfLE (Y'.basicOpen_le b')).op
          (omegaChartPullbackEquiv hf hf' sq U V U' V' hVU hU'U hV'U' hV'V D F G
            (Scheme.Modules.pullbackSection sq.cover (omega f hf) V.val V'.val hV'V t)) := by
    intro t
    have h₁ : ((Scheme.Modules.pullback sq.cover).obj (omega f hf)).presheaf.map
        (homOfLE (Y'.basicOpen_le b')).op
          (Scheme.Modules.pullbackSection sq.cover (omega f hf) V.val V'.val hV'V t) =
        Scheme.Modules.pullbackSection sq.cover (omega f hf) Vb.val Vb'.val hb'b
          ((omega f hf).presheaf.map (homOfLE (Y.basicOpen_le b)).op t) :=
      (Stacks.Conormal.pullbackSection_restrict_target sq.cover (omega f hf) V.val V'.val
          Vb'.val hV'V
        (Y'.basicOpen_le b') t).trans
        (Stacks.Conormal.pullbackSection_restrict_source sq.cover (omega f hf) V.val Vb.val
          (Y.basicOpen_le b) Vb'.val hb'b t)
    apply ((omegaData f' hf').localEquiv Ua' Vb' hb'a' G₀).injective
    rw [h₁, omegaChartPullbackEquiv_pullbackSection]
    let DY := chartBaseChangeBasicOpen f U V hVU Ua.val Vb.val a b rfl rfl (X.basicOpen_le a)
      (Y.basicOpen_le b) hba
    let DY' := chartBaseChangeBasicOpen f' U' V' hV'U' Ua'.val Vb'.val a' b' rfl rfl
      (X'.basicOpen_le a') (Y'.basicOpen_le b') hb'a'
    have hY := localEquiv_restrict_eq_omegaBaseChange (omegaData f hf) U V hVU a b hba DY F F₀ t
    have hY' := localEquiv_restrict_eq_omegaBaseChange (omegaData f' hf') U' V' hV'U' a' b' hb'a'
      DY' G G₀ (omegaChartPullbackEquiv hf hf' sq U V U' V' hVU hU'U hV'U' hV'V D F G
        (Scheme.Modules.pullbackSection sq.cover (omega f hf) V.val V'.val hV'V t))
    have hD := omegaChartPullbackEquiv_pullbackSection hf hf' sq U V U' V' hVU hU'U hV'U' hV'V
      D F G t
    change omegaBaseChange D₀ F₀ G₀ (1 ⊗ₜ (omegaData f hf).localEquiv Ua Vb hba F₀
      (restrictₗ (omegaData f hf).sheaf (Y.basicOpen_le b) t)) = (omegaData f' hf').localEquiv
        Ua' Vb' hb'a' G₀ (restrictₗ (omegaData f' hf').sheaf (Y'.basicOpen_le b') _)
    rw [hY, hY', hD]
    -- the two paths around the square of chart base changes
    have hUa' : Ua'.val ≤ sq.base ⁻¹ᵁ U.val := ha'a.trans (sq.base.preimage_mono (X.basicOpen_le a))
    have hVb' : Vb'.val ≤ sq.cover ⁻¹ᵁ V.val := hb'b.trans (sq.cover.preimage_mono
        (Y.basicOpen_le b))
    let : Algebra Γ(X, U.val) Γ(X', Ua'.val) := (sq.base.appLE U.val Ua'.val hUa').hom.toAlgebra
    let : Algebra Γ(Y, V.val) Γ(Y', Vb'.val) := (sq.cover.appLE V.val Vb'.val hVb').hom.toAlgebra
    let : Algebra Γ(X, U.val) Γ(X, Ua.val) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom.toAlgebra
    let : Algebra Γ(Y, V.val) Γ(Y, Vb.val) :=
      (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom.toAlgebra
    let : Algebra Γ(X', U'.val) Γ(X', Ua'.val) :=
      (X'.presheaf.map (homOfLE (X'.basicOpen_le a')).op).hom.toAlgebra
    let : Algebra Γ(Y', V'.val) Γ(Y', Vb'.val) :=
      (Y'.presheaf.map (homOfLE (Y'.basicOpen_le b')).op).hom.toAlgebra
    have : IsScalarTower Γ(X, U.val) Γ(X, Ua.val) Γ(X',
        Ua'.val) := IsScalarTower.of_algebraMap_eq' (by
      change (sq.base.appLE U.val Ua'.val hUa').hom = (sq.base.appLE Ua.val Ua'.val ha'a).hom.comp
        (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom
      rw [← CommRingCat.hom_comp, Scheme.Hom.map_appLE])
    have : IsScalarTower Γ(Y, V.val) Γ(Y, Vb.val) Γ(Y',
        Vb'.val) := IsScalarTower.of_algebraMap_eq' (by
      change (sq.cover.appLE V.val Vb'.val hVb').hom = (sq.cover.appLE Vb.val Vb'.val hb'b).hom.comp
        (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom
      rw [← CommRingCat.hom_comp, Scheme.Hom.map_appLE])
    have : IsScalarTower Γ(X, U.val) Γ(X', U'.val) Γ(X',
        Ua'.val) := IsScalarTower.of_algebraMap_eq' (by
      change (sq.base.appLE U.val Ua'.val hUa').hom =
        (X'.presheaf.map (homOfLE (X'.basicOpen_le a')).op).hom.comp
          (sq.base.appLE U.val U'.val hU'U).hom
      rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_map])
    have : IsScalarTower Γ(Y, V.val) Γ(Y', V'.val) Γ(Y',
        Vb'.val) := IsScalarTower.of_algebraMap_eq' (by
      change (sq.cover.appLE V.val Vb'.val hVb').hom =
        (Y'.presheaf.map (homOfLE (Y'.basicOpen_le b')).op).hom.comp
          (sq.cover.appLE V.val V'.val hV'V).hom
      rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_map])
    let D₃ := D₀.comp DY
    have h₃ : omegaBaseChange D₃ F G₀ (1 ⊗ₜ (omegaData f hf).localEquiv U V hVU F t) =
        omegaBaseChange D₀ F₀ G₀ (1 ⊗ₜ omegaBaseChange DY F F₀
          (1 ⊗ₜ (omegaData f hf).localEquiv U V hVU F t)) := by
      rw [omegaBaseChange_comp DY D₀ D₃ F F₀ G₀]
      rfl
    have h₄ : omegaBaseChange D₃ F G₀ (1 ⊗ₜ (omegaData f hf).localEquiv U V hVU F t) =
        omegaBaseChange DY' G G₀ (1 ⊗ₜ omegaBaseChange D F G
          (1 ⊗ₜ (omegaData f hf).localEquiv U V hVU F t)) := by
      rw [omegaBaseChange_comp D DY' D₃ F G G₀]
      rfl
    exact h₃.symm.trans h₄
  -- sections of the pullback are combinations of pulled-back sections
  obtain ⟨z, rfl⟩ :=
    (pullbackSectionsTensorEquiv sq.cover (omega f hf) V V' hV'V).surjective s
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul y t =>
      have h1 : pullbackSectionsTensorEquiv sq.cover (omega f hf) V V' hV'V
          ((1 : Γ(Y', V'.val)) ⊗ₜ t) =
          Scheme.Modules.pullbackSection sq.cover (omega f hf) V.val V'.val hV'V t :=
        pullbackSectionsTensorEquiv_one_tmul sq.cover (omega f hf) V V' hV'V t
      rw [show y ⊗ₜ[Γ(Y, V.val)] t = y • ((1 : Γ(Y', V'.val)) ⊗ₜ t) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, h1]
      set p : Γ((Scheme.Modules.pullback sq.cover).obj (omega f hf), V'.val) :=
        Scheme.Modules.pullbackSection sq.cover (omega f hf) V.val V'.val hV'V t
      have e₁ := Scheme.Modules.map_smul ((Scheme.Modules.pullback sq.cover).obj (omega f hf))
        (homOfLE (Y'.basicOpen_le b')) y p
      have e₂ := (omegaChartPullbackEquiv hf hf' sq U V U' V' hVU hU'U hV'U' hV'V D F G).map_smul
        y p
      have e₃ := Scheme.Modules.map_smul (omega f' hf') (homOfLE (Y'.basicOpen_le b')) y
        (omegaChartPullbackEquiv hf hf' sq U V U' V' hVU hU'U hV'U' hV'V D F G p)
      calc _ = omegaChartPullbackEquiv hf hf' sq Ua Vb Ua' Vb' hba ha'a hb'a' hb'b D₀ F₀ G₀
            (Y'.presheaf.map (homOfLE (Y'.basicOpen_le b')).op y •
              ((Scheme.Modules.pullback sq.cover).obj (omega f hf)).presheaf.map
                (homOfLE (Y'.basicOpen_le b')).op p) := congrArg _ e₁
        _ = Y'.presheaf.map (homOfLE (Y'.basicOpen_le b')).op y •
            omegaChartPullbackEquiv hf hf' sq Ua Vb Ua' Vb' hba ha'a hb'a' hb'b D₀ F₀ G₀
              (((Scheme.Modules.pullback sq.cover).obj (omega f hf)).presheaf.map
                (homOfLE (Y'.basicOpen_le b')).op p) := map_smul _ _ _
        _ = Y'.presheaf.map (homOfLE (Y'.basicOpen_le b')).op y •
            (omega f' hf').presheaf.map (homOfLE (Y'.basicOpen_le b')).op
              (omegaChartPullbackEquiv hf hf' sq U V U' V' hVU hU'U hV'U' hV'V D F G p) := by
          rw [hkey t]
        _ = _ := e₃.symm
        _ = _ := congrArg _ e₂.symm

/-- **The chart comparison commutes with restriction to principal opens**, with the smaller chart
quadruple `(U₀, V₀, U'₀, V'₀)` given by equations `U₀ = D(a)`, `V₀ = D(b)`, `U'₀ = D(a')`,
`V'₀ = D(b')`. -/
theorem omegaChartPullbackEquiv_restrict_of_eq (U : X.affineOpens) (V : Y.affineOpens)
    (U' : X'.affineOpens) (V' : Y'.affineOpens) (hVU : V.val ≤ f ⁻¹ᵁ U.val)
    (hU'U : U'.val ≤ sq.base ⁻¹ᵁ U.val) (hV'U' : V'.val ≤ f' ⁻¹ᵁ U'.val)
    (hV'V : V'.val ≤ sq.cover ⁻¹ᵁ V.val) (U₀ : X.affineOpens) (V₀ : Y.affineOpens)
    (U'₀ : X'.affineOpens) (V'₀ : Y'.affineOpens) (hV₀U₀ : V₀.val ≤ f ⁻¹ᵁ U₀.val)
    (hU'₀U₀ : U'₀.val ≤ sq.base ⁻¹ᵁ U₀.val) (hV'₀U'₀ : V'₀.val ≤ f' ⁻¹ᵁ U'₀.val)
    (hV'₀V₀ : V'₀.val ≤
        sq.cover ⁻¹ᵁ V₀.val) (a : Γ(X, U.val)) (b : Γ(Y, V.val)) (a' : Γ(X', U'.val))
    (b' : Γ(Y', V'.val)) (ha : U₀.val = X.basicOpen a) (hb : V₀.val = Y.basicOpen b)
    (ha' : U'₀.val = X'.basicOpen a') (hb' : V'₀.val = Y'.basicOpen b') (hle : V'₀.val ≤ V'.val) :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    letI : Algebra Γ(X, U.val) Γ(X', U'.val) := (sq.base.appLE U.val U'.val hU'U).hom.toAlgebra
    letI : Algebra Γ(X', U'.val) Γ(Y', V'.val) := (f'.appLE U'.val V'.val hV'U').hom.toAlgebra
    letI : Algebra Γ(Y, V.val) Γ(Y', V'.val) := (sq.cover.appLE V.val V'.val hV'V).hom.toAlgebra
    letI : Algebra Γ(X, U₀.val) Γ(Y, V₀.val) := (f.appLE U₀.val V₀.val hV₀U₀).hom.toAlgebra
    letI : Algebra Γ(X, U₀.val) Γ(X',
        U'₀.val) := (sq.base.appLE U₀.val U'₀.val hU'₀U₀).hom.toAlgebra
    letI : Algebra Γ(X', U'₀.val) Γ(Y', V'₀.val) := (f'.appLE U'₀.val V'₀.val hV'₀U'₀).hom.toAlgebra
    letI : Algebra Γ(Y, V₀.val) Γ(Y',
        V'₀.val) := (sq.cover.appLE V₀.val V'₀.val hV'₀V₀).hom.toAlgebra
    ∀ (D : ChartBaseChange Γ(X, U.val) Γ(Y, V.val) Γ(X', U'.val) Γ(Y', V'.val))
      (D₀ : ChartBaseChange Γ(X, U₀.val) Γ(Y, V₀.val) Γ(X', U'₀.val) Γ(Y', V'₀.val))
      (F : FiniteOpenFactorization.{u, u, u} Γ(X, U.val) Γ(Y, V.val))
      (G : FiniteOpenFactorization.{u, u, u} Γ(X', U'.val) Γ(Y', V'.val))
      (F₀ : FiniteOpenFactorization.{u, u, u} Γ(X, U₀.val) Γ(Y, V₀.val))
      (G₀ : FiniteOpenFactorization.{u, u, u} Γ(X', U'₀.val) Γ(Y', V'₀.val))
      (s : Γ((Scheme.Modules.pullback sq.cover).obj (omega f hf), V'.val)),
      omegaChartPullbackEquiv hf hf' sq U₀ V₀ U'₀ V'₀ hV₀U₀ hU'₀U₀ hV'₀U'₀ hV'₀V₀ D₀ F₀ G₀
          (((Scheme.Modules.pullback sq.cover).obj (omega f hf)).presheaf.map
            (homOfLE hle).op s) =
        (omega f' hf').presheaf.map (homOfLE hle).op
          (omegaChartPullbackEquiv hf hf' sq U V U' V' hVU hU'U hV'U' hV'V D F G s) := by
  obtain ⟨U₀, hU₀⟩ := U₀
  obtain ⟨V₀, hV₀⟩ := V₀
  obtain ⟨U'₀, hU'₀⟩ := U'₀
  obtain ⟨V'₀, hV'₀⟩ := V'₀
  simp only at ha hb ha' hb'
  subst ha hb ha' hb'
  exact omegaChartPullbackEquiv_restrict hf hf' sq U V U' V' hVU hU'U hV'U' hV'V a b a' b'
    hV₀U₀ hU'₀U₀ hV'₀U'₀ hV'₀V₀

end AlgebraicGeometry.TateMap
