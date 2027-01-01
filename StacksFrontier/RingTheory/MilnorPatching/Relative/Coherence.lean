module

public import StacksFrontier.RingTheory.MilnorPatching.Relative.GluingFacts

/-!
# Modules over a base change of a ring fibre product — coherence of the restriction square

Chunk of `StacksFrontier.RingTheory.MilnorPatching.Relative`: the pure-tensor law for the
gluing isomorphism of the relative comparison functor, and the coherence of the restriction
functor square with the extension-of-scalars comparisons (the natural isomorphism
`restrictionSquareIso` and its pure-tensor laws).

## References

* [Stacks Project, Tag 08KK](https://stacks.math.columbia.edu/tag/08KK)
-/

section

open CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings TensorProduct

universe uA uA' uB uD' v uR uS uT uU w

namespace MilnorPatching
open ModuleGlueing
@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option profiler true

variable {A : Type uA} {A' : Type uA'} {B : Type uB} {D' : Type uD'}
    [CommRing A] [CommRing A'] [CommRing B] [CommRing D']
variable {toBase : B →+* A} {surjection : A' →+* A} {I : Ideal A'}

private lemma comp_chain_eq_of_apply
    {A : Type uA} [CommRing A]
    {X₀ X₁ X₂ X₃ X₄ X₅ : ModuleCat.{w} A}
    (φ₁ : X₀ ⟶ X₁) (φ₂ : X₁ ⟶ X₂) (φ₃ : X₂ ⟶ X₃) (φ₄ : X₃ ⟶ X₄)
    (ψ₁ : X₀ ⟶ X₅) (ψ₂ : X₅ ⟶ X₄)
    (x₀ : X₀) (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) (x₄ : X₄) (x₅ : X₅)
    (h₁ : φ₁ x₀ = x₁) (h₂ : φ₂ x₁ = x₂) (h₃ : φ₃ x₂ = x₃) (h₄ : φ₄ x₃ = x₄)
    (k₁ : ψ₁ x₀ = x₅) (k₂ : ψ₂ x₅ = x₄) :
    (φ₁ ≫ (φ₂ ≫ φ₃ ≫ φ₄)) x₀ = (ψ₁ ≫ ψ₂) x₀ := by
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, h₁, h₂, h₃, h₄, k₁, k₂]

private lemma restrictScalars_map_apply
    {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] (f : R →+* S)
    {M N : ModuleCat.{w} S} (φ : M ⟶ N) (x : M) :
    ((ModuleCat.restrictScalars f).map φ) x = φ x := rfl

private lemma extensionOfScalarsToPullback_iso_one_tmul_of_eq.{v', uR', uS', uT', uU'}
    {R : Type uR'} {S : Type uS'} {T : Type uT'} {U : Type uU'}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    {f : R →+* S} {g : R →+* T} {h : S →+* U} {i : T →+* U}
    (comm : h.comp f = i.comp g)
    (F : ModuleCat.{max v' uS' uT' uU'} R ⥤
      CategoricalPullback
        (ModuleCat.extendScalars.{_, _, max v' uS' uT' uU'} h)
        (ModuleCat.extendScalars.{_, _, max v' uS' uT' uU'} i))
    (hF : F = extensionOfScalarsToPullback.{v'} f g h i comm)
    (M : ModuleCat.{max v' uS' uT' uU'} R) (m : M)
    (x : (ModuleCat.extendScalars.{_, _, max v' uS' uT' uU'} h).obj (F.obj M).fst)
    (y : (ModuleCat.extendScalars.{_, _, max v' uS' uT' uU'} i).obj (F.obj M).snd)
    (hx : HEq x ((1 : U) ⊗ₜ[S,h] ((1 : S) ⊗ₜ[R,f] m)))
    (hy : HEq y ((1 : U) ⊗ₜ[T,i] ((1 : T) ⊗ₜ[R,g] m))) :
    (F.obj M).iso.hom x = y := by
  subst hF
  cases hx
  cases hy
  exact extension_iso_one_tmul.{_, _, _, _, v'} f g h i comm M m

private lemma eq_of_heq_extension_iso_one_tmul.{v', uR', uS', uT', uU'}
    {R : Type uR'} {S : Type uS'} {T : Type uT'} {U : Type uU'}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    {f : R →+* S} {g : R →+* T} {h : S →+* U} {i : T →+* U}
    (comm : h.comp f = i.comp g)
    (F : ModuleCat.{max v' uS' uT' uU'} R ⥤
      CategoricalPullback
        (ModuleCat.extendScalars.{_, _, max v' uS' uT' uU'} h)
        (ModuleCat.extendScalars.{_, _, max v' uS' uT' uU'} i))
    (hF : F = extensionOfScalarsToPullback.{v'} f g h i comm)
    (M : ModuleCat.{max v' uS' uT' uU'} R)
    {M₂ M₃ : ModuleCat.{max v' uS' uT' uU'} U}
    (μ_C : M₂ ⟶ M₃)
    (hM₂ : M₂ = (ModuleCat.extendScalars.{_, _, max v' uS' uT' uU'} h).obj
      ((ModuleCat.extendScalars.{_, _, max v' uS' uT' uU'} f).obj M))
    (hM₃ : M₃ = (ModuleCat.extendScalars.{_, _, max v' uS' uT' uU'} i).obj
      ((ModuleCat.extendScalars.{_, _, max v' uS' uT' uU'} g).obj M))
    (hμ : HEq μ_C (F.obj M).iso.hom)
    (m : M) (x : M₂) (y : M₃)
    (hx : HEq x ((1 : U) ⊗ₜ[S,h] ((1 : S) ⊗ₜ[R,f] m)))
    (hy : HEq y ((1 : U) ⊗ₜ[T,i] ((1 : T) ⊗ₜ[R,g] m))) :
    μ_C x = y := by
  subst hF hM₂ hM₃
  cases hμ
  cases hx
  cases hy
  exact extension_iso_one_tmul.{_, _, _, _, v'} f g h i comm M m

namespace RelativeModuleFibreProductSituation

variable {base : RingFibreProduct.Situation toBase surjection I}
    (s : RelativeModuleFibreProductSituation (D' := D') base)

/-- The gluing isomorphism of scalar extension preserves tensors of `1`. -/
public theorem extensionOfScalarsToTensorProductPullback_iso_one_tmul
    (L : ModuleCat.{max v uA uA' uB uD'} D') (l : L) :
    letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
    letI : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
    ((extensionOfScalarsToTensorProductPullback.{_, _, _, _, _, v} (D' := D')
        ({ toBase with commutes' := fun _ => rfl } : B →ₐ[base.fibreProduct] A)
        ({ surjection with commutes' := fun r => r.property.symm } : A' →ₐ[base.fibreProduct]
          A)).obj L).iso.hom
      ((1 : s.C) ⊗ₜ[s.D,s.DtoC] ((1 : s.D) ⊗ₜ[D',s.toD] l)) =
      (1 : s.C) ⊗ₜ[s.C',s.C'toC] ((1 : s.C') ⊗ₜ[D',s.toC'] l) := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  let : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  let : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
  let BtoA : B →ₐ[base.fibreProduct] A := { toBase with commutes' := fun _ => rfl }
  let A'toA : A' →ₐ[base.fibreProduct] A :=
    { surjection with commutes' := fun r => r.property.symm }
  let f := Algebra.TensorProduct.includeLeftRingHom (R := base.fibreProduct) (A := D') (B := B)
  let g := Algebra.TensorProduct.includeLeftRingHom (R := base.fibreProduct) (A := D') (B := A')
  let h := (Algebra.TensorProduct.map (AlgHom.id base.fibreProduct D') BtoA).toRingHom
  let i := (Algebra.TensorProduct.map (AlgHom.id base.fibreProduct D') A'toA).toRingHom
  have hcomm : h.comp f = i.comp g := by ext x; simp [f, g, h, i]
  have hF : extensionOfScalarsToTensorProductPullback.{_, _, _, _, _, v} (D' := D') BtoA A'toA =
      extensionOfScalarsToPullback.{v} f g h i hcomm := rfl
  exact extensionOfScalarsToPullback_iso_one_tmul_of_eq.{v} hcomm
    (extensionOfScalarsToTensorProductPullback.{_, _, _, _, _, v} (D' := D') BtoA A'toA)
    hF L l _ _ HEq.rfl HEq.rfl

private theorem restrictionSquare_coherence_of_mid
    (L : ModuleCat.{max v uA uA' uB uD'} D')
    (μ : (ModuleCat.extendScalars s.DtoC ⋙ ModuleCat.restrictScalars s.AtoC).obj
        ((ModuleCat.extendScalars s.toD).obj L) ⟶
      (ModuleCat.extendScalars s.C'toC ⋙ ModuleCat.restrictScalars s.AtoC).obj
        ((ModuleCat.extendScalars s.toC').obj L))
    (hμ : ∀ l : L, μ ((1 : s.C) ⊗ₜ[s.D,s.DtoC] ((1 : s.D) ⊗ₜ[D',s.toD] l)) =
      (1 : s.C) ⊗ₜ[s.C',s.C'toC] ((1 : s.C') ⊗ₜ[D',s.toC'] l))
    (ν : (ModuleCat.extendScalars toBase).obj
        ((ModuleCat.extendScalars (toB (base := base))).obj
          ((ModuleCat.restrictScalars s.toD').obj L)) ⟶
      (ModuleCat.extendScalars surjection).obj
        ((ModuleCat.extendScalars (toA' (base := base))).obj
          ((ModuleCat.restrictScalars s.toD').obj L)))
    (hν : ∀ l : (ModuleCat.restrictScalars s.toD').obj L,
      ν ((1 : A) ⊗ₜ[B,toBase] ((1 : B) ⊗ₜ[base.fibreProduct,toB] l)) =
        (1 : A) ⊗ₜ[A',surjection] ((1 : A') ⊗ₜ[base.fibreProduct,toA'] l)) :
    (ModuleCat.extendScalars toBase).map
        (s.extensionRestrictionFstIso.{uA, uA', uB, uD', v}.inv.app L) ≫
      (s.restrictionFstIso.{uA, uA', uB, uD', v}.inv.app
          ((ModuleCat.extendScalars s.toD).obj L) ≫
        μ ≫
        s.restrictionSndIso.{uA, uA', uB, uD', v}.hom.app
          ((ModuleCat.extendScalars s.toC').obj L)) =
      ν ≫
      (ModuleCat.extendScalars surjection).map
        (s.extensionRestrictionSndIso.{uA, uA', uB, uD', v}.inv.app L) := by
  apply extendScalars_twice_hom_ext.{_, _, _, max v uD'}
    (toB (base := base)) toBase
    ((ModuleCat.restrictScalars s.toD').obj L)
  intro l
  let lL : L := l
  let LB := (ModuleCat.extendScalars s.toD).obj L
  let LA := (ModuleCat.extendScalars s.toC').obj L
  let f := s.extensionRestrictionFstIso.{uA, uA', uB, uD', v}.inv.app L
  let g := s.extensionRestrictionSndIso.{uA, uA', uB, uD', v}.inv.app L
  let a := s.restrictionFstIso.{uA, uA', uB, uD', v}.inv.app LB
  let b := s.restrictionSndIso.{uA, uA', uB, uD', v}.hom.app LA
  let x₁ : LB := (1 : s.D) ⊗ₜ[D',s.toD] lL
  let x₁B : (ModuleCat.restrictScalars s.BtoD).obj LB := x₁
  let x₄ : LA := (1 : s.C') ⊗ₜ[D',s.toC'] lL
  let x₄A' : (ModuleCat.restrictScalars s.A'toC').obj LA := x₄
  have hf := s.extensionRestrictionFstIso_inv_tmul.{uA, uA', uB, uD', v} L 1 lL
  have hg := s.extensionRestrictionSndIso_inv_tmul.{uA, uA', uB, uD', v} L 1 lL
  have ha := s.restrictionFstIso_inv_tmul.{uA, uA', uB, uD', v} LB 1 x₁
  have hb := pushoutBaseChange_hom_one_tmul.{_, _, _, _, max v uA uA' uB uD'}
    s.A'toC' surjection s.C'toC s.AtoC s.C'toC_A'toC' (sndPushout s) LA x₄
  simp only [map_one] at hf hg ha hb
  have hk₁ : ((ModuleCat.extendScalars toBase).map f)
      ((1 : A) ⊗ₜ[B,toBase] ((1 : B) ⊗ₜ[base.fibreProduct,toB] l)) =
      (1 : A) ⊗ₜ[B,toBase] x₁B := by
    rw [ModuleCat.ExtendScalars.map_tmul, hf]
  have hk₂ : ((ModuleCat.extendScalars surjection).map g)
      ((1 : A) ⊗ₜ[A',surjection] ((1 : A') ⊗ₜ[base.fibreProduct,toA'] l)) =
      (1 : A) ⊗ₜ[A',surjection] x₄A' := by
    rw [ModuleCat.ExtendScalars.map_tmul, hg]
  exact comp_chain_eq_of_apply
    ((ModuleCat.extendScalars toBase).map f) a μ b
    ν ((ModuleCat.extendScalars surjection).map g)
    ((1 : A) ⊗ₜ[B,toBase] ((1 : B) ⊗ₜ[base.fibreProduct,toB] l))
    ((1 : A) ⊗ₜ[B,toBase] x₁B)
    ((1 : s.C) ⊗ₜ[s.D,s.DtoC] x₁)
    ((1 : s.C) ⊗ₜ[s.C',s.C'toC] x₄)
    ((1 : A) ⊗ₜ[A',surjection] x₄A')
    ((1 : A) ⊗ₜ[A',surjection] ((1 : A') ⊗ₜ[base.fibreProduct,toA'] l))
    hk₁ ha (hμ lL) hb (hν l) hk₂

private theorem restrictionSquare_coherence_of_eq
    (L : ModuleCat.{max v uA uA' uB uD'} D')
    {f : D' →+* s.D} {g : D' →+* s.C'} {h : s.D →+* s.C} {i : s.C' →+* s.C}
    (hcomm : h.comp f = i.comp g)
    (F : ModuleCat.{max v uA uA' uB uD'} D' ⥤
      CategoricalPullback
        (ModuleCat.extendScalars.{_, _, max v uA uA' uB uD'} h)
        (ModuleCat.extendScalars.{_, _, max v uA uA' uB uD'} i))
    (hF : F = extensionOfScalarsToPullback.{v} f g h i hcomm)
    (hf : f = s.toD) (hg : g = s.toC') (hh : h = s.DtoC) (hi : i = s.C'toC)
    {X₀ X₁ X₂ X₃ X₄ X₅ : ModuleCat.{max v uA uA' uB uD'} A}
    (φ₁ : X₀ ⟶ X₁) (φ₂ : X₁ ⟶ X₂) (φ₃ : X₂ ⟶ X₃) (φ₄ : X₃ ⟶ X₄)
    (ψ₁ : X₀ ⟶ X₅) (ψ₂ : X₅ ⟶ X₄)
    {M₂ M₃ : ModuleCat.{max v uA uA' uB uD'} s.C}
    (μ_C : M₂ ⟶ M₃)
    (hX₀ : X₀ = (ModuleCat.extendScalars toBase).obj
        ((ModuleCat.extendScalars (toB (base := base))).obj
          ((ModuleCat.restrictScalars s.toD').obj L)))
    (hX₁ : X₁ = (ModuleCat.extendScalars toBase).obj
        ((ModuleCat.restrictScalars s.BtoD).obj ((ModuleCat.extendScalars s.toD).obj L)))
    (hX₂ : X₂ = (ModuleCat.extendScalars s.DtoC ⋙ ModuleCat.restrictScalars s.AtoC).obj
        ((ModuleCat.extendScalars s.toD).obj L))
    (hX₃ : X₃ = (ModuleCat.extendScalars s.C'toC ⋙ ModuleCat.restrictScalars s.AtoC).obj
        ((ModuleCat.extendScalars s.toC').obj L))
    (hX₄ : X₄ = (ModuleCat.restrictScalars s.A'toC' ⋙ ModuleCat.extendScalars surjection).obj
        ((ModuleCat.extendScalars s.toC').obj L))
    (hX₅ : X₅ = (ModuleCat.extendScalars surjection).obj
        ((ModuleCat.extendScalars (toA' (base := base))).obj
          ((ModuleCat.restrictScalars s.toD').obj L)))
    (hM₂ : M₂ = (ModuleCat.extendScalars s.DtoC).obj ((ModuleCat.extendScalars s.toD).obj L))
    (hM₃ : M₃ = (ModuleCat.extendScalars s.C'toC).obj ((ModuleCat.extendScalars s.toC').obj L))
    (hφ₁ : HEq φ₁ ((ModuleCat.extendScalars toBase).map
        (s.extensionRestrictionFstIso.{uA, uA', uB, uD', v}.inv.app L)))
    (hφ₂ : HEq φ₂ (s.restrictionFstIso.{uA, uA', uB, uD', v}.inv.app
        ((ModuleCat.extendScalars s.toD).obj L)))
    (hφ₃ : HEq φ₃ ((ModuleCat.restrictScalars s.AtoC).map μ_C))
    (hφ₄ : HEq φ₄ (s.restrictionSndIso.{uA, uA', uB, uD', v}.hom.app
        ((ModuleCat.extendScalars s.toC').obj L)))
    (hψ₂ : HEq ψ₂ ((ModuleCat.extendScalars surjection).map
        (s.extensionRestrictionSndIso.{uA, uA', uB, uD', v}.inv.app L)))
    (hμ_eq : HEq μ_C (F.obj L).iso.hom)
    (hψ₁ : ∀ l : (ModuleCat.restrictScalars s.toD').obj L, ∀ (x : X₀) (y : X₅),
      HEq x ((1 : A) ⊗ₜ[B,toBase] ((1 : B) ⊗ₜ[base.fibreProduct,toB] l)) →
      HEq y ((1 : A) ⊗ₜ[A',surjection] ((1 : A') ⊗ₜ[base.fibreProduct,toA'] l)) →
      ψ₁ x = y) :
    φ₁ ≫ (φ₂ ≫ φ₃ ≫ φ₄) = ψ₁ ≫ ψ₂ := by
  subst hf hg hh hi
  subst hM₂ hM₃ hX₀ hX₁ hX₂ hX₃ hX₄ hX₅
  cases hφ₁
  cases hφ₂
  cases hφ₃
  cases hφ₄
  cases hψ₂
  exact s.restrictionSquare_coherence_of_mid.{uA, uA', uB, uD', v} L
    ((ModuleCat.restrictScalars s.AtoC).map μ_C)
    (fun l => (restrictScalars_map_apply s.AtoC μ_C _).trans
      (eq_of_heq_extension_iso_one_tmul.{v} hcomm F hF L μ_C rfl rfl hμ_eq l _ _ HEq.rfl HEq.rfl))
    ψ₁ (fun l => hψ₁ l _ _ HEq.rfl HEq.rfl)

private theorem coherence_base_heq
    (L : ModuleCat.{max v uA uA' uB uD'} D')
    (l : (ModuleCat.restrictScalars s.toD').obj L) :
    ∀ (x : (ModuleCat.extendScalars toBase).obj
        ((ModuleCat.extendScalars (toB (base := base))).obj
          ((ModuleCat.restrictScalars s.toD').obj L)))
      (y : (ModuleCat.extendScalars surjection).obj
        ((ModuleCat.extendScalars (toA' (base := base))).obj
          ((ModuleCat.restrictScalars s.toD').obj L))),
      HEq x ((1 : A) ⊗ₜ[B,toBase] ((1 : B) ⊗ₜ[base.fibreProduct,toB] l)) →
      HEq y ((1 : A) ⊗ₜ[A',surjection] ((1 : A') ⊗ₜ[base.fibreProduct,toA'] l)) →
      ((extensionOfScalarsToPullback.{max v uD'}
          (toB (base := base)) (toA' (base := base)) toBase surjection
          (RingHom.pullback_comm_sq toBase surjection)).obj
        ((ModuleCat.restrictScalars s.toD').obj L)).iso.hom x = y := by
  intro x y hx hy
  cases eq_of_heq hx
  cases eq_of_heq hy
  exact extension_iso_one_tmul.{_, _, _, _, max v uD'}
    (toB (base := base)) (toA' (base := base)) toBase surjection
    (RingHom.pullback_comm_sq toBase surjection)
    ((ModuleCat.restrictScalars s.toD').obj L) l

/-- The component base-change maps respect the gluing isomorphisms. -/
public theorem restrictionSquare_coherence
    (L : ModuleCat.{max v uA uA' uB uD'} D') :
    letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
    letI : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
    (ModuleCat.extendScalars toBase).map
        (s.extensionRestrictionFstIso.{uA, uA', uB, uD', v}.inv.app L) ≫
      (s.restrictionFstIso.{uA, uA', uB, uD', v}.inv.app
          ((ModuleCat.extendScalars s.toD).obj L) ≫
        (ModuleCat.restrictScalars s.AtoC).map
          ((extensionOfScalarsToTensorProductPullback.{_, _, _, _, _, v} (D' := D')
              ({ toBase with commutes' := fun _ => rfl } : B →ₐ[base.fibreProduct] A)
              ({ surjection with commutes' := fun r => r.property.symm } : A' →ₐ[base.fibreProduct]
                A)).obj L).iso.hom ≫
        s.restrictionSndIso.{uA, uA', uB, uD', v}.hom.app
          ((ModuleCat.extendScalars s.toC').obj L)) =
      ((extensionOfScalarsToPullback.{max v uD'}
          (toB (base := base)) (toA' (base := base)) toBase surjection
          (RingHom.pullback_comm_sq toBase surjection)).obj
        ((ModuleCat.restrictScalars s.toD').obj L)).iso.hom ≫
      (ModuleCat.extendScalars surjection).map
        (s.extensionRestrictionSndIso.{uA, uA', uB, uD', v}.inv.app L) := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  let : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  let : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
  let BtoA : B →ₐ[base.fibreProduct] A := { toBase with commutes' := fun _ => rfl }
  let A'toA : A' →ₐ[base.fibreProduct] A :=
    { surjection with commutes' := fun r => r.property.symm }
  let f := Algebra.TensorProduct.includeLeftRingHom (R := base.fibreProduct) (A := D') (B := B)
  let g := Algebra.TensorProduct.includeLeftRingHom (R := base.fibreProduct) (A := D') (B := A')
  let h := (Algebra.TensorProduct.map (AlgHom.id base.fibreProduct D') BtoA).toRingHom
  let i := (Algebra.TensorProduct.map (AlgHom.id base.fibreProduct D') A'toA).toRingHom
  have hcomm : h.comp f = i.comp g := by ext x; simp [f, g, h, i]
  have hF : extensionOfScalarsToTensorProductPullback.{_, _, _, _, _, v} (D' := D') BtoA A'toA =
      extensionOfScalarsToPullback.{v} f g h i hcomm := rfl
  exact s.restrictionSquare_coherence_of_eq.{uA, uA', uB, uD', v} L
    hcomm
    (extensionOfScalarsToTensorProductPullback.{_, _, _, _, _, v} (D' := D') BtoA A'toA)
    hF rfl rfl rfl rfl
    _ _ _ _ _ _
    ((extensionOfScalarsToTensorProductPullback.{_, _, _, _, _, v} (D' := D') BtoA A'toA).obj
      L).iso.hom
    rfl rfl rfl rfl rfl rfl rfl rfl
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (s.coherence_base_heq.{uA, uA', uB, uD', v} L)

set_option maxHeartbeats 1000000 in
-- was section-wide; the statement elaborates tensor base change over `base.fibreProduct`
/-- The canonical natural isomorphism expressing commutativity of the functor square
in Tag 08KK. -/
public noncomputable def restrictionSquareIso :
    letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
    letI : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
    extensionOfScalarsToTensorProductPullback.{_, _, _, _, _, v} (D' := D')
        ({ toBase with commutes' := fun _ => rfl } : B →ₐ[base.fibreProduct] A)
        ({ surjection with commutes' := fun r => r.property.symm } : A' →ₐ[base.fibreProduct] A) ⋙
      s.restrictCompatibleModules.{uA, uA', uB, uD', v} ≅
      ModuleCat.restrictScalars s.toD' ⋙
        extensionOfScalarsToPullback.{max v uD'}
          (toB (base := base)) (toA' (base := base)) toBase surjection
          (RingHom.pullback_comm_sq toBase surjection) := by
  refine Iso.symm (NatIso.ofComponents (fun L => ?_) ?_)
  · refine CategoricalPullback.mkIso
      (s.extensionRestrictionFstIso.{uA, uA', uB, uD', v}.app L).symm
      (s.extensionRestrictionSndIso.{uA, uA', uB, uD', v}.app L).symm ?_
    exact s.restrictionSquare_coherence.{uA, uA', uB, uD', v} L
  · intro L M f
    apply CategoricalPullback.hom_ext
    · exact s.extensionRestrictionFstIso.{uA, uA', uB, uD', v}.inv.naturality f
    · exact s.extensionRestrictionSndIso.{uA, uA', uB, uD', v}.inv.naturality f

set_option maxHeartbeats 1000000 in
-- was section-wide; the statement elaborates tensor base change over `base.fibreProduct`
/-- Pure-tensor law for the first inverse component of the displayed functor square. -/
public theorem restrictionSquareIso_inv_fst_tmul
    (L : ModuleCat.{max v uA uA' uB uD'} D') (b : B) (l : L) :
    (s.restrictionSquareIso.{uA, uA', uB, uD', v}.inv.app L).fst (b ⊗ₜ[base.fibreProduct,toB] l) =
      s.BtoD b ⊗ₜ[D',s.toD] l :=
  s.extensionRestrictionFstIso_inv_tmul.{uA, uA', uB, uD', v} L b l

set_option maxHeartbeats 1000000 in
-- was section-wide; the statement elaborates tensor base change over `base.fibreProduct`
/-- Pure-tensor law for the second inverse component of the displayed functor square. -/
public theorem restrictionSquareIso_inv_snd_tmul
    (L : ModuleCat.{max v uA uA' uB uD'} D') (a : A') (l : L) :
    (s.restrictionSquareIso.{uA, uA', uB, uD', v}.inv.app L).snd (a ⊗ₜ[base.fibreProduct,toA'] l) =
      s.A'toC' a ⊗ₜ[D',s.toC'] l :=
  s.extensionRestrictionSndIso_inv_tmul.{uA, uA', uB, uD', v} L a l

end RelativeModuleFibreProductSituation

end
end MilnorPatching

end
