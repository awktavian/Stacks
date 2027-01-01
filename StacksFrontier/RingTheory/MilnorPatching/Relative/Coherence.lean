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

private lemma comp_apply_of_eq
    {A : Type uA} [CommRing A]
    {X Y Z : ModuleCat.{w} A}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    {x : X} {y : Y} {z : Z}
    (h₁ : φ x = y) (h₂ : ψ y = z) :
    (φ ≫ ψ) x = z := by
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, h₁, h₂]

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
  let A'toA : A' →ₐ[base.fibreProduct] A := { surjection with commutes' := fun r => r.property.symm }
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

private theorem coherence_step_f
    (L : ModuleCat.{max v uA uA' uB uD'} D') (l : L) :
    ((ModuleCat.extendScalars toBase).map
      (s.extensionRestrictionFstIso.{uA, uA', uB, uD', v}.inv.app L))
      ((1 : A) ⊗ₜ[B,toBase]
        ((1 : B) ⊗ₜ[base.fibreProduct,toB] (show (ModuleCat.restrictScalars s.toD').obj L from l))) =
      (1 : A) ⊗ₜ[B,toBase]
        (show (ModuleCat.restrictScalars s.BtoD).obj ((ModuleCat.extendScalars s.toD).obj L) from
          (1 : s.D) ⊗ₜ[D',s.toD] l) := by
  have hf := s.extensionRestrictionFstIso_inv_tmul.{uA, uA', uB, uD', v} L 1 l
  simp only [map_one] at hf
  rw [ModuleCat.ExtendScalars.map_tmul, hf]

private theorem coherence_step_a
    (L : ModuleCat.{max v uA uA' uB uD'} D') (l : L) :
    (s.restrictionFstIso.{uA, uA', uB, uD', v}.inv.app ((ModuleCat.extendScalars s.toD).obj L))
      ((1 : A) ⊗ₜ[B,toBase]
        (show (ModuleCat.restrictScalars s.BtoD).obj ((ModuleCat.extendScalars s.toD).obj L) from
          (1 : s.D) ⊗ₜ[D',s.toD] l)) =
      (1 : s.C) ⊗ₜ[s.D,s.DtoC] ((1 : s.D) ⊗ₜ[D',s.toD] l) := by
  simpa only [map_one] using s.restrictionFstIso_inv_tmul.{uA, uA', uB, uD', v}
    ((ModuleCat.extendScalars s.toD).obj L) 1 ((1 : s.D) ⊗ₜ[D',s.toD] l)

private theorem coherence_mid
    (L : ModuleCat.{max v uA uA' uB uD'} D') (l : L) :
    letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
    letI : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
    ((ModuleCat.restrictScalars s.AtoC).map
      ((extensionOfScalarsToTensorProductPullback.{_, _, _, _, _, v} (D' := D')
        ({ toBase with commutes' := fun _ => rfl } : B →ₐ[base.fibreProduct] A)
        ({ surjection with commutes' := fun r => r.property.symm } : A' →ₐ[base.fibreProduct]
          A)).obj L).iso.hom)
      ((1 : s.C) ⊗ₜ[s.D,s.DtoC] ((1 : s.D) ⊗ₜ[D',s.toD] l)) =
      (1 : s.C) ⊗ₜ[s.C',s.C'toC] ((1 : s.C') ⊗ₜ[D',s.toC'] l) := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  let : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  let : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
  exact (restrictScalars_map_apply s.AtoC _ _).trans
    (s.extensionOfScalarsToTensorProductPullback_iso_one_tmul.{uA, uA', uB, uD', v} L l)

private theorem coherence_step_b
    (L : ModuleCat.{max v uA uA' uB uD'} D') (l : L) :
    (s.restrictionSndIso.{uA, uA', uB, uD', v}.hom.app ((ModuleCat.extendScalars s.toC').obj L))
      ((1 : s.C) ⊗ₜ[s.C',s.C'toC] ((1 : s.C') ⊗ₜ[D',s.toC'] l)) =
      (1 : A) ⊗ₜ[A',surjection]
        (show (ModuleCat.restrictScalars s.A'toC').obj ((ModuleCat.extendScalars s.toC').obj L) from
          (1 : s.C') ⊗ₜ[D',s.toC'] l) :=
  pushoutBaseChange_hom_one_tmul.{_, _, _, _, max v uA uA' uB uD'}
    s.A'toC' surjection s.C'toC s.AtoC s.C'toC_A'toC' (sndPushout s)
    ((ModuleCat.extendScalars s.toC').obj L) ((1 : s.C') ⊗ₜ[D',s.toC'] l)

set_option maxHeartbeats 120000 in
private theorem coherence_step_ib
    (L : ModuleCat.{max v uA uA' uB uD'} D') (l : L) :
    letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
    letI : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
    ((ModuleCat.restrictScalars s.AtoC).map
        ((extensionOfScalarsToTensorProductPullback.{_, _, _, _, _, v} (D' := D')
            ({ toBase with commutes' := fun _ => rfl } : B →ₐ[base.fibreProduct] A)
            ({ surjection with commutes' := fun r => r.property.symm } : A' →ₐ[base.fibreProduct]
              A)).obj L).iso.hom ≫
      s.restrictionSndIso.{uA, uA', uB, uD', v}.hom.app
        ((ModuleCat.extendScalars s.toC').obj L))
      ((1 : s.C) ⊗ₜ[s.D,s.DtoC] ((1 : s.D) ⊗ₜ[D',s.toD] l)) =
      (1 : A) ⊗ₜ[A',surjection]
        (show (ModuleCat.restrictScalars s.A'toC').obj ((ModuleCat.extendScalars s.toC').obj L) from
          (1 : s.C') ⊗ₜ[D',s.toC'] l) := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  let : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  let : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
  exact comp_apply_of_eq _ _
    (s.coherence_mid.{uA, uA', uB, uD', v} L l)
    (s.coherence_step_b.{uA, uA', uB, uD', v} L l)

set_option maxHeartbeats 120000 in
private theorem coherence_step_aib
    (L : ModuleCat.{max v uA uA' uB uD'} D') (l : L) :
    letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
    letI : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
    (s.restrictionFstIso.{uA, uA', uB, uD', v}.inv.app
        ((ModuleCat.extendScalars s.toD).obj L) ≫
      (ModuleCat.restrictScalars s.AtoC).map
        ((extensionOfScalarsToTensorProductPullback.{_, _, _, _, _, v} (D' := D')
            ({ toBase with commutes' := fun _ => rfl } : B →ₐ[base.fibreProduct] A)
            ({ surjection with commutes' := fun r => r.property.symm } : A' →ₐ[base.fibreProduct]
              A)).obj L).iso.hom ≫
      s.restrictionSndIso.{uA, uA', uB, uD', v}.hom.app
        ((ModuleCat.extendScalars s.toC').obj L))
      ((1 : A) ⊗ₜ[B,toBase]
        (show (ModuleCat.restrictScalars s.BtoD).obj ((ModuleCat.extendScalars s.toD).obj L) from
          (1 : s.D) ⊗ₜ[D',s.toD] l)) =
      (1 : A) ⊗ₜ[A',surjection]
        (show (ModuleCat.restrictScalars s.A'toC').obj ((ModuleCat.extendScalars s.toC').obj L) from
          (1 : s.C') ⊗ₜ[D',s.toC'] l) := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  let : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  let : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
  exact comp_apply_of_eq _ _
    (s.coherence_step_a.{uA, uA', uB, uD', v} L l)
    (s.coherence_step_ib.{uA, uA', uB, uD', v} L l)

set_option maxHeartbeats 120000 in
private theorem coherence_lhs
    (L : ModuleCat.{max v uA uA' uB uD'} D') (l : L) :
    letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
    letI : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
    ((ModuleCat.extendScalars toBase).map
        (s.extensionRestrictionFstIso.{uA, uA', uB, uD', v}.inv.app L) ≫
      (s.restrictionFstIso.{uA, uA', uB, uD', v}.inv.app
          ((ModuleCat.extendScalars s.toD).obj L) ≫
        (ModuleCat.restrictScalars s.AtoC).map
          ((extensionOfScalarsToTensorProductPullback.{_, _, _, _, _, v} (D' := D')
              ({ toBase with commutes' := fun _ => rfl } : B →ₐ[base.fibreProduct] A)
              ({ surjection with commutes' := fun r => r.property.symm } : A' →ₐ[base.fibreProduct]
                A)).obj L).iso.hom ≫
        s.restrictionSndIso.{uA, uA', uB, uD', v}.hom.app
          ((ModuleCat.extendScalars s.toC').obj L)))
      ((1 : A) ⊗ₜ[B,toBase]
        ((1 : B) ⊗ₜ[base.fibreProduct,toB] (show (ModuleCat.restrictScalars s.toD').obj L from l))) =
      (1 : A) ⊗ₜ[A',surjection]
        (show (ModuleCat.restrictScalars s.A'toC').obj ((ModuleCat.extendScalars s.toC').obj L) from
          (1 : s.C') ⊗ₜ[D',s.toC'] l) := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  let : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  let : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
  exact comp_apply_of_eq _ _
    (s.coherence_step_f.{uA, uA', uB, uD', v} L l)
    (s.coherence_step_aib.{uA, uA', uB, uD', v} L l)

set_option maxHeartbeats 120000 in
private theorem coherence_rhs
    (L : ModuleCat.{max v uA uA' uB uD'} D') (l : L) :
    (((extensionOfScalarsToPullback.{max v uD'}
          (toB (base := base)) (toA' (base := base)) toBase surjection
          (RingHom.pullback_comm_sq toBase surjection)).obj
        ((ModuleCat.restrictScalars s.toD').obj L)).iso.hom ≫
      (ModuleCat.extendScalars surjection).map
        (s.extensionRestrictionSndIso.{uA, uA', uB, uD', v}.inv.app L))
      ((1 : A) ⊗ₜ[B,toBase]
        ((1 : B) ⊗ₜ[base.fibreProduct,toB] (show (ModuleCat.restrictScalars s.toD').obj L from l))) =
      (1 : A) ⊗ₜ[A',surjection]
        (show (ModuleCat.restrictScalars s.A'toC').obj ((ModuleCat.extendScalars s.toC').obj L) from
          (1 : s.C') ⊗ₜ[D',s.toC'] l) := by
  have hj := extension_iso_one_tmul.{_, _, _, _, max v uD'}
    (toB (base := base)) (toA' (base := base)) toBase surjection
    (RingHom.pullback_comm_sq toBase surjection)
    ((ModuleCat.restrictScalars s.toD').obj L) l
  have hg := s.extensionRestrictionSndIso_inv_tmul.{uA, uA', uB, uD', v} L 1 l
  simp only [map_one] at hg
  have hk₂ : ((ModuleCat.extendScalars surjection).map
        (s.extensionRestrictionSndIso.{uA, uA', uB, uD', v}.inv.app L))
      ((1 : A) ⊗ₜ[A',surjection]
        ((1 : A') ⊗ₜ[base.fibreProduct,toA'] (show (ModuleCat.restrictScalars s.toD').obj L from l))) =
      (1 : A) ⊗ₜ[A',surjection]
        (show (ModuleCat.restrictScalars s.A'toC').obj ((ModuleCat.extendScalars s.toC').obj L) from
          (1 : s.C') ⊗ₜ[D',s.toC'] l) := by
    rw [ModuleCat.ExtendScalars.map_tmul, hg]
  exact comp_apply_of_eq _ _ hj hk₂

set_option maxHeartbeats 120000 in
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
  apply extendScalars_twice_hom_ext.{_, _, _, max v uD'}
    (toB (base := base)) toBase
    ((ModuleCat.restrictScalars s.toD').obj L)
  intro l
  exact (s.coherence_lhs.{uA, uA', uB, uD', v} L l).trans
    (s.coherence_rhs.{uA, uA', uB, uD', v} L l).symm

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
