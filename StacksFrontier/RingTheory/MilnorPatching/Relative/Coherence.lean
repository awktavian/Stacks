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

private lemma one_tmul_one_tmul_heq
    {R : Type uR} {S : Type uS} {U : Type uU}
    [CommRing R] [CommRing S] [CommRing U]
    {f₁ f₂ : R →+* S} {h₁ h₂ : S →+* U}
    (hf : f₁ = f₂) (hh : h₁ = h₂)
    {M : Type w} [AddCommGroup M] [Module R M] (m : M) :
    HEq ((1 : U) ⊗ₜ[S, h₁] ((1 : S) ⊗ₜ[R, f₁] m))
        ((1 : U) ⊗ₜ[S, h₂] ((1 : S) ⊗ₜ[R, f₂] m)) := by
  subst hf
  subst hh
  rfl

private lemma extensionOfScalarsToTensorProductPullback_iso_one_tmul_general
    {B' : Type uR} {B : Type uB} {A' : Type uA'} {A : Type uA} {D' : Type uD'}
    [CommRing B'] [CommRing B] [CommRing A'] [CommRing A]
    [CommRing D'] [Algebra B' B] [Algebra B' A'] [Algebra B' A] [Algebra B' D']
    (BtoA : B →ₐ[B'] A) (A'toA : A' →ₐ[B'] A)
    (L : ModuleCat.{max v uD' uB uA' uA} D') (l : L) :
    ((extensionOfScalarsToTensorProductPullback.{uR, uB, uA', uA, uD', v} BtoA A'toA).obj
        L).iso.hom
      ((1 : TensorProduct B' D' A) ⊗ₜ[TensorProduct B' D' B,
          (Algebra.TensorProduct.map (AlgHom.id B' D') BtoA).toRingHom]
        ((1 : TensorProduct B' D' B) ⊗ₜ[D',
          (Algebra.TensorProduct.includeLeftRingHom (R := B') (A := D') (B := B))] l)) =
      (1 : TensorProduct B' D' A) ⊗ₜ[TensorProduct B' D' A',
          (Algebra.TensorProduct.map (AlgHom.id B' D') A'toA).toRingHom]
        ((1 : TensorProduct B' D' A') ⊗ₜ[D',
          (Algebra.TensorProduct.includeLeftRingHom (R := B') (A := D') (B := A'))] l) :=
  extension_iso_one_tmul.{_, _, _, _, v} _ _ _ _ _ L l

namespace RelativeModuleFibreProductSituation

variable {base : RingFibreProduct.Situation toBase surjection I}
    (s : RelativeModuleFibreProductSituation (D' := D') base)

set_option maxHeartbeats 400000 in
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
  intro _ _ _ _
  let BtoA : B →ₐ[base.fibreProduct] A := { toBase with commutes' := fun _ => rfl }
  let A'toA : A' →ₐ[base.fibreProduct] A := { surjection with commutes' := fun r => r.property.symm }
  have htoD : s.toD = Algebra.TensorProduct.includeLeftRingHom := by
    ext d
    simp [toD]
  have htoC' : s.toC' = Algebra.TensorProduct.includeLeftRingHom := by
    ext d
    simp [toC']
  have hDtoC :
      s.DtoC = (Algebra.TensorProduct.map (AlgHom.id base.fibreProduct D') BtoA).toRingHom := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul d b => simp [DtoC, BtoA]
    | add x y hx hy => simp [hx, hy]
  have hC'toC :
      s.C'toC = (Algebra.TensorProduct.map (AlgHom.id base.fibreProduct D') A'toA).toRingHom := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul d a' => simp [C'toC, A'toA]
    | add x y hx hy => simp [hx, hy]
  have hlhs :
      ((1 : s.C) ⊗ₜ[s.D, s.DtoC] ((1 : s.D) ⊗ₜ[D', s.toD] l)) =
        ((1 : TensorProduct base.fibreProduct D' A) ⊗ₜ[TensorProduct base.fibreProduct D' B,
            (Algebra.TensorProduct.map (AlgHom.id base.fibreProduct D') BtoA).toRingHom]
          ((1 : TensorProduct base.fibreProduct D' B) ⊗ₜ[D',
            (Algebra.TensorProduct.includeLeftRingHom
              (R := base.fibreProduct) (A := D') (B := B))] l)) :=
    eq_of_heq (one_tmul_one_tmul_heq htoD hDtoC l)
  have hrhs :
      ((1 : s.C) ⊗ₜ[s.C', s.C'toC] ((1 : s.C') ⊗ₜ[D', s.toC'] l)) =
        ((1 : TensorProduct base.fibreProduct D' A) ⊗ₜ[TensorProduct base.fibreProduct D' A',
            (Algebra.TensorProduct.map (AlgHom.id base.fibreProduct D') A'toA).toRingHom]
          ((1 : TensorProduct base.fibreProduct D' A') ⊗ₜ[D',
            (Algebra.TensorProduct.includeLeftRingHom
              (R := base.fibreProduct) (A := D') (B := A'))] l)) :=
    eq_of_heq (one_tmul_one_tmul_heq htoC' hC'toC l)
  exact (congrArg _ hlhs).trans
    ((extensionOfScalarsToTensorProductPullback_iso_one_tmul_general.{_, _, _, _, _, v}
        BtoA A'toA L l).trans hrhs.symm)

set_option maxHeartbeats 1000000 in
-- was section-wide; the statement elaborates tensor base change over `base.fibreProduct`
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
  apply extendScalars_twice_hom_ext.{_, _, _, max v uD'}
    (toB (base := base)) toBase
    ((ModuleCat.restrictScalars s.toD').obj L)
  intro l
  let LB := (ModuleCat.extendScalars s.toD).obj L
  let LA := (ModuleCat.extendScalars s.toC').obj L
  let f := s.extensionRestrictionFstIso.{uA, uA', uB, uD', v}.inv.app L
  let g := s.extensionRestrictionSndIso.{uA, uA', uB, uD', v}.inv.app L
  let a := s.restrictionFstIso.{uA, uA', uB, uD', v}.inv.app LB
  let b := s.restrictionSndIso.{uA, uA', uB, uD', v}.hom.app LA
  let i :=
    letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
    letI : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
    letI : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
    ((extensionOfScalarsToTensorProductPullback.{_, _, _, _, _, v} (D' := D')
      ({ toBase with commutes' := fun _ => rfl } : B →ₐ[base.fibreProduct] A)
      ({ surjection with commutes' := fun r => r.property.symm } : A' →ₐ[base.fibreProduct] A)).obj
        L).iso.hom
  let j := ((extensionOfScalarsToPullback.{max v uD'}
      (toB (base := base)) (toA' (base := base)) toBase surjection
      (RingHom.pullback_comm_sq toBase surjection)).obj ((ModuleCat.restrictScalars s.toD').obj
        L)).iso.hom
  have hf := s.extensionRestrictionFstIso_inv_tmul.{uA, uA', uB, uD', v} L 1 l
  have hg := s.extensionRestrictionSndIso_inv_tmul.{uA, uA', uB, uD', v} L 1 l
  have ha := s.restrictionFstIso_inv_tmul.{uA, uA', uB, uD', v}
    LB 1 ((s.toD 1) ⊗ₜ[D',s.toD] l)
  have hi := s.extensionOfScalarsToTensorProductPullback_iso_one_tmul.{uA, uA', uB, uD', v} L l
  have hj := extension_iso_one_tmul.{_, _, _, _, max v uD'}
    (toB (base := base)) (toA' (base := base)) toBase surjection
    (RingHom.pullback_comm_sq toBase surjection)
    ((ModuleCat.restrictScalars s.toD').obj L) l
  have hb := pushoutBaseChange_hom_one_tmul.{_, _, _, _, max v uA uA' uB uD'}
    s.A'toC' surjection s.C'toC s.AtoC s.C'toC_A'toC' (sndPushout s) LA
    ((s.toC' 1) ⊗ₜ[D',s.toC'] l)
  simp only [map_one] at hf hg ha hb
  change b (i (a ((1 : A) ⊗ₜ[B,toBase] (f ((1 : B) ⊗ₜ[base.fibreProduct,toB] l))))) =
    (ModuleCat.extendScalars surjection).map g
      (j ((1 : A) ⊗ₜ[B,toBase] ((1 : B) ⊗ₜ[base.fibreProduct,toB] l)))
  rw [hf, ha, hi, hj, ModuleCat.ExtendScalars.map_tmul, hg]
  exact hb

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
