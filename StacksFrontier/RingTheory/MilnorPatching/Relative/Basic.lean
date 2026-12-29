module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
public import StacksFrontier.RingTheory.FibreProduct
public import StacksFrontier.RingTheory.MilnorPatching.AdjunctionUnit
public import StacksFrontier.RingTheory.Localization.Glueing.CategoricalPullback

/-!
# Modules over a base change of a ring fibre product — pushout and tensor lemmas

Chunk of `StacksFrontier.RingTheory.MilnorPatching.Relative`: the extension-of-scalars functor
of Tag 08KL and the base-change machinery along pushout squares of commutative rings that the
relative fibre-product situation is built from.

## References

* [Stacks Project, Tag 08KL](https://stacks.math.columbia.edu/tag/08KL)
-/

section

open CategoryTheory CategoryTheory.Limits
open ModuleGlueing

universe uB' uB uA' uA uD' v

namespace MilnorPatching
open ModuleGlueing
@[expose] public section

/-- **Stacks Project, Tag 08KL.** After base change along a `B'`-algebra `D'`, extension
of scalars gives the functor
`Mod D' \longrightarrow Mod (D' \otimes_{B'} B) \times_{Mod (D' \otimes_{B'} A)}
Mod (D' \otimes_{B'} A')`.

It sends a module `L'` to its scalar extensions to `D' \otimes_{B'} B` and
`D' \otimes_{B'} A'`, equipped with the canonical identification after extending both
once more to `D' \otimes_{B'} A`. -/
@[stacks 08KL]
noncomputable def extensionOfScalarsToTensorProductPullback
    {B' : Type uB'} {B : Type uB} {A' : Type uA'} {A : Type uA} {D' : Type uD'}
    [CommRing B'] [CommRing B] [CommRing A'] [CommRing A]
    [CommRing D'] [Algebra B' B] [Algebra B' A'] [Algebra B' A] [Algebra B' D']
    (BtoA : B →ₐ[B'] A) (A'toA : A' →ₐ[B'] A) :
    ModuleCat.{max v uD' uB uA' uA} D' ⥤
      CategoricalPullback
        (ModuleCat.extendScalars.{_, _, max v uD' uB uA' uA}
          (Algebra.TensorProduct.map (AlgHom.id B' D') BtoA).toRingHom)
        (ModuleCat.extendScalars.{_, _, max v uD' uB uA' uA}
          (Algebra.TensorProduct.map (AlgHom.id B' D') A'toA).toRingHom) :=
  extensionOfScalarsToPullback
    (Algebra.TensorProduct.includeLeftRingHom (R := B') (A := D') (B := B))
    (Algebra.TensorProduct.includeLeftRingHom (R := B') (A := D') (B := A'))
    (Algebra.TensorProduct.map (AlgHom.id B' D') BtoA).toRingHom
    (Algebra.TensorProduct.map (AlgHom.id B' D') A'toA).toRingHom
    (by ext x; simp)

end

end MilnorPatching

end

section

open CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings TensorProduct

universe uA uA' uB uD' v uR uS uT uU w

namespace MilnorPatching
open ModuleGlueing
@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000

section Pushout
variable {R : Type uR} {S : Type uS} {T : Type uT} {U : Type uU}
  [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  (f : R →+* S) (g : R →+* T) (h : S →+* U) (i : T →+* U)
  (comm : h.comp f = i.comp g)
def IsPushoutSquare (_comm : h.comp f = i.comp g) : Prop :=
  letI : Algebra R S := f.toAlgebra
  letI : Algebra R T := g.toAlgebra
  letI : Algebra S U := h.toAlgebra
  letI : Algebra T U := i.toAlgebra
  letI : Algebra R U := (h.comp f).toAlgebra
  ∃ (_hs : IsScalarTower R S U) (_ht : IsScalarTower R T U), Algebra.IsPushout R T S U

set_option backward.isDefEq.respectTransparency false in
noncomputable def pushoutBaseChangeIso (hp : IsPushoutSquare f g h i comm)
    (M : ModuleCat.{max w uR uS uT uU} S) :
    (ModuleCat.restrictScalars i).obj ((ModuleCat.extendScalars h).obj M) ≅
    (ModuleCat.extendScalars g).obj ((ModuleCat.restrictScalars f).obj M) := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra R T := g.toAlgebra
  letI : Algebra S U := h.toAlgebra
  letI : Algebra T U := i.toAlgebra
  letI : Algebra R U := (h.comp f).toAlgebra
  letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' comm
  letI : Algebra.IsPushout R T S U := by
    obtain ⟨_, _, hp⟩ := hp
    exact hp
  letI : Module R M := Module.compHom M f
  letI : IsScalarTower R S M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact (Algebra.IsPushout.cancelBaseChange R T S U M).toModuleIso

set_option backward.isDefEq.respectTransparency false in
lemma pushoutBaseChangeIso_inv_tmul (hp : IsPushoutSquare f g h i comm)
    (M : ModuleCat.{max w uR uS uT uU} S) (t : T) (m : M) :
    (pushoutBaseChangeIso f g h i comm hp M).inv (t ⊗ₜ[R,g] m) =
      i t ⊗ₜ[S,h] m := by
  let : Algebra R S := f.toAlgebra
  let : Algebra R T := g.toAlgebra
  let : Algebra S U := h.toAlgebra
  let : Algebra T U := i.toAlgebra
  let : Algebra R U := (h.comp f).toAlgebra
  let : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' comm
  let : Algebra.IsPushout R T S U := by
    obtain ⟨_, _, hp⟩ := hp
    exact hp
  let : Module R M := Module.compHom M f
  let : IsScalarTower R S M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact Algebra.IsPushout.cancelBaseChange_symm_tmul R T S U M t m

noncomputable def pushoutBaseChange (hp : IsPushoutSquare f g h i comm) :
    ModuleCat.extendScalars.{_, _, max w uR uS uT uU} h ⋙ ModuleCat.restrictScalars i ≅
      ModuleCat.restrictScalars f ⋙ ModuleCat.extendScalars g :=
  (NatIso.ofComponents (fun M => (pushoutBaseChangeIso f g h i comm hp M).symm)
    (by
      intro M N φ
      ext x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul t m =>
        change (pushoutBaseChangeIso f g h i comm hp N).inv (t ⊗ₜ[R,g] φ m) =
        (ModuleCat.extendScalars h).map φ
          ((pushoutBaseChangeIso f g h i comm hp M).inv (t ⊗ₜ[R,g] m))
        rw [pushoutBaseChangeIso_inv_tmul, pushoutBaseChangeIso_inv_tmul]
        rfl)).symm

lemma pushoutBaseChange_hom_one_tmul (hp : IsPushoutSquare f g h i comm)
    (M : ModuleCat.{max w uR uS uT uU} S) (m : M) :
    (pushoutBaseChange f g h i comm hp).hom.app M ((1 : U) ⊗ₜ[S,h] m) =
      (1 : T) ⊗ₜ[R,g] (show (ModuleCat.restrictScalars f).obj M from m) := by
  have he := pushoutBaseChangeIso_inv_tmul f g h i comm hp M 1 m
  simp only [map_one] at he
  exact ((pushoutBaseChangeIso f g h i comm hp M).toLinearEquiv.symm_apply_eq.mp he).symm

end Pushout

section AlgebraSquare
variable {R : Type uR} {S : Type uS} {T : Type uT} {U : Type uU}
  [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower R S U] [IsScalarTower R T U] [Algebra.IsPushout R T S U]
lemma algebraMap_isPushoutSquare :
    IsPushoutSquare (algebraMap R S) (algebraMap R T) (algebraMap S U) (algebraMap T U)
      ((IsScalarTower.algebraMap_eq R S U).symm.trans (IsScalarTower.algebraMap_eq R T U)) := by
  unfold IsPushoutSquare
  rw [← IsScalarTower.algebraMap_eq R S U]
  rw [toAlgebra_algebraMap, toAlgebra_algebraMap, toAlgebra_algebraMap,
    toAlgebra_algebraMap, toAlgebra_algebraMap]
  exact ⟨inferInstance, inferInstance, inferInstance⟩
end AlgebraSquare

section Tensor
variable {R : Type uR} {S : Type uS} {T : Type uT} {U : Type uU}
  [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra R U]

lemma tensorPushout : IsPushoutSquare (algebraMap R S) (algebraMap R T)
    (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] T)
    Algebra.TensorProduct.includeRight.toRingHom
      (RingHom.ext (fun r => Algebra.TensorProduct.tmul_one_eq_one_tmul r)) := by
  let : Algebra T (S ⊗[R] T) := Algebra.TensorProduct.rightAlgebra
  exact algebraMap_isPushoutSquare (R := R) (S := S) (T := T) (U := S ⊗[R] T)

noncomputable def tensorBaseChange :
    ModuleCat.extendScalars.{_, _, max w uR uS uT}
        (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] T) ⋙
      ModuleCat.restrictScalars Algebra.TensorProduct.includeRight.toRingHom ≅
    ModuleCat.restrictScalars (algebraMap R S) ⋙
      ModuleCat.extendScalars (algebraMap R T) :=
  pushoutBaseChange.{_, _, _, _, w} _ _ _ _ _ tensorPushout

lemma tensorBaseChange_inv_tmul
    (M : ModuleCat.{max w uR uS uT} S) (t : T) (m : M) :
    (tensorBaseChange (R := R) (S := S) (T := T)).inv.app M
        (t ⊗ₜ[R,algebraMap R T] m) =
      Algebra.TensorProduct.includeRight (R := R) (A := S) t
        ⊗ₜ[S,Algebra.TensorProduct.includeLeftRingHom] m :=
  pushoutBaseChangeIso_inv_tmul.{_, _, _, _, w} _ _ _ _ _ tensorPushout M t m

lemma tensorMapPushout (f : T →ₐ[R] U) :
    IsPushoutSquare
      (Algebra.TensorProduct.includeRight.toRingHom : T →+* S ⊗[R] T)
      f.toRingHom (Algebra.TensorProduct.map (AlgHom.id R S) f).toRingHom
      (Algebra.TensorProduct.includeRight.toRingHom : U →+* S ⊗[R] U)
      (by ext; simp) := by
  let : Algebra T U := f.toRingHom.toAlgebra
  let : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
  let : Algebra T (S ⊗[R] T) := Algebra.TensorProduct.rightAlgebra
  let : Algebra U (S ⊗[R] U) := Algebra.TensorProduct.rightAlgebra
  let : Algebra T (S ⊗[R] U) :=
    ((Algebra.TensorProduct.map (AlgHom.id R S) f).toRingHom.comp
      (Algebra.TensorProduct.includeRight.toRingHom : T →+* S ⊗[R] T)).toAlgebra
  let : IsScalarTower R T (S ⊗[R] U) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.tmul_one_eq_one_tmul])
  let : IsScalarTower T U (S ⊗[R] U) := IsScalarTower.of_algebraMap_eq (fun t => by
    simp [RingHom.algebraMap_toAlgebra])
  let : Algebra (S ⊗[R] T) (S ⊗[R] U) :=
    (Algebra.TensorProduct.map (AlgHom.id R S) f).toRingHom.toAlgebra
  let : IsScalarTower T (S ⊗[R] T) (S ⊗[R] U) :=
    IsScalarTower.of_algebraMap_eq (fun t => by simp [RingHom.algebraMap_toAlgebra])
  let : IsScalarTower R (S ⊗[R] T) (S ⊗[R] U) :=
    IsScalarTower.of_algebraMap_eq (fun r => by simp [RingHom.algebraMap_toAlgebra])
  let : IsScalarTower S (S ⊗[R] T) (S ⊗[R] U) :=
    IsScalarTower.of_algebraMap_eq (fun s => by simp [RingHom.algebraMap_toAlgebra])
  have hp : Algebra.IsPushout T U (S ⊗[R] T) (S ⊗[R] U) :=
    (Algebra.IsPushout.comp_iff R T S (S ⊗[R] T) (T := U)).mp inferInstance
  exact ⟨inferInstance, inferInstance, hp⟩
end Tensor

lemma extension_iso_one_tmul
    {R : Type uR} {S : Type uS} {T : Type uT} {U : Type uU}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    (f : R →+* S) (g : R →+* T) (h : S →+* U) (i : T →+* U)
    (comm : h.comp f = i.comp g)
    (M : ModuleCat.{max w uS uT uU} R) (m : M) :
    ((extensionOfScalarsToPullback f g h i comm).obj M).iso.hom
      ((1 : U) ⊗ₜ[S,h] ((1 : S) ⊗ₜ[R,f] m)) =
      (1 : U) ⊗ₜ[T,i] ((1 : T) ⊗ₜ[R,g] m) := by
  have hinv := ((extendScalarsComp.{max w uS uT uU} f h).app M).toLinearEquiv.symm_apply_eq.mpr
    (extendScalarsComp_hom_app_one_tmul.{max w uS uT uU} f h M m).symm
  have heq : (eqToIso (congrArg (ModuleCat.extendScalars.{_, _, max w uS uT uU}) comm)).hom.app M
      ((1 : U) ⊗ₜ[R,h.comp f] m) = (1 : U) ⊗ₜ[R,i.comp g] m := by
    generalize h.comp f = p at comm ⊢
    generalize i.comp g = q at comm ⊢
    subst q
    rfl
  change (extendScalarsComp.{max w uS uT uU} g i).hom.app M
      ((eqToIso (congrArg ModuleCat.extendScalars comm)).hom.app M
        ((extendScalarsComp.{max w uS uT uU} f h).inv.app M _)) = _
  change (extendScalarsComp.{max w uS uT uU} f h).inv.app M
    ((1 : U) ⊗ₜ[S,h] ((1 : S) ⊗ₜ[R,f] m)) = (1 : U) ⊗ₜ[R,h.comp f] m at hinv
  rw [hinv, heq]
  exact extendScalarsComp_hom_app_one_tmul.{max w uS uT uU} g i M m

/-- Two successive scalar extensions are generated by the tensors `1 ⊗ (1 ⊗ m)`. -/
lemma extendScalars_twice_hom_ext
    {R : Type uR} {S : Type uS} {T : Type uT}
    [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T)
    (M : ModuleCat.{max w uR uS uT} R)
    {N : ModuleCat.{max w uR uS uT} T}
    (φ ψ : (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M) ⟶ N)
    (h : ∀ m : M, φ ((1 : T) ⊗ₜ[S,g] ((1 : S) ⊗ₜ[R,f] m)) =
      ψ ((1 : T) ⊗ₜ[S,g] ((1 : S) ⊗ₜ[R,f] m))) : φ = ψ := by
  apply ((ModuleCat.extendRestrictScalarsAdj.{max w uR uS uT} g).homEquiv _ _).injective
  apply ModuleCat.ExtendScalars.hom_ext
  exact h

open Submodule LinearEquiv

noncomputable def quotientTensorEquiv {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] (f : R →+* S) (hf : Function.Surjective f)
    (I : Ideal R) (hI : RingHom.ker f = I) :
    letI : Algebra R S := f.toAlgebra
    (M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R] S ⊗[R] M := by
  letI : Algebra R S := f.toAlgebra
  let u := TensorProduct.mk R S M 1
  have hu : LinearMap.ker u = I • ⊤ := by
    rw [ker_tensorProductMk_of_surjective f hf, hI]
  exact (Submodule.quotEquivOfEq _ _ hu.symm).trans
    (u.quotKerEquivOfSurjective (tensorUnit_surjective f hf M))

lemma quotientTensorEquiv_mk {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] (f : R →+* S) (hf : Function.Surjective f)
    (I : Ideal R) (hI : RingHom.ker f = I) (m : M) :
    letI : Algebra R S := f.toAlgebra
    quotientTensorEquiv f hf I hI (Submodule.Quotient.mk m) = (1 : S) ⊗ₜ[R] m := by
  rfl

end
end MilnorPatching

end
