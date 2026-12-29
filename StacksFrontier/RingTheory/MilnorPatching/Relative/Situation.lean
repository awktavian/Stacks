module

public import StacksFrontier.RingTheory.MilnorPatching.Relative.Basic

/-!
# Modules over a base change of a ring fibre product — the situation and its maps

Chunk of `StacksFrontier.RingTheory.MilnorPatching.Relative`: Tag 08KK, the relative
fibre-product situation (the extra ring map `B' → D'`), the three base-change rings `D`, `C'`,
`C` with their structural maps, and the surjectivity of `D' → D ×_C C'` (Tag 08IG).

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

variable {A : Type uA} {A' : Type uA'} {B : Type uB} {D' : Type uD'}
    [CommRing A] [CommRing A'] [CommRing B] [CommRing D']
variable {toBase : B →+* A} {surjection : A' →+* A} {I : Ideal A'}

/-- **Stacks Project, Tag 08KK.** The relative fibre-product situation consists of a
fibre-product square `B' = B ×_A A'` as in Tag 08KH and an additional ring map
`B' → D'`. -/
@[stacks 08KK]
public structure RelativeModuleFibreProductSituation
    (base : RingFibreProduct.Situation toBase surjection I) where
  /-- The additional ring map `B' → D'`. -/
  toD' : base.fibreProduct →+* D'

namespace RelativeModuleFibreProductSituation

variable {base : RingFibreProduct.Situation toBase surjection I}
    (s : RelativeModuleFibreProductSituation (D' := D') base)

/-- The projection `B' → B` from the original fibre product. -/
public abbrev toB : base.fibreProduct →+* B := toBase.pullbackFst surjection

/-- The projection `B' → A'` from the original fibre product. -/
public abbrev toA' : base.fibreProduct →+* A' := toBase.pullbackSnd surjection

/-- The common composite `B' → A`. -/
public abbrev toA : base.fibreProduct →+* A :=
  toBase.comp (toB (base := base))

/-- The base-change ring `D = D' \otimes_{B'} B`. -/
@[reducible] public def D : Type (max uD' uB) :=
  letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  letI : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  TensorProduct base.fibreProduct D' B

/-- The base-change ring `C' = D' \otimes_{B'} A'`. -/
@[reducible] public def C' : Type (max uD' uA') :=
  letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  letI : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  TensorProduct base.fibreProduct D' A'

/-- The base-change ring `C = D' \otimes_{B'} A`. -/
@[reducible] public def C : Type (max uD' uA) :=
  letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  letI : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
  TensorProduct base.fibreProduct D' A

/-- The canonical map `D' → D = D' ⊗_{B'} B`. -/
public noncomputable def toD : D' →+* s.D :=
  letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  letI : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  Algebra.TensorProduct.includeLeftRingHom

/-- The canonical map `D' → C' = D' ⊗_{B'} A'`. -/
public noncomputable def toC' : D' →+* s.C' :=
  letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  letI : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  Algebra.TensorProduct.includeLeftRingHom

/-- The base-changed map `D → C`. -/
public noncomputable def DtoC : s.D →+* s.C :=
  letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  letI : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  letI : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
  let BtoA : B →ₐ[base.fibreProduct] A :=
    { toBase with commutes' := fun _ => rfl }
  (Algebra.TensorProduct.map (AlgHom.id base.fibreProduct D') BtoA).toRingHom

/-- The base-changed map `C' → C`. -/
public noncomputable def C'toC : s.C' →+* s.C :=
  letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  letI : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  letI : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
  let A'toA : A' →ₐ[base.fibreProduct] A :=
    { surjection with
      commutes' := fun x => by
        change surjection ((toA' (base := base)) x) =
          toBase ((toB (base := base)) x)
        exact x.property.symm }
  (Algebra.TensorProduct.map (AlgHom.id base.fibreProduct D') A'toA).toRingHom

/-- The inclusion of the second tensor factor `B → D`. -/
public noncomputable def BtoD : B →+* s.D :=
  letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  letI : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  Algebra.TensorProduct.includeRight.toRingHom

/-- The inclusion of the second tensor factor `A' → C'`. -/
public noncomputable def A'toC' : A' →+* s.C' :=
  letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  letI : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  Algebra.TensorProduct.includeRight.toRingHom

/-- The inclusion of the second tensor factor `A → C`. -/
public noncomputable def AtoC : A →+* s.C :=
  letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  letI : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
  Algebra.TensorProduct.includeRight.toRingHom

/-- The canonical map `D' → D ×_C C'`. -/
public noncomputable def toRelativePullback :
    D' →+* RingHom.pullback s.DtoC s.C'toC :=
  RingHom.codRestrict ((s.toD).prod s.toC') (RingHom.pullback s.DtoC s.C'toC) (fun x => by
    change s.DtoC (s.toD x) = s.C'toC (s.toC' x)
    simp [DtoC, C'toC, toD, toC'])

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map is surjective, as asserted in the footnote of Tag 08KK (Tag 08IG). -/
public theorem toRelativePullback_surjective : Function.Surjective s.toRelativePullback := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  let : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  let : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
  have hc := RingHom.pullback_comm_sq toBase surjection
  have hf : Function.Surjective (toB (base := base)) := by
    intro b
    obtain ⟨a, ha⟩ := base.surjective_surjection (toBase b)
    exact ⟨⟨(b, a), ha.symm⟩, rfl⟩
  have hk : ∀ a : A', surjection a = 0 →
      ∃ r : base.fibreProduct, (toB (base := base)) r = 0 ∧
        (toA' (base := base)) r = a := by
    intro a ha
    exact ⟨⟨(0, a), by simp [ha]⟩, rfl, rfl⟩
  intro z
  have hB (x : s.D) :
      (LinearMap.rTensor D'
        (show B →ₗ[base.fibreProduct] A from
          { toBase with
            map_smul' := fun r b => by
              change toBase (r.val.1 * b) = toBase r.val.1 * toBase b
              exact map_mul _ _ _ }))
        ((TensorProduct.comm base.fibreProduct D' B) x) =
      (TensorProduct.comm base.fibreProduct D' A) (s.DtoC x) := by
    induction x using TensorProduct.inductionOn with
    | tmul d b => simp [DtoC]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  have hA (x : s.C') :
      (LinearMap.rTensor D'
        (show A' →ₗ[base.fibreProduct] A from
          { surjection with
            map_smul' := fun r a => by
              change surjection (r.val.2 * a) = toBase r.val.1 * surjection a
              rw [map_mul]
              exact congrArg (· * surjection a) r.property.symm }))
        ((TensorProduct.comm base.fibreProduct D' A') x) =
      (TensorProduct.comm base.fibreProduct D' A) (s.C'toC x) := by
    induction x using TensorProduct.inductionOn with
    | tmul d a => simp [C'toC]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  obtain ⟨d, hd, ha⟩ := compatibleTensorPairs_surjective (L := D')
    (toB (base := base)) (toA' (base := base)) toBase surjection
    hf base.surjective_surjection hk _ _ (fun _ => rfl) (fun _ => rfl)
    ((TensorProduct.comm base.fibreProduct D' B) z.val.1)
    ((TensorProduct.comm base.fibreProduct D' A') z.val.2)
    (by
      rw [hB, hA]
      exact congrArg (TensorProduct.comm base.fibreProduct D' A) z.property)
  refine ⟨d, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change s.toD d = z.val.1
    apply (TensorProduct.comm base.fibreProduct D' B).injective
    simpa [toD] using hd
  · change s.toC' d = z.val.2
    apply (TensorProduct.comm base.fibreProduct D' A').injective
    simpa [toC'] using ha

/-- The outer square of the base-change diagram commutes. -/
public theorem relativeSquare_comm : s.DtoC.comp s.toD = s.C'toC.comp s.toC' := by
  ext x
  exact (s.toRelativePullback x).property

/-- The category of compatible pairs of modules over
`D = D' \otimes_{B'} B` and `C' = D' \otimes_{B'} A'`, identified over
`C = D' \otimes_{B'} A`. -/
public noncomputable abbrev CompatibleModules : Type (max v uD' uB uA' uA + 1) :=
  CategoricalPullback
    (ModuleCat.extendScalars.{_, _, max v uD' uB uA' uA} s.DtoC)
    (ModuleCat.extendScalars.{_, _, max v uD' uB uA' uA} s.C'toC)

/-- The category of compatible modules over the original square
`B' = B ×_A A'`. -/
public noncomputable abbrev BaseCompatibleModules : Type (max v uB uA' uA + 1) :=
  CategoricalPullback (ModuleCat.extendScalars.{_, _, max v uB uA' uA} toBase)
    (ModuleCat.extendScalars.{_, _, max v uB uA' uA} surjection)

set_option backward.isDefEq.respectTransparency false in
/-- The upper face on the `B` side commutes. -/
public theorem DtoC_BtoD : s.DtoC.comp s.BtoD = s.AtoC.comp toBase := by
  ext b
  simp [DtoC, BtoD, AtoC]

set_option backward.isDefEq.respectTransparency false in
/-- The upper face on the `A'` side commutes. -/
public theorem C'toC_A'toC' : s.C'toC.comp s.A'toC' = s.AtoC.comp surjection := by
  ext a
  simp [C'toC, A'toC', AtoC]

end RelativeModuleFibreProductSituation

end
end MilnorPatching

end
