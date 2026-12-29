module

public import StacksFrontier.RingTheory.MilnorPatching.Relative.Situation

/-!
# Modules over a base change of a ring fibre product — pushout faces and restriction
comparisons

Chunk of `StacksFrontier.RingTheory.MilnorPatching.Relative`: the two pushout faces of the
base-change diagram and the canonical restriction comparisons `C ⊗[D] - ≅ A ⊗[B] -` and
`C ⊗[C'] - ≅ A ⊗[A'] -` with their pure-tensor laws.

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

namespace RelativeModuleFibreProductSituation

variable {base : RingFibreProduct.Situation toBase surjection I}
    (s : RelativeModuleFibreProductSituation (D' := D') base)

set_option backward.isDefEq.respectTransparency false in
public theorem fstPushout : IsPushoutSquare s.BtoD toBase s.DtoC s.AtoC s.DtoC_BtoD := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  let : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
  exact tensorMapPushout (S := D') ({ toBase with commutes' := fun _ => rfl } : B
    →ₐ[base.fibreProduct] A)

set_option backward.isDefEq.respectTransparency false in
public theorem sndPushout : IsPushoutSquare s.A'toC' surjection s.C'toC s.AtoC s.C'toC_A'toC' := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  let : Algebra base.fibreProduct A := (toA (base := base)).toAlgebra
  exact tensorMapPushout (S := D')
    ({ surjection with commutes' := fun r => r.property.symm } : A' →ₐ[base.fibreProduct] A)

/-- The canonical identification of `C ⊗[D] N` with `A ⊗[B] N`. -/
public noncomputable def restrictionFstIso :
    ModuleCat.extendScalars.{_, _, max v uA uA' uB uD'} s.DtoC ⋙
        ModuleCat.restrictScalars s.AtoC ≅
      ModuleCat.restrictScalars s.BtoD ⋙ ModuleCat.extendScalars toBase :=
  pushoutBaseChange.{_, _, _, _, max v uA uA' uB uD'} s.BtoD toBase s.DtoC s.AtoC s.DtoC_BtoD
    (fstPushout s)

/-- The canonical identification of `C ⊗[C'] M'` with `A ⊗[A'] M'`. -/
public noncomputable def restrictionSndIso :
    ModuleCat.extendScalars.{_, _, max v uA uA' uB uD'} s.C'toC ⋙
        ModuleCat.restrictScalars s.AtoC ≅
      ModuleCat.restrictScalars s.A'toC' ⋙ ModuleCat.extendScalars surjection :=
  pushoutBaseChange.{_, _, _, _, max v uA uA' uB uD'} s.A'toC' surjection s.C'toC s.AtoC
    s.C'toC_A'toC' (sndPushout s)

/-- Pure-tensor formula for the inverse of the first restriction comparison. -/
public theorem restrictionFstIso_inv_tmul
    (N : ModuleCat.{max v uA uA' uB uD'} s.D) (a : A) (n : N) :
    s.restrictionFstIso.{uA, uA', uB, uD', v}.inv.app N (a ⊗ₜ[B,toBase] n) = s.AtoC a ⊗ₜ[s.D,s.DtoC]
      n :=
  pushoutBaseChangeIso_inv_tmul.{_, _, _, _, max v uA uA' uB uD'}
    s.BtoD toBase s.DtoC s.AtoC s.DtoC_BtoD (fstPushout s) N a n

/-- Pure-tensor formula for the inverse of the second restriction comparison. -/
public theorem restrictionSndIso_inv_tmul
    (M : ModuleCat.{max v uA uA' uB uD'} s.C') (a : A) (m : M) :
    s.restrictionSndIso.{uA, uA', uB, uD', v}.inv.app M (a ⊗ₜ[A',surjection] m) = s.AtoC a
      ⊗ₜ[s.C',s.C'toC] m :=
  pushoutBaseChangeIso_inv_tmul.{_, _, _, _, max v uA uA' uB uD'}
    s.A'toC' surjection s.C'toC s.AtoC s.C'toC_A'toC' (sndPushout s) M a m

end RelativeModuleFibreProductSituation

end
end MilnorPatching

end
