module

public import StacksFrontier.RingTheory.MilnorPatching.Relative.RestrictionIsos

/-!
# Modules over a base change of a ring fibre product — restriction of compatible pairs

Chunk of `StacksFrontier.RingTheory.MilnorPatching.Relative`: restriction of a compatible pair
to the original square, the lower commuting faces, and the extension-restriction base-change
comparisons with their pure-tensor laws.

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

/-- Restriction of a compatible pair to the original square. -/
public noncomputable def restrictCompatibleModules :
    CompatibleModules.{uA,uA',uB,uD',v} s ⥤
      BaseCompatibleModules.{uA,uA',uB,max v uD'} (toBase := toBase) (surjection := surjection)
        where
  obj X :=
    { fst := (ModuleCat.restrictScalars s.BtoD).obj X.fst
      snd := (ModuleCat.restrictScalars s.A'toC').obj X.snd
      iso := (s.restrictionFstIso.{uA, uA', uB, uD', v}.app X.fst).symm ≪≫
        (ModuleCat.restrictScalars s.AtoC).mapIso X.iso ≪≫
        s.restrictionSndIso.{uA, uA', uB, uD', v}.app X.snd }
  map {X Y} f :=
    { fst := (ModuleCat.restrictScalars s.BtoD).map f.fst
      snd := (ModuleCat.restrictScalars s.A'toC').map f.snd
      w := by
        change (ModuleCat.extendScalars toBase).map
            ((ModuleCat.restrictScalars s.BtoD).map f.fst) ≫
            (s.restrictionFstIso.{uA, uA', uB, uD', v}.inv.app Y.fst ≫
              (ModuleCat.restrictScalars s.AtoC).map Y.iso.hom ≫
              s.restrictionSndIso.{uA, uA', uB, uD', v}.hom.app Y.snd) =
          (s.restrictionFstIso.{uA, uA', uB, uD', v}.inv.app X.fst ≫
            (ModuleCat.restrictScalars s.AtoC).map X.iso.hom ≫
            s.restrictionSndIso.{uA, uA', uB, uD', v}.hom.app X.snd) ≫
            (ModuleCat.extendScalars surjection).map
              ((ModuleCat.restrictScalars s.A'toC').map f.snd)
        rw [← Category.assoc]
        erw [s.restrictionFstIso.{uA, uA', uB, uD', v}.inv.naturality f.fst]
        simp only [Category.assoc, Functor.comp_map]
        rw [← Category.assoc ((ModuleCat.restrictScalars s.AtoC).map
          ((ModuleCat.extendScalars s.DtoC).map f.fst)), ← Functor.map_comp,
          f.w, Functor.map_comp]
        simp only [Category.assoc]
        erw [s.restrictionSndIso.{uA, uA', uB, uD', v}.hom.naturality f.snd]
        rfl }

set_option backward.isDefEq.respectTransparency false in
/-- The lower face on the `B` side commutes. -/
public theorem toD_toD' : s.toD.comp s.toD' = s.BtoD.comp (toB (base := base)) := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  ext r
  exact Algebra.TensorProduct.tmul_one_eq_one_tmul r

set_option backward.isDefEq.respectTransparency false in
/-- The lower face on the `A'` side commutes. -/
public theorem toC'_toD' : s.toC'.comp s.toD' = s.A'toC'.comp (toA' (base := base)) := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  ext r
  exact Algebra.TensorProduct.tmul_one_eq_one_tmul r

/-- Base change on the first component of the functor square. -/
public noncomputable def extensionRestrictionFstIso :
    ModuleCat.extendScalars.{_, _, max v uA uA' uB uD'} s.toD ⋙
        ModuleCat.restrictScalars s.BtoD ≅
      ModuleCat.restrictScalars s.toD' ⋙ ModuleCat.extendScalars (toB (base := base)) := by
  letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  letI : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  exact tensorBaseChange.{_, _, _, max v uA uA' uB uD'} (R := base.fibreProduct) (S := D')
    (T := B)

/-- Base change on the second component of the functor square. -/
public noncomputable def extensionRestrictionSndIso :
    ModuleCat.extendScalars.{_, _, max v uA uA' uB uD'} s.toC' ⋙
        ModuleCat.restrictScalars s.A'toC' ≅
      ModuleCat.restrictScalars s.toD' ⋙ ModuleCat.extendScalars (toA' (base := base)) := by
  letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  letI : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  exact tensorBaseChange.{_, _, _, max v uA uA' uB uD'} (R := base.fibreProduct) (S := D')
    (T := A')

section

set_option maxHeartbeats 1000000 in
-- was section-wide; the statement elaborates tensor base change over `base.fibreProduct`
/-- The first component of inverse base change sends `b ⊗ l` to `(1 ⊗ b) ⊗ l`. -/
public theorem extensionRestrictionFstIso_inv_tmul
    (L : ModuleCat.{max v uA uA' uB uD'} D') (b : B) (l : L) :
    s.extensionRestrictionFstIso.{uA, uA', uB, uD', v}.inv.app L (b ⊗ₜ[base.fibreProduct,toB] l) =
      s.BtoD b ⊗ₜ[D',s.toD] l := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct B := (toB (base := base)).toAlgebra
  exact tensorBaseChange_inv_tmul.{_, _, _, max v uA uA' uB uD'}
    (R := base.fibreProduct) (S := D') (T := B) L b l

set_option maxHeartbeats 1000000 in
-- was section-wide; the statement elaborates tensor base change over `base.fibreProduct`
/-- The second component of inverse base change sends `a' ⊗ l` to `(1 ⊗ a') ⊗ l`. -/
public theorem extensionRestrictionSndIso_inv_tmul
    (L : ModuleCat.{max v uA uA' uB uD'} D') (a : A') (l : L) :
    s.extensionRestrictionSndIso.{uA, uA', uB, uD', v}.inv.app L (a ⊗ₜ[base.fibreProduct,toA'] l) =
      s.A'toC' a ⊗ₜ[D',s.toC'] l := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct A' := (toA' (base := base)).toAlgebra
  exact tensorBaseChange_inv_tmul.{_, _, _, max v uA uA' uB uD'}
    (R := base.fibreProduct) (S := D') (T := A') L a l

end

end RelativeModuleFibreProductSituation

end
end MilnorPatching

end
