module

public import StacksFrontier.RingTheory.MilnorPatching.Relative.ExtendedKernel

/-!
# Modules over a base change of a ring fibre product — relative compatible pairs

Chunk of `StacksFrontier.RingTheory.MilnorPatching.Relative`: the glued module
`N ×_{M'/IM'} M'` as relative compatible pairs, and Stacks Tag 08KM — the relative
comparison functor has a right adjoint with invertible counit.

## References

* [Stacks Project, Tag 08KM](https://stacks.math.columbia.edu/tag/08KM)
-/

section

section

open CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings

universe u

namespace MilnorPatching
open ModuleGlueing
@[expose] public section

variable {A A' B D' : Type u} [CommRing A] [CommRing A'] [CommRing B] [CommRing D']
variable {toBase : B →+* A} {surjection : A' →+* A} {I : Ideal A'}
variable {base : RingFibreProduct.Situation toBase surjection I}

/-- The compatible-pairs model of `N ×_{M' / I M'} M'`, expressed using the
gluing isomorphism over `C`. -/
public abbrev RelativeCompatiblePairs
    (s : RelativeModuleFibreProductSituation (D' := D') base)
    (X : RelativeModuleFibreProductSituation.CompatibleModules s) :=
  CompatiblePairs s.DtoC s.C'toC X

end
end MilnorPatching
end
section

namespace MilnorPatching
open ModuleGlueing
open CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings

universe u

variable {A A' B D' : Type u} [CommRing A] [CommRing A'] [CommRing B] [CommRing D']
variable {toBase : B →+* A} {surjection : A' →+* A} {I : Ideal A'}
variable {base : RingFibreProduct.Situation toBase surjection I}

/-- **Stacks Project, Tag 08KM.** In the relative fibre-product situation, extension of
scalars from `D'` to compatible `D`- and `C'`-modules has a right adjoint.  Its value on
`(N, M', φ)` is naturally the fibre product `N ×_{M' / I M'} M'`.  The counit is an
isomorphism, so extending this fibre-product module back to `D` and to `C'` canonically
and naturally recovers `N` and `M'`. -/
@[stacks 08KM]
public theorem relativeCompatiblePairsRightAdjoint_counit_isIso
    (s : RelativeModuleFibreProductSituation (D' := D') base) :
    ∃ (F : RelativeModuleFibreProductSituation.CompatibleModules s ⥤
          ModuleCat.{u} D')
      (e : ∀ X, F.obj X ≃ RelativeCompatiblePairs s X)
      (adj : (letI : Algebra base.fibreProduct D' := s.toD'.toAlgebra
         letI : Algebra base.fibreProduct B := (toBase.pullbackFst surjection).toAlgebra
         letI : Algebra base.fibreProduct A' := (toBase.pullbackSnd surjection).toAlgebra
         letI : Algebra base.fibreProduct A := (toBase.comp (toBase.pullbackFst
           surjection)).toAlgebra
         extensionOfScalarsToTensorProductPullback (D' := D')
           ({ toBase with commutes' := fun _ => rfl } : B →ₐ[base.fibreProduct] A)
           ({ surjection with commutes' := fun r => r.property.symm } : A' →ₐ[base.fibreProduct] A))
             ⊣ F),
      (∀ (L : ModuleCat.{u} D') (X) (h : L ⟶ F.obj X) (l : L),
          (e X (h l)).1.1 =
              ((adj.homEquiv L X).symm h).fst
                ((1 : s.D) ⊗ₜ[D',s.toD] l) ∧
            (e X (h l)).1.2 =
              ((adj.homEquiv L X).symm h).snd
                ((1 : s.C') ⊗ₜ[D',s.toC'] l)) ∧
        IsIso adj.counit := by
  let : Algebra base.fibreProduct D' := s.toD'.toAlgebra
  let : Algebra base.fibreProduct B := (toBase.pullbackFst surjection).toAlgebra
  let : Algebra base.fibreProduct A' := (toBase.pullbackSnd surjection).toAlgebra
  let : Algebra base.fibreProduct A := (toBase.comp (toBase.pullbackFst surjection)).toAlgebra
  apply compatiblePairsRightAdjoint_counit_isIso_of_surjective
    s.DtoC s.C'toC s.toD s.toC' s.relativeSquare_comm
  · exact Algebra.TensorProduct.map_surjective
      (AlgHom.id base.fibreProduct D')
      ({ surjection with commutes' := fun r => r.property.symm } : A' →ₐ[base.fibreProduct] A)
      Function.surjective_id base.surjective_surjection
  · exact s.toRelativePullback_surjective

end MilnorPatching
end

end
