module

public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Trace on a split finite algebra

The linear trace of multiplication in a split finite algebra is the sheet sum.
On constant sections, the raw trace is multiplication by degree, so it can erase
nonzero constant sections when the degree is zero in the coefficient ring.
This example does not extend étale or de Rham trace theory.
-/

@[expose] public section

open scoped BigOperators
namespace StacksFrontier.Examples.SplitAlgebraTrace
variable {R S : Type*} [CommRing R] [Fintype S]

theorem trace_eq_sheet_sum (u : S → R) :
    Algebra.trace R (S → R) u = ∑ i, u i := by
  classical
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace R (Pi.basisFun R S)]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr]
  change u i * ((Pi.basisFun R S) i) i = u i
  simp

theorem trace_replicate (a : R) :
    Algebra.trace R (S → R) (fun _ => a) = (Fintype.card S : R) * a := by
  rw [trace_eq_sheet_sum]
  simp [nsmul_eq_mul]

theorem trace_replicate_eq_zero (h : (Fintype.card S : R) = 0) (a : R) :
    Algebra.trace R (S → R) (fun _ => a) = 0 := by
  rw [trace_replicate, h, zero_mul]

theorem zmod_two_two_sheets_blind :
    Algebra.trace (ZMod 2) (Fin 2 → ZMod 2) (fun _ => 1) = 0 := by
  apply trace_replicate_eq_zero
  change (2 : ZMod 2) = 0
  decide

#print axioms trace_eq_sheet_sum
#print axioms trace_replicate
#print axioms trace_replicate_eq_zero
#print axioms zmod_two_two_sheets_blind
end StacksFrontier.Examples.SplitAlgebraTrace
