module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Finite polynomial witnesses under chart observations

The charts may have different codomains, and no individual chart needs
to be injective. Joint zero reflection on the generated subalgebra suffices.
This file does not supply independence of any particular constants.
-/

open MvPolynomial
namespace StacksFrontier.Finite.PolynomialChartWitness

variable {R A I K : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable {B : K → Type*} [∀ k, CommRing (B k)] [∀ k, Algebra R (B k)]

/-- Restricting names and then observing commutes with polynomial evaluation. -/
public theorem observe_reindex (x : I → A) (obs : ∀ k, A →ₐ[R] B k)
    {J : Type*} (j : J → I) (p : MvPolynomial J R) (k : K) :
    obs k (aeval x (rename j p)) = aeval (fun i => obs k (x (j i))) p := by
  rw [aeval_rename]
  exact DFunLike.congr_fun (comp_aeval (x ∘ j) (obs k)) p

/-- A nonzero relation on a smaller family stays nonzero after adding names,
and evaluates to zero on every compatible chart observation. -/
public theorem finite_relation_observed (x : I → A) (obs : ∀ k, A →ₐ[R] B k)
    {J : Type*} (j : J ↪ I) (p : MvPolynomial J R) (hne : p ≠ 0)
    (hz : aeval (x ∘ j) p = 0) :
    rename j p ≠ 0 ∧ ∀ k, aeval (fun i => obs k (x (j i))) p = 0 := by
  constructor
  · intro h
    exact hne (rename_injective j j.injective (by simpa using h))
  · intro k
    rw [← observe_reindex x obs j p k, aeval_rename, hz, map_zero]

/-- Joint zero reflection on the generated subalgebra makes local chart tests on
finite embeddings equivalent to global algebraic independence. -/
public theorem independence_iff_finite_chart_kernel (x : I → A)
    (obs : ∀ k, A →ₐ[R] B k)
    (reflect : ∀ a ∈ Algebra.adjoin R (Set.range x), (∀ k, obs k a = 0) → a = 0) :
    AlgebraicIndependent R x ↔
      ∀ (n : ℕ) (j : Fin n ↪ I) (p : MvPolynomial (Fin n) R),
        (∀ k, aeval (fun i => obs k (x (j i))) p = 0) → p = 0 := by
  rw [algebraicIndependent_iff]
  constructor
  · intro independent n j p localZero
    have hmem : aeval x (rename j p) ∈ Algebra.adjoin R (Set.range x) := by
      rw [← aeval_range]
      exact ⟨rename j p, rfl⟩
    have hzero := reflect _ hmem (fun k => (observe_reindex x obs j p k).trans (localZero k))
    exact rename_injective j j.injective (by simpa using independent _ hzero)
  · intro localTest p hzero
    obtain ⟨n, j, hj, q, rfl⟩ := exists_fin_rename p
    let e : Fin n ↪ I := ⟨j, hj⟩
    have hq : q = 0 := localTest n e q fun k => by
      rw [← observe_reindex x obs e q k]
      exact (congrArg (obs k) hzero).trans (map_zero _)
    rw [hq, map_zero]

end StacksFrontier.Finite.PolynomialChartWitness

#print axioms StacksFrontier.Finite.PolynomialChartWitness.observe_reindex
#print axioms StacksFrontier.Finite.PolynomialChartWitness.finite_relation_observed
#print axioms StacksFrontier.Finite.PolynomialChartWitness.independence_iff_finite_chart_kernel
