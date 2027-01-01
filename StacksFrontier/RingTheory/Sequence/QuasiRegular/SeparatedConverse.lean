module

public import StacksFrontier.RingTheory.Sequence.QuasiRegular.NonNoetherianLocal

/-!
# When a quasi-regular element is regular

For one element `f` the gap between quasi-regularity and regularity is exactly the `f`-torsion
lying in `⋂ n, f^n M`. An `M`-quasi-regular element has all of its torsion there, so it is a
nonzerodivisor on `M` if and only if that intersection has no `f`-torsion. Over a local Noetherian
ring the intersection vanishes by Krull's theorem, which is Stacks 061S in length one; in the
square-zero extension of
`RingTheory.Sequence.exists_isLocalRing_isQuasiRegular_not_isWeaklyRegular` it does not.

## Main results

* `RingTheory.Sequence.IsQuasiRegular.mem_iInf_of_smul_eq_zero`: the torsion of a quasi-regular
  element lies in `⋂ n, f^n M`.
* `RingTheory.Sequence.isWeaklyRegular_singleton_iff_isQuasiRegular_and`: `f` is regular on `M` if
  and only if it is quasi-regular and `⋂ n, f^n M` has no `f`-torsion.
* `RingTheory.Sequence.isWeaklyRegular_singleton_iff_isQuasiRegular_of_iInf_eq_bot`: the two
  notions agree for one element whose adic filtration on `M` is separated.

## References

* [Stacks Project, Tag 061S](https://stacks.math.columbia.edu/tag/061S)
* [Stacks Project, Tag 061T](https://stacks.math.columbia.edu/tag/061T)
-/

@[expose] public section

open scoped Pointwise

namespace RingTheory.Sequence

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {f : R}

/-- The `f`-torsion of `M` lies in every `f^n M` when `f` is `M`-quasi-regular. -/
theorem IsQuasiRegular.mem_iInf_of_smul_eq_zero (h : IsQuasiRegular M [f]) {x : M}
    (hx : f • x = 0) : x ∈ ⨅ n : ℕ, f ^ n • (⊤ : Submodule R M) := by
  rw [isQuasiRegular_singleton_iff] at h
  refine (Submodule.mem_iInf _).mpr fun n => ?_
  rw [Submodule.mem_smul_pointwise_iff_exists]
  induction n with
  | zero => exact ⟨x, Submodule.mem_top, by simp⟩
  | succ n ih =>
    obtain ⟨y, -, rfl⟩ := ih
    -- `f^(n+1) y = 0 = f^(n+2) 0`, so `y ∈ fM`.
    obtain ⟨z, rfl⟩ := h (n + 1) y 0 (by rw [pow_succ', mul_smul, hx, smul_zero])
    exact ⟨z, Submodule.mem_top, by rw [pow_succ, mul_smul]⟩

/-- **The exact gap between quasi-regular and regular, for one element.** The element `f` is a
nonzerodivisor on `M` if and only if it is `M`-quasi-regular and `⋂ n, f^n M` has no nonzero
element killed by `f`. -/
theorem isWeaklyRegular_singleton_iff_isQuasiRegular_and :
    IsWeaklyRegular M [f] ↔ IsQuasiRegular M [f] ∧
      ∀ x ∈ ⨅ n : ℕ, f ^ n • (⊤ : Submodule R M), f • x = 0 → x = 0 := by
  refine ⟨fun h => ⟨h.isQuasiRegular, fun x _ hx => ?_⟩, fun h => ?_⟩
  · exact isSMulRegular_iff_right_eq_zero_of_smul.mp ((isWeaklyRegular_singleton_iff M f).mp h)
      x hx
  · exact (isWeaklyRegular_singleton_iff M f).mpr
      (isSMulRegular_iff_right_eq_zero_of_smul.mpr fun x hx =>
        h.2 x (h.1.mem_iInf_of_smul_eq_zero hx) hx)

/-- For an element whose adic filtration on `M` is separated, quasi-regular and weakly regular
are the same. -/
theorem isWeaklyRegular_singleton_iff_isQuasiRegular_of_iInf_eq_bot
    (hbot : (⨅ n : ℕ, f ^ n • (⊤ : Submodule R M)) = ⊥) :
    IsWeaklyRegular M [f] ↔ IsQuasiRegular M [f] :=
  isWeaklyRegular_singleton_iff_isQuasiRegular_and.trans
    (and_iff_left fun x hx _ => by simpa [hbot] using hx)

end RingTheory.Sequence

end
