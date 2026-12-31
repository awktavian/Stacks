module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import StacksFrontier.AlgebraicGeometry.GroupScheme.UnramifiedTranslation
public import StacksFrontier.AlgebraicGeometry.ProjectiveLine.Complement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shear Transport, Hodge Ghosts, Artin Shear-Pin Rigidity, and 4D Hodge-Star Saturation

This module unifies Stacks' algebraic-geometry shear automorphisms — the graded shear
`gradedShear` and degree-zero localization shear `awayShearEquiv` on
`Stacks.ProjectiveLine.grading k` (matching `Stacks.ProjectiveLine.PicardComplement`, isolated
here over `StacksFrontier.AlgebraicGeometry.ProjectiveLine.Complement` because
`PicardComplement`'s `OpenUFD` dependency chain hits the pre-existing Lean 4.35 `ULift.ext`
mismatch in `Spaces/QuasicoherentGrothendieck.lean:114` and
`Stacks/Quasicoherent/SectionUniverseLiftColimits.lean:144`) together with
`AlgebraicGeometry.grpShear` / `AlgebraicGeometry.isIso_grpShear` from
`StacksFrontier.AlgebraicGeometry.GroupScheme.UnramifiedTranslation` — with four sharp
invariance and optimality principles:

1. **Algebraic shear transport of graded rings and Hodge ghosts (§1)**:
   An element `x` of an integral abelian carrier `A` is a *torsion Hodge ghost* (`isGhost x`)
   when a nonzero integer annihilates it, equivalently `x ∈ Submodule.torsion ℤ A`. Every
   additive or ring equivalence — and in particular `gradedShear c` on `k[T₀, T₁]` and
   `awayShearEquiv c` on degree-zero localizations
   `HomogeneousLocalization.Away (Stacks.ProjectiveLine.grading k) g` — transports
   `Submodule.torsion ℤ _` bijectively (`ℤ`-linear equivalence) and preserves rational-cohomology
   invisibility (`map_eq_zero_of_isGhost`). In characteristic `0`, `k[T₀, T₁]` is ghost-free
   (`Submodule.torsion ℤ _ = ⊥`); in positive characteristic `p`, it is ghost-full
   (`Submodule.torsion ℤ _ = ⊤`). For group schemes over `S`, `AlgebraicGeometry.grpShear`
   and `AlgebraicGeometry.grpHomShear` promote to canonical isomorphisms intertwining
   `AlgebraicGeometry.grpHomGraph`.
2. **Rational `(p, p)` cycle-class ghost exactness criterion (§2)**:
   For any `ℚ`-linear cycle-class map `cl : Z →ₗ[ℚ] H` into a finite-dimensional rational
   `(p, p)` cohomology carrier `H`, the rational ghost cokernel `RationalGhost cl := H ⧸ range cl`
   obeys `Subsingleton (RationalGhost cl) ↔ Function.Surjective cl` and the rank-nullity
   two-sided dimension pin `0 ≤ finrank ℚ (RationalGhost cl) ≤ finrank ℚ H`, with exact
   endpoint characterizations `finrank = 0 ↔ Surjective cl` and `finrank = finrank H ↔ cl = 0`,
   explicit extremal witnesses at both endpoints, and invariance under `ℚ`-linear automorphisms.
   This pins the linear-algebraic obstruction space without asserting surjectivity of any
   geometric cycle-class map: the general smooth projective Hodge Conjecture for `p ≥ 2`
   remains open.
3. **Artin shear-pin rigidity and projective-line `SL(2)` braiding (§3)**:
   Over any field `K`, the upper and lower `SL(2)` shear maps `shearA a` and `splitLower b`
   satisfy the Artin braid relation `shearA a ∘ splitLower b ∘ shearA a =
   splitLower b ∘ shearA a ∘ splitLower b` if and only if `(a = 0 ∧ b = 0) ∨ a * b = -1`,
   and for any nontrivial pair (`a ≠ 0 ∨ b ≠ 0`) if and only if `a * b = -1`. On `k[T₀, T₁]`,
   `gradedShear c` is exact pullback along `shearA c`, and pairs with the lower graded shear
   `gradedLowerShear b` to satisfy the identical Artin rigidity law.
4. **4D Hodge-star wedge saturation pin (§4)**:
   On the 6-dimensional real space `Form4D` of 2-forms on `ℝ⁴`, the Hodge star involution
   `star4D` splits every form into self-dual and anti-self-dual parts with
   `energy x = energy (selfDualPart x) + energy (antiSelfDualPart x)` and
   `wedge x = energy (selfDualPart x) - energy (antiSelfDualPart x)`. This certifies the
   sharp two-sided pin `-energy x ≤ wedge x ≤ energy x`, with exact equality characterizations
   `wedge x = energy x ↔ IsSelfDual x` and `wedge x = -energy x ↔ IsAntiSelfDual x`, plus
   explicit nonzero self-dual, anti-self-dual, and strict-interior witnesses.
-/

@[expose] public noncomputable section

namespace StacksFrontier.AlgebraicGeometry.ShearHodgeGhostCompass

open CategoryTheory Matrix Stacks.ProjectiveLine

/-! ## §1. Algebraic Shear Transport of Graded Rings, Group-Scheme Shears, and Hodge Ghosts -/

section TorsionGhosts

variable {A B V : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup V]

/-- **Torsion Hodge ghost (carrier level)**: an element `x` of an integral abelian carrier `A`
is a ghost when some nonzero integer kills it (finite additive order). -/
def isGhost (x : A) : Prop :=
  ∃ m : ℤ, m ≠ 0 ∧ m • x = 0

/-- The torsion ghost submodule of an integral carrier `A`, definitionally Mathlib's
`Submodule.torsion ℤ A`. -/
abbrev ghostSubmodule (A : Type*) [AddCommGroup A] : Submodule ℤ A :=
  Submodule.torsion ℤ A

/-- A nonzero integer annihilator certifies that a class is a torsion ghost. -/
theorem isGhost_of_zsmul_eq_zero {m : ℤ} (hm : m ≠ 0) {x : A} (h : m • x = 0) : isGhost x :=
  ⟨m, hm, h⟩

/-- Over `ℤ`, the ghost predicate coincides with membership in `Submodule.torsion ℤ A`. -/
theorem isGhost_iff_mem_torsion (x : A) : isGhost x ↔ x ∈ Submodule.torsion ℤ A := by
  constructor
  · rintro ⟨m, hm, hmx⟩
    exact ⟨⟨m, mem_nonZeroDivisors_of_ne_zero hm⟩, hmx⟩
  · rintro ⟨⟨m, hm⟩, hmx⟩
    exact ⟨m, mem_nonZeroDivisors_iff_ne_zero.mp hm, hmx⟩

/-- **Rational-cohomology invisibility**: every `ℤ`-linear map from an integral carrier `A`
into any `ℚ`-vector space `V` annihilates every torsion ghost. -/
theorem map_eq_zero_of_isGhost [Module ℚ V] (f : A →ₗ[ℤ] V) {x : A} (hx : isGhost x) :
    f x = 0 := by
  obtain ⟨m, hm, hmx⟩ := hx
  have hz : (m : ℤ) • f x = 0 := by
    have h1 := congrArg f hmx
    rwa [map_zsmul, map_zero] at h1
  have hr : (m : ℚ) • f x = 0 := by rwa [Int.cast_smul_eq_zsmul]
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hkey : f x = ((m : ℚ)⁻¹ * (m : ℚ)) • f x := by
    rw [inv_mul_cancel₀ hmq, one_smul]
  rw [hkey, ← smul_smul, hr, smul_zero]

/-- Contrapositive detection test: a class seen by any `ℚ`-linear invariant is not a ghost. -/
theorem not_isGhost_of_map_ne_zero [Module ℚ V] (f : A →ₗ[ℤ] V) {x : A} (hx : f x ≠ 0) :
    ¬ isGhost x :=
  fun h => hx (map_eq_zero_of_isGhost f h)

/-- Every additive homomorphism sends torsion ghosts to torsion ghosts. -/
theorem isGhost_map_of_addMonoidHom (φ : A →+ B) {x : A} (hx : isGhost x) : isGhost (φ x) := by
  obtain ⟨m, hm, hmx⟩ := hx
  exact ⟨m, hm, by rw [← map_zsmul, hmx, map_zero]⟩

/-- Every additive equivalence preserves torsion ghosts in both directions. -/
theorem isGhost_iff_of_addEquiv (e : A ≃+ B) (x : A) : isGhost (e x) ↔ isGhost x :=
  ⟨fun h => by
    have h' := isGhost_map_of_addMonoidHom e.symm.toAddMonoidHom h
    simpa only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply] using h',
   fun h => isGhost_map_of_addMonoidHom e.toAddMonoidHom h⟩

/-- Every additive equivalence transports `Submodule.torsion ℤ A` bijectively as a `ℤ`-linear
equivalence onto `Submodule.torsion ℤ B`. -/
def torsionEquivOfAddEquiv (e : A ≃+ B) :
    Submodule.torsion ℤ A ≃ₗ[ℤ] Submodule.torsion ℤ B where
  toFun x := ⟨e x.1, (isGhost_iff_mem_torsion _).mp
    ((isGhost_iff_of_addEquiv e x.1).mpr ((isGhost_iff_mem_torsion _).mpr x.2))⟩
  invFun y := ⟨e.symm y.1, (isGhost_iff_mem_torsion _).mp
    ((isGhost_iff_of_addEquiv e (e.symm y.1)).mp (by
      simpa only [AddEquiv.apply_symm_apply] using (isGhost_iff_mem_torsion _).mpr y.2))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (e.map_add x.1 y.1)
  map_smul' m x := Subtype.ext (map_zsmul e m x.1)

/-- Transporting along an additive equivalence preserves rational-cohomology invisibility. -/
theorem map_addEquiv_eq_zero_of_isGhost [Module ℚ V] (e : A ≃+ B) (f : B →ₗ[ℤ] V)
    {x : A} (hx : isGhost x) : f (e x) = 0 :=
  map_eq_zero_of_isGhost f ((isGhost_iff_of_addEquiv e x).mpr hx)

end TorsionGhosts

section RingEquivTransport

variable {R S V : Type*} [Ring R] [Ring S] [AddCommGroup V]

/-- Every ring equivalence preserves torsion ghosts in both directions. -/
theorem isGhost_iff_of_ringEquiv (e : R ≃+* S) (x : R) : isGhost (e x) ↔ isGhost x :=
  isGhost_iff_of_addEquiv e.toAddEquiv x

/-- Every ring equivalence transports `Submodule.torsion ℤ R` bijectively onto
`Submodule.torsion ℤ S`. -/
def torsionEquivOfRingEquiv (e : R ≃+* S) :
    Submodule.torsion ℤ R ≃ₗ[ℤ] Submodule.torsion ℤ S :=
  torsionEquivOfAddEquiv e.toAddEquiv

/-- Evaluating `torsionEquivOfRingEquiv` agrees with the underlying ring equivalence. -/
@[simp]
theorem torsionEquivOfRingEquiv_apply (e : R ≃+* S) (x : Submodule.torsion ℤ R) :
    (torsionEquivOfRingEquiv e x : S) = e x.1 :=
  rfl

/-- Transporting a torsion ghost along any ring equivalence leaves it invisible to every
`ℚ`-linear cohomology carrier. -/
theorem map_ringEquiv_eq_zero_of_isGhost [Module ℚ V] (e : R ≃+* S) (f : S →ₗ[ℤ] V)
    {x : R} (hx : isGhost x) : f (e x) = 0 :=
  map_eq_zero_of_isGhost f ((isGhost_iff_of_ringEquiv e x).mpr hx)

end RingEquivTransport

section ProjectiveLineShearTransport

universe u

variable {k : Type u} [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The upper projective-line shear of `k[T₀, T₁]`: `T₀ ↦ T₀ + c T₁`, `T₁ ↦ T₁`
(matching `Stacks.ProjectiveLine.shear`). -/
def shear (c : k) : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1, MvPolynomial.X 1]

/-- `shear c` sends `T₀` to `T₀ + c T₁`. -/
@[simp]
theorem shear_X_zero (c : k) :
    shear c (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 := by
  simp [shear]

/-- `shear c` fixes `T₁`. -/
@[simp]
theorem shear_X_one (c : k) : shear c (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [shear]

/-- `shear c` fixes scalar polynomials `C d`. -/
@[simp]
theorem shear_C (c d : k) : shear c (MvPolynomial.C d) = MvPolynomial.C d :=
  (shear c).commutes d

/-- `shear (-c)` is the left inverse of `shear c`. -/
theorem shear_comp_shear (c : k) :
    (shear (-c)).comp (shear c) = AlgHom.id k (MvPolynomial (Fin 2) k) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i <;> simp

/-- `shear (-c)` undoes `shear c`. -/
theorem shear_shear (c : k) (g : MvPolynomial (Fin 2) k) : shear (-c) (shear c g) = g := by
  simpa using AlgHom.congr_fun (shear_comp_shear c) g

/-- `shear c` undoes `shear (-c)`. -/
theorem shear_neg_shear (c : k) (g : MvPolynomial (Fin 2) k) : shear c (shear (-c) g) = g := by
  simpa using shear_shear (-c) g

/-- `shear c` preserves total-degree homogeneity. -/
theorem isHomogeneous_shear (c : k) {n : ℕ} {g : MvPolynomial (Fin 2) k}
    (hg : g.IsHomogeneous n) : (shear c g).IsHomogeneous n := by
  have h1 : ∀ i, (![MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1,
      MvPolynomial.X (1 : Fin 2)] i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact (MvPolynomial.isHomogeneous_X k (0 : Fin 2)).add
        (MvPolynomial.isHomogeneous_C_mul_X c (1 : Fin 2))
    · exact MvPolynomial.isHomogeneous_X k (1 : Fin 2)
  have h2 := hg.aeval ![MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1,
    MvPolynomial.X (1 : Fin 2)] h1
  rwa [one_mul] at h2

/-- The graded shear on `Stacks.ProjectiveLine.grading k`
(matching `Stacks.ProjectiveLine.gradedShear`). -/
def gradedShear (c : k) :
    Stacks.ProjectiveLine.grading k →+*ᵍ Stacks.ProjectiveLine.grading k where
  __ := (shear c).toRingHom
  map_mem hx := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (isHomogeneous_shear c ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx))

/-- `gradedShear c` agrees pointwise with `shear c`. -/
@[simp]
theorem gradedShear_apply (c : k) (g : MvPolynomial (Fin 2) k) :
    gradedShear c g = shear c g :=
  rfl

/-- The linear form `T₀ - c T₁` (matching `Stacks.ProjectiveLine.linearForm`). -/
def linearForm (c : k) : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1

/-- `shear (-c)` sends `T₀` to `linearForm c`. -/
theorem shear_neg_X_zero (c : k) : shear (-c) (MvPolynomial.X 0) = linearForm c := by
  rw [shear_X_zero, linearForm, map_neg, neg_mul, ← sub_eq_add_neg]

/-- If `shear c g = h`, then `gradedShear c` carries powers of `g` into powers of `h`. -/
theorem powers_le_comap_gradedShear (c : k) {g h : MvPolynomial (Fin 2) k}
    (hgh : shear c g = h) :
    Submonoid.powers g ≤ (Submonoid.powers h).comap (gradedShear c) := by
  rintro x ⟨n, rfl⟩
  exact ⟨n, by rw [gradedShear_apply, map_pow, hgh]⟩

/-- Mutually inverse graded shears induce mutually inverse maps on degree-zero localizations. -/
theorem map_gradedShear_map_gradedShear (c c' : k)
    (hcc : ∀ y : MvPolynomial (Fin 2) k, shear c' (shear c y) = y)
    {g h : MvPolynomial (Fin 2) k}
    (h₁ : Submonoid.powers g ≤ (Submonoid.powers h).comap (gradedShear c))
    (h₂ : Submonoid.powers h ≤ (Submonoid.powers g).comap (gradedShear c'))
    (x : HomogeneousLocalization.Away (Stacks.ProjectiveLine.grading k) g) :
    HomogeneousLocalization.map (gradedShear c') h₂
        (HomogeneousLocalization.map (gradedShear c) h₁ x) = x := by
  obtain ⟨z, rfl⟩ := HomogeneousLocalization.mk_surjective x
  refine HomogeneousLocalization.val_injective _ ?_
  rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.map_mk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  congr 1
  · exact hcc _
  · exact Subtype.ext (hcc _)

/-- **Degree-zero localization shear equivalence** on `Stacks.ProjectiveLine.grading k`
(matching `Stacks.ProjectiveLine.awayShearEquiv`). -/
def awayShearEquiv (c : k) {g h : MvPolynomial (Fin 2) k} (hgh : shear c g = h) :
    HomogeneousLocalization.Away (Stacks.ProjectiveLine.grading k) g ≃+*
      HomogeneousLocalization.Away (Stacks.ProjectiveLine.grading k) h :=
  have h₁ : Submonoid.powers g ≤ (Submonoid.powers h).comap (gradedShear c) :=
    powers_le_comap_gradedShear c hgh
  have h₂ : Submonoid.powers h ≤ (Submonoid.powers g).comap (gradedShear (-c)) :=
    powers_le_comap_gradedShear (-c) (by rw [← hgh, shear_shear])
  { toFun := HomogeneousLocalization.map (gradedShear c) h₁
    invFun := HomogeneousLocalization.map (gradedShear (-c)) h₂
    left_inv := map_gradedShear_map_gradedShear c (-c) (shear_shear c) h₁ h₂
    right_inv := map_gradedShear_map_gradedShear (-c) c (shear_neg_shear c) h₂ h₁
    map_mul' := (HomogeneousLocalization.map (gradedShear c) h₁).map_mul
    map_add' := (HomogeneousLocalization.map (gradedShear c) h₁).map_add }

/-- The graded shear `gradedShear c` packaged as a ring automorphism of `k[T₀, T₁]`,
with inverse `gradedShear (-c)`. -/
def shearRingEquiv (c : k) : MvPolynomial (Fin 2) k ≃+* MvPolynomial (Fin 2) k where
  toFun := gradedShear c
  invFun := gradedShear (-c)
  left_inv g := shear_shear c g
  right_inv g := shear_neg_shear c g
  map_mul' := (gradedShear c).map_mul
  map_add' := (gradedShear c).map_add

/-- `shearRingEquiv c` coincides pointwise with `gradedShear c`. -/
@[simp]
theorem shearRingEquiv_apply (c : k) (g : MvPolynomial (Fin 2) k) :
    shearRingEquiv c g = gradedShear c g :=
  rfl

/-- **Graded-shear bijective transport of the torsion ghost submodule** on `k[T₀, T₁]`. -/
def gradedShearTorsionEquiv (c : k) :
    Submodule.torsion ℤ (MvPolynomial (Fin 2) k) ≃ₗ[ℤ]
      Submodule.torsion ℤ (MvPolynomial (Fin 2) k) :=
  torsionEquivOfRingEquiv (shearRingEquiv c)

/-- `gradedShearTorsionEquiv c` acts as `gradedShear c` on elements. -/
@[simp]
theorem gradedShearTorsionEquiv_apply (c : k)
    (x : Submodule.torsion ℤ (MvPolynomial (Fin 2) k)) :
    (gradedShearTorsionEquiv c x : MvPolynomial (Fin 2) k) = gradedShear c x.1 :=
  torsionEquivOfRingEquiv_apply (shearRingEquiv c) x

/-- `gradedShear c` preserves torsion ghosts in both directions. -/
theorem gradedShear_isGhost_iff (c : k) (g : MvPolynomial (Fin 2) k) :
    isGhost (gradedShear c g) ↔ isGhost g :=
  isGhost_iff_of_ringEquiv (shearRingEquiv c) g

/-- `gradedShear c` preserves rational-cohomology invisibility. -/
theorem map_gradedShear_eq_zero_of_isGhost {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c : k) (f : MvPolynomial (Fin 2) k →ₗ[ℤ] V) {g : MvPolynomial (Fin 2) k} (hg : isGhost g) :
    f (gradedShear c g) = 0 :=
  map_ringEquiv_eq_zero_of_isGhost (shearRingEquiv c) f hg

/-- **Degree-zero localization shear transport of the torsion ghost submodule**:
`awayShearEquiv c hgh` transports `Submodule.torsion ℤ _` bijectively between the function rings
of the standard opens `D₊(g)` and `D₊(h)`. -/
def awayShearTorsionEquiv (c : k) {g h : MvPolynomial (Fin 2) k} (hgh : shear c g = h) :
    Submodule.torsion ℤ (HomogeneousLocalization.Away (Stacks.ProjectiveLine.grading k) g) ≃ₗ[ℤ]
      Submodule.torsion ℤ (HomogeneousLocalization.Away (Stacks.ProjectiveLine.grading k) h) :=
  torsionEquivOfRingEquiv (awayShearEquiv c hgh)

/-- `awayShearTorsionEquiv` acts as `awayShearEquiv` on elements. -/
@[simp]
theorem awayShearTorsionEquiv_apply (c : k) {g h : MvPolynomial (Fin 2) k} (hgh : shear c g = h)
    (x : Submodule.torsion ℤ
      (HomogeneousLocalization.Away (Stacks.ProjectiveLine.grading k) g)) :
    (awayShearTorsionEquiv c hgh x :
      HomogeneousLocalization.Away (Stacks.ProjectiveLine.grading k) h) =
      awayShearEquiv c hgh x.1 :=
  torsionEquivOfRingEquiv_apply (awayShearEquiv c hgh) x

/-- `awayShearEquiv` preserves torsion ghosts in both directions. -/
theorem awayShearEquiv_isGhost_iff (c : k) {g h : MvPolynomial (Fin 2) k} (hgh : shear c g = h)
    (x : HomogeneousLocalization.Away (Stacks.ProjectiveLine.grading k) g) :
    isGhost (awayShearEquiv c hgh x) ↔ isGhost x :=
  isGhost_iff_of_ringEquiv (awayShearEquiv c hgh) x

/-- `awayShearEquiv` preserves rational-cohomology invisibility. -/
theorem map_awayShearEquiv_eq_zero_of_isGhost {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c : k) {g h : MvPolynomial (Fin 2) k} (hgh : shear c g = h)
    (f : HomogeneousLocalization.Away (Stacks.ProjectiveLine.grading k) h →ₗ[ℤ] V)
    {x : HomogeneousLocalization.Away (Stacks.ProjectiveLine.grading k) g} (hx : isGhost x) :
    f (awayShearEquiv c hgh x) = 0 :=
  map_ringEquiv_eq_zero_of_isGhost (awayShearEquiv c hgh) f hx

/-- **Two-sided characteristic dichotomy (characteristic zero — ghost-free)**:
over a characteristic-zero field `k`, the only torsion ghost of `k[T₀, T₁]` is `0`. -/
theorem isGhost_mvPolynomial_iff_eq_zero [CharZero k] (g : MvPolynomial (Fin 2) k) :
    isGhost g ↔ g = 0 := by
  constructor
  · rintro ⟨m, hm, hmg⟩
    have hmc : (m : MvPolynomial (Fin 2) k) = MvPolynomial.C (m : k) := by
      simp only [map_intCast]
    have hmul : MvPolynomial.C (m : k) * g = 0 := by
      rwa [zsmul_eq_mul, hmc] at hmg
    have hCne : MvPolynomial.C (m : k) ≠ (0 : MvPolynomial (Fin 2) k) := by
      intro h0
      have hk0 : (m : k) = 0 := MvPolynomial.C_injective (Fin 2) k (by rwa [map_zero])
      exact hm (Int.cast_eq_zero.mp hk0)
    exact (mul_eq_zero.mp hmul).resolve_left hCne
  · rintro rfl
    exact ⟨1, one_ne_zero, smul_zero 1⟩

/-- **Two-sided characteristic dichotomy (positive characteristic — ghost-full)**:
over a field `k` of characteristic `p > 0`, every element of `k[T₀, T₁]` is a torsion ghost,
and is therefore annihilated by every `ℤ`-linear map into any `ℚ`-vector space. -/
theorem isGhost_mvPolynomial_of_charP (p : ℕ) [CharP k p] (hp : p ≠ 0)
    (g : MvPolynomial (Fin 2) k) : isGhost g := by
  refine ⟨(p : ℤ), Int.natCast_ne_zero.mpr hp, ?_⟩
  rw [zsmul_eq_mul, Int.cast_natCast]
  have hp0 : (p : MvPolynomial (Fin 2) k) = 0 := by
    rw [← map_natCast MvPolynomial.C p, CharP.cast_eq_zero, map_zero]
  rw [hp0, zero_mul]

/-- In characteristic `0`, `Submodule.torsion ℤ (k[T₀, T₁]) = ⊥`. -/
theorem torsion_mvPolynomial_eq_bot [CharZero k] :
    Submodule.torsion ℤ (MvPolynomial (Fin 2) k) = ⊥ := by
  ext g
  simp only [Submodule.mem_bot, ← isGhost_iff_mem_torsion, isGhost_mvPolynomial_iff_eq_zero]

/-- In positive characteristic `p`, `Submodule.torsion ℤ (k[T₀, T₁]) = ⊤`. -/
theorem torsion_mvPolynomial_eq_top (p : ℕ) [CharP k p] (hp : p ≠ 0) :
    Submodule.torsion ℤ (MvPolynomial (Fin 2) k) = ⊤ := by
  ext g
  simp only [Submodule.mem_top, iff_true, ← isGhost_iff_mem_torsion]
  exact isGhost_mvPolynomial_of_charP p hp g

end ProjectiveLineShearTransport

section GroupSchemeShearTransport

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

variable {S : AlgebraicGeometry.Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H]

/-- The group-scheme shear `(g, x) ↦ (g, g x)` promoted to a categorical isomorphism in
`Over S`, consuming `AlgebraicGeometry.isIso_grpShear`. -/
def grpShearIso : G ⊗ G ≅ G ⊗ G :=
  @asIso _ _ _ _ (AlgebraicGeometry.grpShear (G := G)) (AlgebraicGeometry.isIso_grpShear (G := G))

/-- The graph-twisted group-scheme shear `(g, h) ↦ (g, f(g) h)` promoted to a categorical
isomorphism in `Over S`, consuming `AlgebraicGeometry.isIso_grpHomShear`. -/
def grpHomShearIso (f : G ⟶ H) : G ⊗ H ≅ G ⊗ H :=
  @asIso _ _ _ _ (AlgebraicGeometry.grpHomShear f) (AlgebraicGeometry.isIso_grpHomShear f)

/-- For any multiplicative group-scheme homomorphism `f : G ⟶ H`, the shear isomorphisms
`grpShearIso` and `grpHomShearIso f` intertwine `AlgebraicGeometry.grpHomGraph f`. -/
theorem grpShearIso_hom_comp_grpHomGraph (f : G ⟶ H)
    (hf : (fst G G * snd G G) ≫ f = (fst G G ≫ f) * (snd G G ≫ f)) :
    grpShearIso.hom ≫ AlgebraicGeometry.grpHomGraph f =
      AlgebraicGeometry.grpHomGraph f ≫ (grpHomShearIso f).hom :=
  AlgebraicGeometry.grpShear_comp_grpHomGraph f hf

/-- Convert an isomorphism in `AddCommGrpCat` into an additive equivalence of its carriers. -/
def addEquivOfAddCommGrpCatIso {X Y : AddCommGrpCat.{u}} (e : X ≅ Y) : X ≃+ Y where
  toFun := e.hom.hom
  invFun := e.inv.hom
  left_inv x := by
    have h := congrArg (fun f : X ⟶ X => f.hom x) e.hom_inv_id
    simpa only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_id, AddMonoidHom.comp_apply,
      AddMonoidHom.id_apply] using h
  right_inv y := by
    have h := congrArg (fun f : Y ⟶ Y => f.hom y) e.inv_hom_id
    simpa only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_id, AddMonoidHom.comp_apply,
      AddMonoidHom.id_apply] using h
  map_add' := e.hom.hom.map_add

/-- Any contravariant `AddCommGrpCat`-valued cohomological functor on `Over S` maps
`AlgebraicGeometry.grpShear` to a `ℤ`-linear automorphism of the torsion ghost submodule. -/
def grpShearCohomologyTorsionEquiv (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Submodule.torsion ℤ (F.obj (Opposite.op (G ⊗ G))) ≃ₗ[ℤ]
      Submodule.torsion ℤ (F.obj (Opposite.op (G ⊗ G))) :=
  torsionEquivOfAddEquiv (addEquivOfAddCommGrpCatIso (F.mapIso (grpShearIso (G := G)).op))

/-- Any covariant `AddCommGrpCat`-valued invariant on `Over S` maps
`AlgebraicGeometry.grpHomShear f` to a `ℤ`-linear automorphism of the torsion ghost submodule. -/
def grpHomShearTorsionEquiv (f : G ⟶ H) (F : Over S ⥤ AddCommGrpCat.{u}) :
    Submodule.torsion ℤ (F.obj (G ⊗ H)) ≃ₗ[ℤ] Submodule.torsion ℤ (F.obj (G ⊗ H)) :=
  torsionEquivOfAddEquiv (addEquivOfAddCommGrpCatIso (F.mapIso (grpHomShearIso f)))

end GroupSchemeShearTransport

/-! ## §2. Rational `(p, p)` Cycle-Class Ghost Exactness Criterion -/

section RationalGhostCriterion

variable {Z H H' : Type*}
variable [AddCommGroup Z] [Module ℚ Z]
variable [AddCommGroup H] [Module ℚ H]
variable [AddCommGroup H'] [Module ℚ H']

/-- **Rational `(p, p)` ghost cokernel**: for a `ℚ`-linear cycle-class map `cl : Z →ₗ[ℚ] H`
into a rational `(p, p)` cohomology carrier `H`, `RationalGhost cl := H ⧸ range cl` measures
the rational Hodge classes not hit by algebraic cycles.

Note on scope: this is the linear-algebraic cokernel criterion. The geometric Hodge Conjecture
for general smooth projective complex varieties in codimension `p ≥ 2` remains open. -/
abbrev RationalGhost (cl : Z →ₗ[ℚ] H) : Type _ :=
  H ⧸ LinearMap.range cl

/-- **Ghost exactness criterion**: the rational ghost cokernel is trivial (`Subsingleton`) if
and only if the cycle-class map `cl` is surjective. -/
theorem subsingleton_rationalGhost_iff_surjective (cl : Z →ₗ[ℚ] H) :
    Subsingleton (RationalGhost cl) ↔ Function.Surjective cl := by
  rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]

/-- **Rank-nullity dimension decomposition** for the rational ghost cokernel:
`finrank ℚ (RationalGhost cl) + finrank ℚ (range cl) = finrank ℚ H`. -/
theorem finrank_rationalGhost_add_finrank_range [Module.Finite ℚ H] (cl : Z →ₗ[ℚ] H) :
    Module.finrank ℚ (RationalGhost cl) + Module.finrank ℚ (LinearMap.range cl) =
      Module.finrank ℚ H :=
  Submodule.finrank_quotient_add_finrank (LinearMap.range cl)

/-- **Two-sided dimension pin**: `0 ≤ finrank ℚ (RationalGhost cl) ≤ finrank ℚ H`. -/
theorem finrank_rationalGhost_two_sided [Module.Finite ℚ H] (cl : Z →ₗ[ℚ] H) :
    0 ≤ Module.finrank ℚ (RationalGhost cl) ∧
      Module.finrank ℚ (RationalGhost cl) ≤ Module.finrank ℚ H := by
  refine ⟨Nat.zero_le _, ?_⟩
  have h := finrank_rationalGhost_add_finrank_range cl
  omega

/-- **Sharp lower-endpoint equality**: `finrank ℚ (RationalGhost cl) = 0 ↔ Surjective cl`. -/
theorem finrank_rationalGhost_eq_zero_iff_surjective [Module.Finite ℚ H] (cl : Z →ₗ[ℚ] H) :
    Module.finrank ℚ (RationalGhost cl) = 0 ↔ Function.Surjective cl := by
  rw [Module.finrank_zero_iff, subsingleton_rationalGhost_iff_surjective]

/-- **Sharp upper-endpoint equality**: `finrank ℚ (RationalGhost cl) = finrank ℚ H ↔ cl = 0`. -/
theorem finrank_rationalGhost_eq_finrank_iff_eq_zero [Module.Finite ℚ H] (cl : Z →ₗ[ℚ] H) :
    Module.finrank ℚ (RationalGhost cl) = Module.finrank ℚ H ↔ cl = 0 := by
  have hsum := finrank_rationalGhost_add_finrank_range cl
  have hrange_zero : Module.finrank ℚ (LinearMap.range cl) = 0 ↔ cl = 0 := by
    rw [Module.finrank_zero_iff, Submodule.subsingleton_iff_eq_bot, LinearMap.range_eq_bot]
  constructor
  · intro heq
    exact hrange_zero.mp (by omega)
  · intro h0
    have hr0 : Module.finrank ℚ (LinearMap.range cl) = 0 := hrange_zero.mpr h0
    omega

/-- **Equivariance of `RationalGhost` under `ℚ`-linear (shear) equivalences**:
post-composing `cl` by `e : H ≃ₗ[ℚ] H'` induces a `ℚ`-linear equivalence of ghost cokernels. -/
def rationalGhostEquivOfLinearEquiv (cl : Z →ₗ[ℚ] H) (e : H ≃ₗ[ℚ] H') :
    RationalGhost cl ≃ₗ[ℚ] RationalGhost (e.toLinearMap.comp cl) :=
  let fwd : RationalGhost cl →ₗ[ℚ] RationalGhost (e.toLinearMap.comp cl) :=
    Submodule.mapQ (LinearMap.range cl) (LinearMap.range (e.toLinearMap.comp cl)) e.toLinearMap
      (by
        rintro _ ⟨z, rfl⟩
        exact ⟨z, rfl⟩)
  let bwd : RationalGhost (e.toLinearMap.comp cl) →ₗ[ℚ] RationalGhost cl :=
    Submodule.mapQ (LinearMap.range (e.toLinearMap.comp cl)) (LinearMap.range cl) e.symm.toLinearMap
      (by
        rintro _ ⟨z, rfl⟩
        exact ⟨z, by simp⟩)
  { __ := fwd
    invFun := bwd
    left_inv := fun q => Submodule.Quotient.induction_on _ q fun y => by
      change bwd (fwd (Submodule.Quotient.mk y)) = Submodule.Quotient.mk y
      simp only [fwd, bwd, Submodule.mapQ_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
    right_inv := fun q => Submodule.Quotient.induction_on _ q fun y => by
      change fwd (bwd (Submodule.Quotient.mk y)) = Submodule.Quotient.mk y
      simp only [fwd, bwd, Submodule.mapQ_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply] }

/-- Post-composing `cl` by any `ℚ`-linear equivalence preserves `finrank ℚ (RationalGhost cl)`. -/
theorem finrank_rationalGhost_comp_linearEquiv (cl : Z →ₗ[ℚ] H) (e : H ≃ₗ[ℚ] H') :
    Module.finrank ℚ (RationalGhost (e.toLinearMap.comp cl)) =
      Module.finrank ℚ (RationalGhost cl) :=
  (rationalGhostEquivOfLinearEquiv cl e).symm.finrank_eq

/-- **Lower-endpoint extremal witness** (`finrank = 0`): the identity cycle-class map on
`Fin n → ℚ` has zero rational ghost dimension. -/
theorem rationalGhost_lower_extremal_witness (n : ℕ) :
    Module.finrank ℚ (RationalGhost (LinearMap.id : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))) = 0 :=
  (finrank_rationalGhost_eq_zero_iff_surjective LinearMap.id).mpr Function.surjective_id

/-- **Upper-endpoint extremal witness** (`finrank = finrank H = n`): the zero cycle-class map
into `Fin n → ℚ` attains the full ambient dimension `n`. -/
theorem rationalGhost_upper_extremal_witness (n : ℕ) :
    Module.finrank ℚ (RationalGhost (0 : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))) = n ∧
      Module.finrank ℚ (RationalGhost (0 : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))) =
        Module.finrank ℚ (Fin n → ℚ) := by
  have htop : Module.finrank ℚ (RationalGhost (0 : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))) =
      Module.finrank ℚ (Fin n → ℚ) :=
    (finrank_rationalGhost_eq_finrank_iff_eq_zero _).mpr rfl
  refine ⟨?_, htop⟩
  rw [htop, Module.finrank_fin_fun]

end RationalGhostCriterion

/-! ## §3. Artin Shear-Pin Rigidity and Projective-Line `SL(2)` Braiding -/

section ArtinShearPinRigidity

variable {K : Type*} [Field K]

/-- Upper `SL(2)` shear `(x, y) ↦ (x + a y, y)` over a field `K`. -/
def shearA (a : K) (v : K × K) : K × K :=
  (v.1 + a * v.2, v.2)

/-- Lower `SL(2)` shear `(x, y) ↦ (x, y + b x)` over a field `K`. -/
def splitLower (b : K) (v : K × K) : K × K :=
  (v.1, v.2 + b * v.1)

/-- Matrix representative `!![1, a; 0, 1]` of `shearA a` in `SL(2, K)`. -/
def shearAMat (a : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, a; 0, 1]

/-- Matrix representative `!![1, 0; b, 1]` of `splitLower b` in `SL(2, K)`. -/
def splitLowerMat (b : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; b, 1]

/-- `shearAMat a` has determinant `1` (lies in `SL(2, K)`). -/
theorem det_shearAMat (a : K) : (shearAMat a).det = 1 := by
  simp only [shearAMat, Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]

/-- `splitLowerMat b` has determinant `1` (lies in `SL(2, K)`). -/
theorem det_splitLowerMat (b : K) : (splitLowerMat b).det = 1 := by
  simp only [splitLowerMat, Matrix.det_fin_two_of, mul_one, zero_mul, sub_zero]

/-- `shearAMat a` and `shearAMat (-a)` are mutually inverse. -/
theorem shearAMat_mul_neg (a : K) : shearAMat a * shearAMat (-a) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearAMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `splitLowerMat b` and `splitLowerMat (-b)` are mutually inverse. -/
theorem splitLowerMat_mul_neg (b : K) : splitLowerMat b * splitLowerMat (-b) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitLowerMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Complete Artin shear-pin classification** over any field `K`:
`shearA a ∘ splitLower b ∘ shearA a = splitLower b ∘ shearA a ∘ splitLower b`
if and only if either both shears are trivial (`a = 0 ∧ b = 0`) or `a * b = -1`. -/
theorem artin_shear_pin_iff_full (a b : K) :
    shearA a ∘ splitLower b ∘ shearA a = splitLower b ∘ shearA a ∘ splitLower b ↔
      (a = 0 ∧ b = 0) ∨ a * b = -1 := by
  constructor
  · intro h
    have h01 := congrArg (fun f => (f (0, 1)).1) h
    have h10 := congrArg (fun f => (f (1, 0)).2) h
    simp only [Function.comp_apply, shearA, splitLower, mul_zero, mul_one, add_zero, zero_add]
      at h01 h10
    have ha : a * (a * b + 1) = 0 := by linear_combination h01
    have hb : b * (a * b + 1) = 0 := by linear_combination -h10
    by_cases hpin : a * b + 1 = 0
    · exact Or.inr (by linear_combination hpin)
    · exact Or.inl ⟨(mul_eq_zero.mp ha).resolve_right hpin,
        (mul_eq_zero.mp hb).resolve_right hpin⟩
  · rintro (⟨rfl, rfl⟩ | hab)
    · funext v
      rcases v with ⟨x, y⟩
      simp only [Function.comp_apply, shearA, splitLower, zero_mul, add_zero]
    · funext v
      rcases v with ⟨x, y⟩
      apply Prod.ext
      · simp only [Function.comp_apply, shearA, splitLower]
        linear_combination a * y * hab
      · simp only [Function.comp_apply, shearA, splitLower]
        linear_combination -(b * x * hab)

/-- **Artin Shear-Pin Rigidity (`a * b = -1`)**: whenever at least one shear is nonzero
(`a ≠ 0 ∨ b ≠ 0`), the Artin braid relation holds if and only if `a * b = -1`. -/
theorem artin_shear_pin_iff {a b : K} (hne : a ≠ 0 ∨ b ≠ 0) :
    shearA a ∘ splitLower b ∘ shearA a = splitLower b ∘ shearA a ∘ splitLower b ↔
      a * b = -1 := by
  rw [artin_shear_pin_iff_full]
  constructor
  · rintro (⟨rfl, rfl⟩ | hab)
    · rcases hne with h | h <;> exact False.elim (h rfl)
    · exact hab
  · exact Or.inr

/-- Specializing `artin_shear_pin_iff` to a nonzero upper shear (`a ≠ 0`). -/
theorem artin_shear_pin_iff_of_ne_zero {a : K} (ha : a ≠ 0) (b : K) :
    shearA a ∘ splitLower b ∘ shearA a = splitLower b ∘ shearA a ∘ splitLower b ↔
      a * b = -1 :=
  artin_shear_pin_iff (Or.inl ha)

/-- Explicit `2 × 2` matrix multiplication formula in `Matrix (Fin 2) (Fin 2) K`. -/
theorem mat2_mul (a b c d e f g h : K) :
    !![a, b; c, d] * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

omit [Field K] in
/-- Entrywise constructor for equality of `2 × 2` matrices. -/
theorem mat2_ext {a b c d e f g h : K}
    (h00 : a = e) (h01 : b = f) (h10 : c = g) (h11 : d = h) :
    !![a, b; c, d] = !![e, f; g, h] := by
  rw [h00, h01, h10, h11]

/-- Explicit form of `-1` in `Matrix (Fin 2) (Fin 2) K`. -/
theorem neg_one_mat2 : (-1 : Matrix (Fin 2) (Fin 2) K) = !![-1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Closed-form expansion of `shearAMat a * splitLowerMat b * shearAMat a`. -/
theorem shearAMat_splitLowerMat_shearAMat (a b : K) :
    shearAMat a * splitLowerMat b * shearAMat a =
      !![1 + a * b, a * (2 + a * b); b, 1 + a * b] := by
  simp only [shearAMat, splitLowerMat, mat2_mul]
  exact mat2_ext (by ring) (by ring) (by ring) (by ring)

/-- Closed-form expansion of `splitLowerMat b * shearAMat a * splitLowerMat b`. -/
theorem splitLowerMat_shearAMat_splitLowerMat (a b : K) :
    splitLowerMat b * shearAMat a * splitLowerMat b =
      !![1 + a * b, a; b * (2 + a * b), 1 + a * b] := by
  simp only [shearAMat, splitLowerMat, mat2_mul]
  exact mat2_ext (by ring) (by ring) (by ring) (by ring)

/-- Matrix-level Artin shear-pin rigidity in `SL(2, K)`. -/
theorem artin_shearAMat_iff {a b : K} (hne : a ≠ 0 ∨ b ≠ 0) :
    shearAMat a * splitLowerMat b * shearAMat a =
      splitLowerMat b * shearAMat a * splitLowerMat b ↔ a * b = -1 := by
  rw [shearAMat_splitLowerMat_shearAMat, splitLowerMat_shearAMat_splitLowerMat]
  constructor
  · intro h
    have h01 : (!![1 + a * b, a * (2 + a * b); b, 1 + a * b] : Matrix (Fin 2) (Fin 2) K) 0 1 =
        (!![1 + a * b, a; b * (2 + a * b), 1 + a * b] : Matrix (Fin 2) (Fin 2) K) 0 1 := by
      rw [h]
    have h10 : (!![1 + a * b, a * (2 + a * b); b, 1 + a * b] : Matrix (Fin 2) (Fin 2) K) 1 0 =
        (!![1 + a * b, a; b * (2 + a * b), 1 + a * b] : Matrix (Fin 2) (Fin 2) K) 1 0 := by
      rw [h]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h01 h10
    have ha : a * (a * b + 1) = 0 := by linear_combination h01
    have hb : b * (a * b + 1) = 0 := by linear_combination -h10
    rcases hne with ha0 | hb0
    · linear_combination (mul_eq_zero.mp ha).resolve_left ha0
    · linear_combination (mul_eq_zero.mp hb).resolve_left hb0
  · intro hab
    exact mat2_ext rfl (by linear_combination a * hab) (by linear_combination -(b * hab)) rfl

/-- At the Artin pin `a * b = -1`, the braided triple product in `SL(2, K)` is the Weyl
element `!![0, a; b, 0]`, whose square is `-1`. -/
theorem artin_braid_weyl_sq {a b : K} (hab : a * b = -1) :
    let w := shearAMat a * splitLowerMat b * shearAMat a
    w = !![0, a; b, 0] ∧ w * w = -1 := by
  have hw : shearAMat a * splitLowerMat b * shearAMat a = !![0, a; b, 0] := by
    rw [shearAMat_splitLowerMat_shearAMat]
    exact mat2_ext (by linear_combination hab) (by linear_combination a * hab) rfl
      (by linear_combination hab)
  refine ⟨hw, ?_⟩
  rw [hw, mat2_mul, neg_one_mat2]
  exact mat2_ext (by linear_combination hab) (by ring) (by ring) (by linear_combination hab)

end ArtinShearPinRigidity

section ProjectiveLineSL2Braiding

universe u

variable {k : Type u} [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The partner lower shear of `k[T₀, T₁]`, sending `T₀ ↦ T₀` and `T₁ ↦ T₁ + b T₀`. -/
def lowerShear (b : k) : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C b * MvPolynomial.X 0]

/-- The lower shear fixes `T₀`. -/
@[simp]
theorem lowerShear_X_zero (b : k) : lowerShear b (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [lowerShear]

/-- The lower shear sends `T₁` to `T₁ + b T₀`. -/
@[simp]
theorem lowerShear_X_one (b : k) :
    lowerShear b (MvPolynomial.X 1) = MvPolynomial.X 1 + MvPolynomial.C b * MvPolynomial.X 0 := by
  simp [lowerShear]

/-- The lower shear fixes scalar polynomials `C d`. -/
@[simp]
theorem lowerShear_C (b d : k) : lowerShear b (MvPolynomial.C d) = MvPolynomial.C d :=
  (lowerShear b).commutes d

/-- The lower shear preserves total-degree homogeneity. -/
theorem isHomogeneous_lowerShear (b : k) {n : ℕ} {g : MvPolynomial (Fin 2) k}
    (hg : g.IsHomogeneous n) : (lowerShear b g).IsHomogeneous n := by
  have h1 : ∀ i, (![MvPolynomial.X (0 : Fin 2),
      MvPolynomial.X 1 + MvPolynomial.C b * MvPolynomial.X 0] i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X k (0 : Fin 2)
    · exact (MvPolynomial.isHomogeneous_X k (1 : Fin 2)).add
        (MvPolynomial.isHomogeneous_C_mul_X b (0 : Fin 2))
  have h2 := hg.aeval ![MvPolynomial.X (0 : Fin 2),
    MvPolynomial.X 1 + MvPolynomial.C b * MvPolynomial.X 0] h1
  rwa [one_mul] at h2

/-- The lower shear packaged as a graded ring endomorphism of `k[T₀, T₁]`. -/
def gradedLowerShear (b : k) :
    Stacks.ProjectiveLine.grading k →+*ᵍ Stacks.ProjectiveLine.grading k where
  __ := (lowerShear b).toRingHom
  map_mem hx := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (isHomogeneous_lowerShear b ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx))

/-- **Exact bridge between `gradedShear` and `shearA`**:
evaluating `gradedShear c g` at `(x, y)` equals evaluating `g` at `shearA c (x, y)`. -/
theorem eval_gradedShear_eq_eval_shearA (c : k) (g : MvPolynomial (Fin 2) k) (v : k × k) :
    MvPolynomial.eval ![v.1, v.2] (gradedShear c g) =
      MvPolynomial.eval ![(shearA c v).1, (shearA c v).2] g := by
  change MvPolynomial.aeval ![v.1, v.2] (shear c g) =
    MvPolynomial.aeval ![(shearA c v).1, (shearA c v).2] g
  have hcomp :
      (MvPolynomial.aeval ![v.1, v.2]).comp (shear c) =
        MvPolynomial.aeval ![(shearA c v).1, (shearA c v).2] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [shear, shearA]
  exact AlgHom.congr_fun hcomp g

/-- **Exact bridge between `gradedLowerShear` and `splitLower`**:
evaluating `gradedLowerShear b g` at `(x, y)` equals evaluating `g` at `splitLower b (x, y)`. -/
theorem eval_gradedLowerShear_eq_eval_splitLower (b : k) (g : MvPolynomial (Fin 2) k) (v : k × k) :
    MvPolynomial.eval ![v.1, v.2] (gradedLowerShear b g) =
      MvPolynomial.eval ![(splitLower b v).1, (splitLower b v).2] g := by
  change MvPolynomial.aeval ![v.1, v.2] (lowerShear b g) =
    MvPolynomial.aeval ![(splitLower b v).1, (splitLower b v).2] g
  have hcomp :
      (MvPolynomial.aeval ![v.1, v.2]).comp (lowerShear b) =
        MvPolynomial.aeval ![(splitLower b v).1, (splitLower b v).2] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [lowerShear, splitLower]
  exact AlgHom.congr_fun hcomp g

/-- **Projective-line linear-form evaluation bridge**: evaluating `linearForm c` at `v` reads the
first coordinate of `shearA (-c) v`. -/
theorem eval_linearForm_eq_shearA_fst (c : k) (v : k × k) :
    MvPolynomial.eval ![v.1, v.2] (linearForm c) = (shearA (-c) v).1 := by
  rw [← shear_neg_X_zero c, ← gradedShear_apply, eval_gradedShear_eq_eval_shearA]
  simp only [MvPolynomial.eval_X, Matrix.cons_val_zero]

/-- **Artin shear-pin rigidity directly on the projective-line coordinate ring `k[T₀, T₁]`**:
for any nontrivial pair (`a ≠ 0 ∨ b ≠ 0`), `shear a` and `lowerShear b` braid on `k[T₀, T₁]`
if and only if `a * b = -1`. -/
theorem projectiveLine_artin_shear_pin_iff {a b : k} (hne : a ≠ 0 ∨ b ≠ 0) :
    (shear a).comp ((lowerShear b).comp (shear a)) =
        (lowerShear b).comp ((shear a).comp (lowerShear b)) ↔
      a * b = -1 := by
  constructor
  · intro h
    have h0 := AlgHom.congr_fun h (MvPolynomial.X 0)
    have h1 := AlgHom.congr_fun h (MvPolynomial.X 1)
    have e0 := congrArg (MvPolynomial.eval ![(0 : k), 1]) h0
    have e1 := congrArg (MvPolynomial.eval ![(1 : k), 0]) h1
    simp only [AlgHom.comp_apply, shear_X_zero, shear_X_one, shear_C, lowerShear_X_zero,
      lowerShear_X_one, lowerShear_C, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one,
      add_zero, zero_add] at e0 e1
    have ha : a * (a * b + 1) = 0 := by linear_combination e0
    have hb : b * (a * b + 1) = 0 := by linear_combination -e1
    rcases hne with ha0 | hb0
    · linear_combination (mul_eq_zero.mp ha).resolve_left ha0
    · linear_combination (mul_eq_zero.mp hb).resolve_left hb0
  · intro hab
    refine MvPolynomial.algHom_ext fun i => ?_
    match i with
    | 0 =>
      simp only [AlgHom.comp_apply, shear_X_zero, shear_X_one, shear_C, lowerShear_X_zero,
        lowerShear_X_one, lowerShear_C, map_add, map_mul]
      have hC : (MvPolynomial.C a : MvPolynomial (Fin 2) k) * MvPolynomial.C b =
          MvPolynomial.C (-1 : k) := by
        rw [← map_mul, hab]
      rw [map_neg, map_one] at hC
      linear_combination MvPolynomial.C a * MvPolynomial.X (1 : Fin 2) * hC
    | 1 =>
      simp only [AlgHom.comp_apply, shear_X_zero, shear_X_one, shear_C, lowerShear_X_zero,
        lowerShear_X_one, lowerShear_C, map_add, map_mul]
      have hC : (MvPolynomial.C a : MvPolynomial (Fin 2) k) * MvPolynomial.C b =
          MvPolynomial.C (-1 : k) := by
        rw [← map_mul, hab]
      rw [map_neg, map_one] at hC
      linear_combination -(MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * hC)

end ProjectiveLineSL2Braiding

/-! ## §4. 4D Hodge-Star Wedge Saturation Pin (`-energy x ≤ wedge x ≤ energy x`) -/

section FourDHodgeStarWedgePin

/-- A real 2-form on `ℝ⁴` in the orthonormal basis `(dx₁∧dx₂, dx₁∧dx₃, dx₁∧dx₄, dx₂∧dx₃,
dx₂∧dx₄, dx₃∧dx₄)`. -/
@[ext]
structure Form4D where
  /-- Component along `dx₁ ∧ dx₂`. -/
  a : ℝ
  /-- Component along `dx₁ ∧ dx₃`. -/
  b : ℝ
  /-- Component along `dx₁ ∧ dx₄`. -/
  c : ℝ
  /-- Component along `dx₂ ∧ dx₃`. -/
  d : ℝ
  /-- Component along `dx₂ ∧ dx₄`. -/
  e : ℝ
  /-- Component along `dx₃ ∧ dx₄`. -/
  f : ℝ

/-- The 4D Euclidean Hodge star involution `⋆ : Λ²(ℝ⁴) → Λ²(ℝ⁴)`. -/
def star4D (x : Form4D) : Form4D :=
  ⟨x.f, -x.e, x.d, x.c, -x.b, x.a⟩

/-- Negation on `Form4D`. -/
def neg4D (x : Form4D) : Form4D :=
  ⟨-x.a, -x.b, -x.c, -x.d, -x.e, -x.f⟩

/-- Addition on `Form4D`. -/
def add4D (x y : Form4D) : Form4D :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e, x.f + y.f⟩

/-- The zero 2-form on `ℝ⁴`. -/
def zero4D : Form4D :=
  ⟨0, 0, 0, 0, 0, 0⟩

/-- Self-dual projection `(1 / 2) (x + ⋆x)` onto the `+1`-eigenspace of `star4D`. -/
def selfDualPart (x : Form4D) : Form4D :=
  ⟨(x.a + x.f) / 2, (x.b - x.e) / 2, (x.c + x.d) / 2,
    (x.d + x.c) / 2, (x.e - x.b) / 2, (x.f + x.a) / 2⟩

/-- Anti-self-dual projection `(1 / 2) (x - ⋆x)` onto the `-1`-eigenspace of `star4D`. -/
def antiSelfDualPart (x : Form4D) : Form4D :=
  ⟨(x.a - x.f) / 2, (x.b + x.e) / 2, (x.c - x.d) / 2,
    (x.d - x.c) / 2, (x.e + x.b) / 2, (x.f - x.a) / 2⟩

/-- Euclidean squared norm (Yang-Mills / Hodge energy) `‖x‖² = ∑ x_i²`. -/
def energy (x : Form4D) : ℝ :=
  x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 + x.e ^ 2 + x.f ^ 2

/-- Top-degree wedge pairing `x ∧ x` (topological charge density `⟨x, ⋆x⟩`). -/
def wedge (x : Form4D) : ℝ :=
  2 * (x.a * x.f - x.b * x.e + x.c * x.d)

/-- Self-duality predicate `⋆x = x`. -/
def IsSelfDual (x : Form4D) : Prop :=
  star4D x = x

/-- Anti-self-duality predicate `⋆x = -x`. -/
def IsAntiSelfDual (x : Form4D) : Prop :=
  star4D x = neg4D x

/-- `star4D` is an involution (`⋆² = id`). -/
theorem star4D_involutive (x : Form4D) : star4D (star4D x) = x := by
  ext <;> simp [star4D]

/-- `selfDualPart x` lies in the `+1`-eigenspace of `star4D`. -/
theorem isSelfDual_selfDualPart (x : Form4D) : IsSelfDual (selfDualPart x) := by
  unfold IsSelfDual
  ext <;> simp only [star4D, selfDualPart] <;> ring

/-- `antiSelfDualPart x` lies in the `-1`-eigenspace of `star4D`. -/
theorem isAntiSelfDual_antiSelfDualPart (x : Form4D) : IsAntiSelfDual (antiSelfDualPart x) := by
  unfold IsAntiSelfDual
  ext <;> simp only [star4D, neg4D, antiSelfDualPart] <;> ring

/-- Orthogonal decomposition `x = x₊ + x₋` into self-dual and anti-self-dual parts. -/
theorem form4D_sd_asd_decomp (x : Form4D) :
    add4D (selfDualPart x) (antiSelfDualPart x) = x := by
  ext <;> simp only [add4D, selfDualPart, antiSelfDualPart] <;> ring

/-- `energy x` is always nonnegative. -/
theorem energy_nonneg (x : Form4D) : 0 ≤ energy x := by
  unfold energy
  positivity

/-- `energy x = 0` if and only if `x = zero4D`. -/
theorem energy_eq_zero_iff (x : Form4D) : energy x = 0 ↔ x = zero4D := by
  constructor
  · intro h
    unfold energy at h
    have ha : x.a = 0 := by
      nlinarith [sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d, sq_nonneg x.e, sq_nonneg x.f]
    have hb : x.b = 0 := by
      nlinarith [sq_nonneg x.a, sq_nonneg x.c, sq_nonneg x.d, sq_nonneg x.e, sq_nonneg x.f]
    have hc : x.c = 0 := by
      nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.d, sq_nonneg x.e, sq_nonneg x.f]
    have hd : x.d = 0 := by
      nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.e, sq_nonneg x.f]
    have he : x.e = 0 := by
      nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d, sq_nonneg x.f]
    have hf : x.f = 0 := by
      nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d, sq_nonneg x.e]
    ext <;> assumption
  · rintro rfl
    simp [energy, zero4D]

/-- `star4D` preserves `energy`. -/
theorem energy_star4D (x : Form4D) : energy (star4D x) = energy x := by
  simp only [energy, star4D]
  ring

/-- `star4D` preserves `wedge`. -/
theorem wedge_star4D (x : Form4D) : wedge (star4D x) = wedge x := by
  simp only [wedge, star4D]
  ring

/-- **Pythagorean energy splitting**:
`energy x = energy (selfDualPart x) + energy (antiSelfDualPart x)`. -/
theorem energy_split (x : Form4D) :
    energy x = energy (selfDualPart x) + energy (antiSelfDualPart x) := by
  simp only [energy, selfDualPart, antiSelfDualPart]
  ring

/-- **Signed wedge splitting**:
`wedge x = energy (selfDualPart x) - energy (antiSelfDualPart x)`. -/
theorem wedge_split (x : Form4D) :
    wedge x = energy (selfDualPart x) - energy (antiSelfDualPart x) := by
  simp only [wedge, energy, selfDualPart, antiSelfDualPart]
  ring

/-- Upper saturation gap identity: `energy x - wedge x = 2 * energy (antiSelfDualPart x)`. -/
theorem energy_sub_wedge (x : Form4D) :
    energy x - wedge x = 2 * energy (antiSelfDualPart x) := by
  rw [energy_split, wedge_split]
  ring

/-- Lower saturation gap identity: `energy x + wedge x = 2 * energy (selfDualPart x)`. -/
theorem energy_add_wedge (x : Form4D) :
    energy x + wedge x = 2 * energy (selfDualPart x) := by
  rw [energy_split, wedge_split]
  ring

/-- **4D Hodge-Star Wedge Pin**: `-energy x ≤ wedge x ≤ energy x` for every 2-form `x`. -/
theorem wedge_two_sided_pin (x : Form4D) :
    -energy x ≤ wedge x ∧ wedge x ≤ energy x := by
  have h1 := energy_nonneg (selfDualPart x)
  have h2 := energy_nonneg (antiSelfDualPart x)
  have hs := energy_split x
  have hw := wedge_split x
  exact ⟨by linarith, by linarith⟩

/-- Absolute-value form of the 4D Hodge-star wedge pin: `|wedge x| ≤ energy x`. -/
theorem abs_wedge_le_energy (x : Form4D) : |wedge x| ≤ energy x :=
  abs_le.mpr (wedge_two_sided_pin x)

/-- **Exact upper saturation characterization**: `wedge x = energy x ↔ IsSelfDual x`. -/
theorem wedge_eq_energy_iff_selfDual (x : Form4D) :
    wedge x = energy x ↔ IsSelfDual x := by
  have hgap := energy_sub_wedge x
  constructor
  · intro h
    have hasd : energy (antiSelfDualPart x) = 0 := by linarith
    have hz : antiSelfDualPart x = zero4D := (energy_eq_zero_iff _).mp hasd
    have ha : x.a - x.f = 0 := by
      have := congrArg Form4D.a hz; simp only [antiSelfDualPart, zero4D] at this; linarith
    have hb : x.b + x.e = 0 := by
      have := congrArg Form4D.b hz; simp only [antiSelfDualPart, zero4D] at this; linarith
    have hc : x.c - x.d = 0 := by
      have := congrArg Form4D.c hz; simp only [antiSelfDualPart, zero4D] at this; linarith
    unfold IsSelfDual
    ext <;> simp only [star4D] <;> linarith
  · intro hsd
    have h1 := congrArg Form4D.a hsd
    have h2 := congrArg Form4D.b hsd
    have h3 := congrArg Form4D.c hsd
    simp only [star4D] at h1 h2 h3
    simp only [wedge, energy]
    rw [h1, ← h2, h3]
    ring

/-- **Exact lower saturation characterization**: `wedge x = -energy x ↔ IsAntiSelfDual x`. -/
theorem wedge_eq_neg_energy_iff_antiSelfDual (x : Form4D) :
    wedge x = -energy x ↔ IsAntiSelfDual x := by
  have hgap := energy_add_wedge x
  constructor
  · intro h
    have hsd : energy (selfDualPart x) = 0 := by linarith
    have hz : selfDualPart x = zero4D := (energy_eq_zero_iff _).mp hsd
    have ha : x.a + x.f = 0 := by
      have := congrArg Form4D.a hz; simp only [selfDualPart, zero4D] at this; linarith
    have hb : x.b - x.e = 0 := by
      have := congrArg Form4D.b hz; simp only [selfDualPart, zero4D] at this; linarith
    have hc : x.c + x.d = 0 := by
      have := congrArg Form4D.c hz; simp only [selfDualPart, zero4D] at this; linarith
    unfold IsAntiSelfDual
    ext <;> simp only [star4D, neg4D] <;> linarith
  · intro hasd
    have h1 := congrArg Form4D.a hasd
    have h2 := congrArg Form4D.b hasd
    have h3 := congrArg Form4D.c hasd
    simp only [star4D, neg4D] at h1 h2 h3
    have h2' : x.e = x.b := by linarith
    simp only [wedge, energy]
    rw [h1, h2', h3]
    ring

/-- Explicit nonzero self-dual extremal witness `dx₁∧dx₂ + dx₃∧dx₄`. -/
def sdWitness : Form4D :=
  ⟨1, 0, 0, 0, 0, 1⟩

/-- Explicit nonzero anti-self-dual extremal witness `dx₁∧dx₂ - dx₃∧dx₄`. -/
def asdWitness : Form4D :=
  ⟨1, 0, 0, 0, 0, -1⟩

/-- Explicit nonzero strict-interior witness `dx₁∧dx₂` (neither self-dual nor anti-self-dual). -/
def neutralWitness : Form4D :=
  ⟨1, 0, 0, 0, 0, 0⟩

/-- **Exact SD equality witness**: `sdWitness` is nonzero, self-dual, and attains
`wedge sdWitness = energy sdWitness = 2`. -/
theorem sdWitness_extremal :
    sdWitness ≠ zero4D ∧ IsSelfDual sdWitness ∧
      energy sdWitness = 2 ∧ wedge sdWitness = energy sdWitness := by
  refine ⟨by intro h; have := congrArg Form4D.a h; simp [sdWitness, zero4D] at this,
    by unfold IsSelfDual; ext <;> simp [star4D, sdWitness],
    by simp only [energy, sdWitness]; norm_num,
    by simp only [wedge, energy, sdWitness]; norm_num⟩

/-- **Exact ASD equality witness**: `asdWitness` is nonzero, anti-self-dual, and attains
`wedge asdWitness = -energy asdWitness = -2`. -/
theorem asdWitness_extremal :
    asdWitness ≠ zero4D ∧ IsAntiSelfDual asdWitness ∧
      energy asdWitness = 2 ∧ wedge asdWitness = -energy asdWitness := by
  refine ⟨by intro h; have := congrArg Form4D.a h; simp [asdWitness, zero4D] at this,
    by unfold IsAntiSelfDual; ext <;> simp [star4D, neg4D, asdWitness],
    by simp only [energy, asdWitness]; norm_num,
    by simp only [wedge, energy, asdWitness]; norm_num⟩

/-- **Strict interior witness**: `neutralWitness` satisfies `-energy < wedge < energy` strictly. -/
theorem neutralWitness_strict_interior :
    energy neutralWitness = 1 ∧ wedge neutralWitness = 0 ∧
      -energy neutralWitness < wedge neutralWitness ∧
      wedge neutralWitness < energy neutralWitness := by
  simp only [energy, wedge, neutralWitness]
  norm_num

end FourDHodgeStarWedgePin

end StacksFrontier.AlgebraicGeometry.ShearHodgeGhostCompass

end
