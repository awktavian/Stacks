module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Tactic.Abel
import StacksCore.Tactic.StacksAttribute

/-!
## Schanuel's Lemma

We work with modules over a fixed, not necessarily commutative, ring `R` and `R`-linear maps
between them. Let `M` be an `R`-module and suppose that

  `0 → K --c₁--> P₁ --p₁--> M → 0`   and   `0 → L --c₂--> P₂ --p₂--> M → 0`

are two short exact sequences of `R`-modules with `P₁` and `P₂` projective. Then there are
`R`-linear isomorphisms `φ : K ⊕ P₂ ≃ P₁ ⊕ L` and `ψ : P₁ ⊕ P₂ ≃ P₁ ⊕ P₂` making the diagram

  `0 → K ⊕ P₂ --(c₁,id)--> P₁ ⊕ P₂ --(p₁,0)--> M → 0`
            `φ ↓             ψ ↓           id ‖`
  `0 → P₁ ⊕ L --(id,c₂)--> P₁ ⊕ P₂ --(0,p₂)--> M → 0`

commute with both rows short exact; the right-hand vertical map is the identity on `M`. In
particular `K ⊕ P₂ ≅ P₁ ⊕ L` as `R`-modules. This is Stacks tag 00O3.

### Conventions

A short exact sequence `0 → A --f--> B --g--> C → 0` is encoded by `f` injective, `g`
surjective, and `range f = ker g`, the last being `Function.Exact f g`. The external direct sum
`X ⊕ Y` is the product type `X × Y` with its usual `R`-module structure, and projectivity is
`Module.Projective R P`, of which only the lifting property is used. The maps of the diagram
are

  * `(c₁, id) : K × P₂ → P₁ × P₂`, `(k, y) ↦ (c₁ k, y)`, i.e. `c₁.prodMap LinearMap.id`;
  * `(p₁, 0) : P₁ × P₂ → M`, `(x, y) ↦ p₁ x`, i.e. `LinearMap.coprod p₁ 0`;
  * `(id, c₂) : P₁ × L → P₁ × P₂`, `(x, ℓ) ↦ (x, c₂ ℓ)`, i.e. `LinearMap.id.prodMap c₂`;
  * `(0, p₂) : P₁ × P₂ → M`, `(x, y) ↦ p₂ y`, i.e. `LinearMap.coprod 0 p₂`.

No commutativity of `R` is assumed, and the maps are built directly from `LinearMap.prodMap`
and `LinearMap.coprod`, so no auxiliary definitions are needed.

### The argument

**Row exactness, no projectivity needed.** For any short exact sequence
`0 → A --c--> P --p--> M → 0`, the "left-tagged" row
`0 → A×Q --(c,id)--> P×Q --(p,0)--> M → 0` and the "right-tagged" row
`0 → Q×A --(id,c)--> Q×P --(0,p)--> M → 0` are short exact: injectivity of the left map follows
from injectivity of `c`, since the other coordinate is the identity; surjectivity of the right
map follows from surjectivity of `p`; and
`ker(p,0) = (ker p)×Q = (im c)×Q = im(c,id)` by exactness of `c, p`. These are
`schanuel_topRow_exact` and `schanuel_botRow_exact`.

**The middle isomorphism ψ, which uses projectivity.** By projectivity of `P₁`, lift `p₁`
through the surjection `p₂` to get `s₁ : P₁ → P₂` with `p₂ ∘ s₁ = p₁`; by projectivity of `P₂`,
lift `p₂` through `p₁` to get `s₂ : P₂ → P₁` with `p₁ ∘ s₂ = p₂`. Define the shear

  `ψ(x, y) = (x - s₂ y,  s₁ x + y - s₁ (s₂ y))`,

with inverse `ψ⁻¹(u, v) = (u + s₂ v - s₂ (s₁ u),  v - s₁ u)`; it is the product of the two
elementary transvections `[[1,0],[s₁,1]]` and `[[1,-s₂],[0,1]]`, hence invertible. The right
square `(0,p₂) ∘ ψ = (p₁,0)` holds because
`p₂ (s₁ x + y - s₁ (s₂ y)) = p₁ x + p₂ y - p₂ y = p₁ x`.

**The induced isomorphism φ on kernels.** Since `(0,p₂) ∘ ψ = (p₁,0)`, `ψ` maps `ker(p₁,0)`
onto `ker(0,p₂)`. The top row identifies `ker(p₁,0) = im(c₁,id)` and the bottom row identifies
`ker(0,p₂) = im(id,c₂)`; both `(c₁,id)` and `(id,c₂)` are injective, hence isomorphisms onto
their images. So `φ := (id,c₂)⁻¹ ∘ ψ ∘ (c₁,id)` is a well-defined isomorphism
`K×P₂ ≃ P₁×L` and the left square `(id,c₂)∘φ = ψ∘(c₁,id)` holds by construction. Concretely

  `φ(k, y) = (c₁ k - s₂ y,  c₂⁻¹ (s₁ (c₁ k) + y - s₁ (s₂ y)))`,

the second component lying in `im c₂` because its image under `p₂` is `0`.
-/

@[expose] public section

open LinearMap

-- Main Definition(s)
-- The maps of the diagram are realised directly via `LinearMap.prodMap` and
-- `LinearMap.coprod` (see the `let`-bindings in the statement below); there are
-- no auxiliary `def`s needed beyond the standard Mathlib constructions.

/-!
## Proof sketch overview (Schanuel's Lemma)

The proof has two independent strands:

**Row exactness (no projectivity needed).** For any short exact sequence
`0 → A --c--> P --p--> M → 0`, the "left-tagged" row `0 → A×Q --(c,id)--> P×Q --(p,0)--> M → 0`
and the "right-tagged" row `0 → Q×A --(id,c)--> Q×P --(0,p)--> M → 0` are short exact:
  * injectivity of the left map follows from `Injective c` (the other coordinate is `id`);
  * surjectivity of the right map follows from `Surjective p`;
  * exactness: `ker(p,0) = (ker p)×Q = (im c)×Q = im(c,id)` using `Exact c p`.
These are isolated as `schanuel_topRow_exact` and `schanuel_botRow_exact`.

**The middle isomorphism ψ (uses projectivity).** By projectivity of `P₁`, lift `p₁`
through the surjection `p₂` to get `s₁ : P₁ → P₂` with `p₂ ∘ s₁ = p₁`. By projectivity
of `P₂`, lift `p₂` through `p₁` to get `s₂ : P₂ → P₁` with `p₁ ∘ s₂ = p₂`. Define the
shear isomorphism
  `ψ(x, y) = (x - s₂ y,  s₁ x + y - s₁ (s₂ y))`
with inverse `ψ⁻¹(u, v) = (u + s₂ v - s₂ (s₁ u),  v - s₁ u)`. (ψ is the product of two
elementary transvections `[[1,0],[s₁,1]] ∘ [[1,-s₂],[0,1]]`, hence invertible.)
It satisfies the right square `(0,p₂) ∘ ψ = (p₁,0)` because
  `p₂ (s₁ x + y - s₁ (s₂ y)) = p₁ x + p₂ y - p₂ y = p₁ x`  (using `p₂∘s₁=p₁`, `p₁∘s₂=p₂`).
This is `schanuel_psi`.

**The induced isomorphism φ on kernels.** Since `(0,p₂) ∘ ψ = (p₁,0)`, ψ maps
`ker(p₁,0)` onto `ker(0,p₂)`. The top row identifies `ker(p₁,0) = im(c₁,id)` and the
bottom row identifies `ker(0,p₂) = im(id,c₂)`. Both `(c₁,id)` and `(id,c₂)` are injective,
so they are isomorphisms onto their images. Hence `φ := (id,c₂)⁻¹ ∘ ψ ∘ (c₁,id)` is a
well-defined isomorphism `K×P₂ ≃ P₁×L`, and the left square `(id,c₂)∘φ = ψ∘(c₁,id)`
holds by construction. Concretely
  `φ(k, y) = (c₁ k - s₂ y,  c₂⁻¹ (s₁ (c₁ k) + y - s₁ (s₂ y)))`,
the second component lying in `im c₂` because its image under `p₂` is `0`.
-/

section SchanuelHelpers

variable {R : Type*} [Ring R]
variable {A Q P M : Type*}
  [AddCommGroup A] [AddCommGroup Q] [AddCommGroup P] [AddCommGroup M]
  [Module R A] [Module R Q] [Module R P] [Module R M]

/-- For an exact pair `c, p`, the pair `(c, id) : A × Q → P × Q`, `(p, 0) : P × Q → M` is
exact. -/
theorem exact_prodMap_id_coprod_zero {c : A →ₗ[R] P} {p : P →ₗ[R] M}
    (hex : Function.Exact c p) :
    Function.Exact (c.prodMap (LinearMap.id : Q →ₗ[R] Q))
      (LinearMap.coprod p (0 : Q →ₗ[R] M)) := by
  rintro ⟨x, y⟩
  simp only [LinearMap.coprod_apply, LinearMap.zero_apply, add_zero, hex x]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(a, y), by simp [ha]⟩
  · rintro ⟨⟨a, q⟩, hq⟩
    exact ⟨a, congrArg Prod.fst hq⟩

/-- For an exact pair `c, p`, the pair `(id, c) : Q × A → Q × P`, `(0, p) : Q × P → M` is
exact. -/
theorem exact_id_prodMap_zero_coprod {c : A →ₗ[R] P} {p : P →ₗ[R] M}
    (hex : Function.Exact c p) :
    Function.Exact ((LinearMap.id : Q →ₗ[R] Q).prodMap c)
      (LinearMap.coprod (0 : Q →ₗ[R] M) p) := by
  rintro ⟨x, y⟩
  simp only [LinearMap.coprod_apply, LinearMap.zero_apply, zero_add, hex y]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(x, a), by simp [ha]⟩
  · rintro ⟨⟨q, a⟩, hq⟩
    exact ⟨a, congrArg Prod.snd hq⟩

/-- Row exactness for the **top** ("left-tagged") row of the diagram, in the abstract:
given a short exact sequence `0 → A --c--> P --p--> M → 0`, the row
`0 → A×Q --(c, id)--> P×Q --(p, 0)--> M → 0` is short exact.
Specialised in the main proof with `A=K`, `Q=P₂`, `c=c₁`, `p=p₁`. -/
theorem schanuel_topRow_exact
    (c : A →ₗ[R] P) (p : P →ₗ[R] M)
    (hc : Function.Injective c) (hp : Function.Surjective p)
    (hex : Function.Exact c p) :
    Function.Injective (c.prodMap (LinearMap.id : Q →ₗ[R] Q)) ∧
    Function.Surjective (LinearMap.coprod p (0 : Q →ₗ[R] M)) ∧
    Function.Exact (c.prodMap (LinearMap.id : Q →ₗ[R] Q))
      (LinearMap.coprod p (0 : Q →ₗ[R] M)) := by
  refine ⟨hc.prodMap Function.injective_id, fun m => ?_, exact_prodMap_id_coprod_zero hex⟩
  obtain ⟨x, rfl⟩ := hp m
  exact ⟨(x, 0), by simp⟩

/-- Row exactness for the **bottom** ("right-tagged") row of the diagram, in the abstract:
given a short exact sequence `0 → A --c--> P --p--> M → 0`, the row
`0 → Q×A --(id, c)--> Q×P --(0, p)--> M → 0` is short exact.
Specialised in the main proof with `A=L`, `Q=P₁`, `c=c₂`, `p=p₂`. -/
theorem schanuel_botRow_exact
    (c : A →ₗ[R] P) (p : P →ₗ[R] M)
    (hc : Function.Injective c) (hp : Function.Surjective p)
    (hex : Function.Exact c p) :
    Function.Injective ((LinearMap.id : Q →ₗ[R] Q).prodMap c) ∧
    Function.Surjective (LinearMap.coprod (0 : Q →ₗ[R] M) p) ∧
    Function.Exact ((LinearMap.id : Q →ₗ[R] Q).prodMap c)
      (LinearMap.coprod (0 : Q →ₗ[R] M) p) := by
  refine ⟨Function.injective_id.prodMap hc, fun m => ?_, exact_id_prodMap_zero_coprod hex⟩
  obtain ⟨y, rfl⟩ := hp m
  exact ⟨(0, y), by simp⟩

end SchanuelHelpers

section SchanuelPhi

variable {R : Type*} [Ring R]
variable {K L P₁ P₂ M : Type*}
  [AddCommGroup K] [AddCommGroup L] [AddCommGroup P₁] [AddCommGroup P₂] [AddCommGroup M]
  [Module R K] [Module R L] [Module R P₁] [Module R P₂] [Module R M]

/-- **The induced isomorphism on kernels.**
Given the middle isomorphism `ψ : P₁×P₂ ≃ P₁×P₂` intertwining the two presentations of
`M` (i.e. `(0,p₂) ∘ ψ = (p₁,0)`, the hypothesis `hcomm`), together with injectivity of
`c₁`, `c₂` and exactness of the two sequences, there is an isomorphism
`φ : K×P₂ ≃ P₁×L` making the left square commute:
`(id,c₂) ∘ φ = ψ ∘ (c₁,id)`.

Reason: `ψ` carries `ker (p₁,0)` isomorphically onto `ker (0,p₂)` (by `hcomm`); the top
row gives `ker (p₁,0) = range (c₁,id)` and the bottom row gives `ker (0,p₂) = range (id,c₂)`;
both `(c₁,id)` and `(id,c₂)` are injective, hence isomorphisms onto those ranges. So
`φ := (id,c₂)⁻¹ ∘ ψ ∘ (c₁,id)` is well defined and an isomorphism, with the left square
holding by construction.

Concretely, `φ(k,y) = (c₁ k - s₂ y, c₂⁻¹(s₁(c₁ k) + y - s₁(s₂ y)))` for the lifts `s₁,s₂`
of `ψ`. -/
theorem schanuel_phi_of_psi
    (c₁ : K →ₗ[R] P₁) (c₂ : L →ₗ[R] P₂) (p₁ : P₁ →ₗ[R] M) (p₂ : P₂ →ₗ[R] M)
    (ψ : (P₁ × P₂) ≃ₗ[R] (P₁ × P₂))
    (hc₁ : Function.Injective c₁) (hc₂ : Function.Injective c₂)
    (hex₁ : Function.Exact c₁ p₁) (hex₂ : Function.Exact c₂ p₂)
    (hcomm : (LinearMap.coprod (0 : P₁ →ₗ[R] M) p₂).comp ψ.toLinearMap
        = LinearMap.coprod p₁ (0 : P₂ →ₗ[R] M)) :
    ∃ φ : (K × P₂) ≃ₗ[R] (P₁ × L),
      (LinearMap.id.prodMap c₂).comp φ.toLinearMap
        = ψ.toLinearMap.comp (c₁.prodMap LinearMap.id) := by
  set topLeft : (K × P₂) →ₗ[R] (P₁ × P₂) := c₁.prodMap LinearMap.id
  set botLeft : (P₁ × L) →ₗ[R] (P₁ × P₂) := LinearMap.id.prodMap c₂
  have hTLinj : Function.Injective topLeft := hc₁.prodMap Function.injective_id
  have hBLinj : Function.Injective botLeft := Function.injective_id.prodMap hc₂
  have hMap : Submodule.map ψ.toLinearMap (LinearMap.range topLeft) = LinearMap.range botLeft := by
    rw [← (exact_prodMap_id_coprod_zero hex₁).linearMap_ker_eq,
      ← (exact_id_prodMap_zero_coprod hex₂).linearMap_ker_eq, ← hcomm, LinearMap.ker_comp,
      Submodule.map_comap_eq_of_surjective ψ.surjective]
  let e₂ := LinearEquiv.ofInjective botLeft hBLinj
  refine ⟨LinearEquiv.ofInjective topLeft hTLinj ≪≫ₗ ψ.submoduleMap _ ≪≫ₗ
    LinearEquiv.ofEq _ _ hMap ≪≫ₗ e₂.symm, LinearMap.ext fun z => ?_⟩
  change botLeft (e₂.symm _) = _
  rw [LinearEquiv.ofInjective_symm_apply]
  rfl

end SchanuelPhi

/-- **Schanuel's Lemma (Stacks Tag 00O3).**
Given two short exact sequences `0 → K → P₁ → M → 0` and `0 → L → P₂ → M → 0`
with `P₁`, `P₂` projective, there are `R`-linear isomorphisms
`φ : K × P₂ ≃ P₁ × L` and `ψ : P₁ × P₂ ≃ P₁ × P₂` fitting into a commutative
diagram of short exact sequences whose right-hand vertical map is the identity
on `M`. -/
@[stacks 00O3]
theorem schanuel
    {R : Type*} [Ring R]
    {K L P₁ P₂ M : Type*}
    [AddCommGroup K] [AddCommGroup L] [AddCommGroup P₁] [AddCommGroup P₂] [AddCommGroup M]
    [Module R K] [Module R L] [Module R P₁] [Module R P₂] [Module R M]
    (c₁ : K →ₗ[R] P₁) (p₁ : P₁ →ₗ[R] M) (c₂ : L →ₗ[R] P₂) (p₂ : P₂ →ₗ[R] M)
    (hP₁ : Module.Projective R P₁) (hP₂ : Module.Projective R P₂)
    -- first short exact sequence `0 → K → P₁ → M → 0`
    (hc₁ : Function.Injective c₁) (hp₁ : Function.Surjective p₁)
    (hex₁ : Function.Exact c₁ p₁)
    -- second short exact sequence `0 → L → P₂ → M → 0`
    (hc₂ : Function.Injective c₂) (hp₂ : Function.Surjective p₂)
    (hex₂ : Function.Exact c₂ p₂) :
    ∃ (φ : (K × P₂) ≃ₗ[R] (P₁ × L)) (ψ : (P₁ × P₂) ≃ₗ[R] (P₁ × P₂)),
      let topLeft : (K × P₂) →ₗ[R] (P₁ × P₂) := c₁.prodMap LinearMap.id
      let topRight : (P₁ × P₂) →ₗ[R] M := LinearMap.coprod p₁ 0
      let botLeft : (P₁ × L) →ₗ[R] (P₁ × P₂) := LinearMap.id.prodMap c₂
      let botRight : (P₁ × P₂) →ₗ[R] M := LinearMap.coprod 0 p₂
      -- (1) both rows are short exact sequences
      (Function.Injective topLeft ∧ Function.Surjective topRight ∧
        Function.Exact topLeft topRight) ∧
      (Function.Injective botLeft ∧ Function.Surjective botRight ∧
        Function.Exact botLeft botRight) ∧
      -- (3a) left square commutes: `(id, c₂) ∘ φ = ψ ∘ (c₁, id)`
      (botLeft.comp φ.toLinearMap = ψ.toLinearMap.comp topLeft) ∧
      -- (3b) right square commutes: `(0, p₂) ∘ ψ = (p₁, 0)`
      (botRight.comp ψ.toLinearMap = topRight) := by
  -- ===================================================================
  -- STEP 1.  Projective lifts s₁ : P₁ → P₂ and s₂ : P₂ → P₁.
  -- ===================================================================
  -- `p₂` is surjective and `P₁` projective, so lift `p₁ : P₁ → M` through `p₂` to get
  -- `s₁` with `p₂ ∘ s₁ = p₁`.  Symmetrically lift `p₂` through `p₁` to get `s₂` with
  -- `p₁ ∘ s₂ = p₂`.  Both lifts come from `Module.projective_lifting_property`.
  obtain ⟨s₁, (hs₁ : p₂.comp s₁ = p₁)⟩ :
      ∃ s₁ : P₁ →ₗ[R] P₂, p₂.comp s₁ = p₁ := by
    -- from projectivity of P₁ (hP₁) and surjectivity of p₂ (hp₂)
    have := hP₁
    exact Module.projective_lifting_property p₂ p₁ hp₂
  obtain ⟨s₂, (hs₂ : p₁.comp s₂ = p₂)⟩ :
      ∃ s₂ : P₂ →ₗ[R] P₁, p₁.comp s₂ = p₂ := by
    -- from projectivity of P₂ (hP₂) and surjectivity of p₁ (hp₁)
    have := hP₂
    exact Module.projective_lifting_property p₁ p₂ hp₁
  -- pointwise forms used repeatedly below
  have hs₁' : ∀ x, p₂ (s₁ x) = p₁ x := LinearMap.congr_fun hs₁
  have hs₂' : ∀ y, p₁ (s₂ y) = p₂ y := LinearMap.congr_fun hs₂
  -- ===================================================================
  -- STEP 2.  The middle isomorphism ψ : P₁ × P₂ ≃ₗ P₁ × P₂ (shear / transvection).
  --   ψ(x, y)   = (x - s₂ y,           s₁ x + y - s₁ (s₂ y))
  --   ψ⁻¹(u, v) = (u + s₂ v - s₂ (s₁ u),  v - s₁ u)
  -- ===================================================================
  set ψ : (P₁ × P₂) ≃ₗ[R] (P₁ × P₂) :=
    { toFun := fun w => (w.fst - s₂ w.snd, s₁ w.fst + w.snd - s₁ (s₂ w.snd))
      invFun := fun w => (w.fst + s₂ w.snd - s₂ (s₁ w.fst), w.snd - s₁ w.fst)
      map_add' x y := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, Prod.mk.injEq]
        constructor <;> abel
      map_smul' m x := by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Prod.smul_mk,
          smul_sub, smul_add]
      left_inv := by
        intro w
        apply Prod.ext
        · simp only [map_add, map_sub]
          abel
        · simp only [map_sub]
          abel
      right_inv := by
        intro w
        apply Prod.ext
        · simp only [map_sub]
          abel
        · simp only [map_add, map_sub]
          abel } with hψdef
  -- Right square: `(0,p₂) ∘ ψ = (p₁,0)`.
  have hrightSq : (LinearMap.coprod (0 : P₁ →ₗ[R] M) p₂).comp ψ.toLinearMap
      = LinearMap.coprod p₁ (0 : P₂ →ₗ[R] M) := by
    -- Pointwise: `(0,p₂)(ψ(x,y)) = p₂ (s₁ x + y - s₁ (s₂ y))`
    --   `= p₂ (s₁ x) + p₂ y - p₂ (s₁ (s₂ y)) = p₁ x + p₂ y - p₁ (s₂ y) = p₁ x + p₂ y - p₂ y = p₁
    -- x`.
    -- using `p₂ (s₁ (s₂ y)) = p₁ (s₂ y) = p₂ y`.
    apply LinearMap.ext
    rintro ⟨x, y⟩
    simp only [LinearMap.comp_apply, hψdef,
      LinearMap.coprod_apply, LinearMap.zero_apply, zero_add, add_zero]
    change p₂ (s₁ x + y - s₁ (s₂ y)) = p₁ x
    rw [map_sub, map_add, hs₁' x, hs₁' (s₂ y), hs₂' y]
    abel
  -- ===================================================================
  have htop := schanuel_topRow_exact (Q := P₂) c₁ p₁ hc₁ hp₁ hex₁
  have hbot := schanuel_botRow_exact (Q := P₁) c₂ p₂ hc₂ hp₂ hex₂
  -- ===================================================================
  -- STEP 4.  The induced isomorphism φ : K × P₂ ≃ₗ P₁ × L on kernels.
  --   φ(k, y) = (c₁ k - s₂ y,  c₂⁻¹ (s₁ (c₁ k) + y - s₁ (s₂ y))).
  -- The second component lies in `range c₂` because its `p₂`-image is `0`:
  --   `p₂ (s₁ (c₁ k) + y - s₁ (s₂ y)) = p₁ (c₁ k) + p₂ y - p₂ y = 0`  (using `p₁∘c₁=0`).
  -- Since `c₂` is injective there is a unique preimage in `L`, defining the 2nd component.
  -- φ, together with the left-square identity, comes from `schanuel_phi_of_psi`: ψ maps
  -- `range topLeft = ker topRight` isomorphically onto `range botLeft = ker botRight`
  -- (since `botRight ∘ ψ = topRight`), and both `topLeft`, `botLeft` are injective, so
  -- `φ := botLeft⁻¹ ∘ ψ ∘ topLeft` is a well-defined iso with `botLeft ∘ φ = ψ ∘ topLeft`.
  obtain ⟨φ, hleftSq⟩ := schanuel_phi_of_psi c₁ c₂ p₁ p₂ ψ hc₁ hc₂ hex₁ hex₂ hrightSq
  -- ===================================================================
  -- STEP 5.  Assemble.
  -- ===================================================================
  exact ⟨φ, ψ, htop, hbot, hleftSq, hrightSq⟩

#print axioms exact_prodMap_id_coprod_zero
#print axioms exact_id_prodMap_zero_coprod
#print axioms schanuel_topRow_exact
#print axioms schanuel_botRow_exact
#print axioms schanuel_phi_of_psi
#print axioms schanuel

end
