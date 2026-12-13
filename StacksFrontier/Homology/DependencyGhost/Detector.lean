module

/-!
# Dependency-ghost detector: implication legs as chains, pruning at graph level

This module formalizes the **ghost-composite pattern of [stacks 0FXH]**
(`StacksFrontier/Homology/DerivedCategory/StrongGenerator.lean`, the lemma
`StrongGeneration.comp_eq_zero_of_mem_triangEnvelopeIter` and the private
`IsGhostComposite` chain behind it) as a reusable, public detector for
**field-dependency schemas**: schemas whose vertices are constraint fields and
whose edges are derivation legs ("field `X` constrains a slot of field `Y`").
A leg is *ghost* when, at the pin valuation, it carries no homological
content — categorically, its realized morphism maps to zero under the relevant
homology functor; schema-wise, its constraint slot is vacuous.

## Carrier choice

The pattern offered two carriers: chain complexes of `ℚ`-vector spaces (raw
`Mathlib.ChainComplex`) versus the derived category `D(A)` of an abelian
category `A`. The 0FXH pattern — a *composite* of cohomologically zero maps
vanishing outright, not merely on homology — lives in `D(A)` together with its
triangulated-envelope bookkeeping (`ObjectProperty.triangEnvelopeIter`), and
the repo's public `StrongGeneration.comp_eq_zero_of_mem_triangEnvelopeIter` is
already stated there at this Mathlib pin. Re-stating the pattern over raw
`ChainComplex ℚ` would prove strictly less (there a composite zero on homology
stays a composite zero on homology, with no envelope upgrade). We therefore take:

* an **abstract layer**: a functor `H : C ⥤ D` into a category with zero
  morphisms, and `IsGhostLeg H f := H.map f = 0` — the exact hypothesis shape
  of 0FXH per degree, valid for any functorial content measure (so the same
  lemmas apply if the consumer later instantiates `H` with chain-complex
  homology, singular homology, etc.);
* a **concrete layer**: `C := DerivedCategory (ModuleCat R)` with
  `H := DerivedCategory.homologyFunctor C j`, where [stacks 0FXH] upgrades
  `n`-step ghost chains to zero from the `n`-th envelope stage; the schema
  application reads legs over `R := ℚ` because the published
  Alpöge–Buckmaster pin constants (`39/50`, `3/50`, `1000`, floors `50/3`,
  `√(50000/3)`) are exact rationals;
* a **combinatorial layer**: a finite `FieldWeb` (a list of legs over `Fin n`)
  with a decidable BFS closure; the pruning outputs are `Bool`-valued, so the
  ghost census of a concrete web is `decide`d, not postulated.

## Main results

All names are in the namespace `DependencyGhost`.

* `IsGhostLeg`, `isGhostLeg_postcomp`, `isGhostLeg_precomp`,
  `isGhostLeg_of_factor_left`, `isGhostLeg_of_factor_right`: ghost legs form a
  two-sided ideal under any functor; anything factoring through a ghost is
  ghost (the one-factor version of the 0FXH closure).
* `IsGhostChain`: the 0FXH ghost-chain predicate, ported **publicly** from the
  private `IsGhostComposite` of `DerivedCategory/StrongGenerator.lean`,
  generalized to an arbitrary ghost predicate closed under composition
  (`IsGhostPredicate`).
* `IsGhostChain.postcomp / .precomp / .comp / .isGhost / .shift`: composition
  closure — composing a ghost leg anywhere in a chain keeps the composite
  ghostly (pre, post, iterate, shift).
* `IsGhostChain.exists_composableArrows`: a ghost chain is (up to
  pre/post-composition) the hom of a `ComposableArrows` chain of ghost
  factors — port of the private closure lemma, so it feeds [stacks 0FXH]
  publicly.
* `isGhostChain_eq_zero_of_mem_triangEnvelopeIter`: the 0FXH conclusion,
  publicly — an `(n+1)`-step homological-ghost chain out of `⟨R[0]⟩ₙ` is zero
  in `D(R)`.
* `Leg`, `FieldWeb`, `Chain`, `survives`, `webReach`, `structGhost`,
  `deadLegs`, `ghostPrimaries`: the decidable graph layer.
* `Chain.hom_isGhost_of_notLive`, `isGhost_of_structGhost`: **the graph-level
  pruning theorem (subtree kill)** — if `structGhost W u v` (the leg exists in
  the web but every length-bounded support chain through it meets a
  zero-at-pin leg), then any leg realized as the composite of such a support
  chain is an `H`-ghost. Detecting one zero-class leg kills its whole
  downstream dependency subtree at graph level, decidable by BFS.
* `CellSystem`: the worked mini-example over the published 15-field
  `CellSystemCondition` schema (Alpöge–Buckmaster,
  `tristanbuckmaster/navier-stokes` @ `ad53419de079eb8f95f60313473374624a348546`,
  cited by hash; no package code is vendored — the package carries no
  license), with the measured leg web and pin valuation of the estate
  analysis `navier` @ `ef7cca5` (`docs/ab-schema-field-graph-1213.md`,
  `docs/ab-search-space-1213.md`).
* `CellSystem.ghostPrimaries_eq`, `CellSystem.deadLegs_eq`: `decide`d
  censuses — exactly 4 primary legs are vacuous at the pins (R1 ×3, D1 ×1)
  and exactly 19 derived legs of the measured web are structurally ghost.

## Correspondence with the consumer's analysis (honest reading)

AB-IMPROVE-1213's static analysis found **15/15 fields CONSUMED-DIRECT at the
literal level** (every field is projected in the live chain); this detector
does not contradict that — `CellSystem.literalCensus` re-proves exactly that
the measured web touches all 15 vertices. The ghost content is
**class-level**: the R1 trivial implications (`Real.sqrt`-nonneg clauses,
valid unconditionally in Lean), the R1 dominated duplicate (a clause
derivable from other fields' pins), and the D1 vacuous upper-bound slot
(`instantiation.target_eq` forces `vecNorm (targetGap q) = 0`, so the
`certificate.size` clause bounds nothing about `cert.coercivePin`). The
detector refines their analysis by computing which *derived* legs those
vacuous primaries invalidate at graph level — the whole `coercivePin_ge`
column and both `coercive*_ge` subtrees.

## Consumer and next action

Consumer: **AB-IMPROVE-1213** (navier). Next action: encode their full
field-graph (including the record-slot cluster of
`CellLayerBreakdownCompose.lean:171`) as a `FieldWeb n` in the edge-list
style of `CellSystem.cellSystemWeb`, supply the pin valuation `zeroAtPin`
from their interval measurements, then evaluate `deadLegs` / `structGhost`
(or instantiate `isGhost_of_structGhost` against a chain-complex realization
to upgrade the syntactic census to the semantic statement). Dominated legs
so produced can be dropped from the witness search without touching any
CONSUMED-DIRECT primary.

## References

* [Stacks Project, Tag 0FXH](https://stacks.math.columbia.edu/tag/0FXH) (the
  pattern ported here), via `StrongGeneration.comp_eq_zero_of_mem_triangEnvelopeIter`.
* Alpöge–Buckmaster, Navier–Stokes Lean package,
  `tristanbuckmaster/navier-stokes` @ `ad53419` (schema, cited by hash).
* estate analysis: `navier` `ef7cca5` — `docs/ab-schema-field-graph-1213.md`,
  `docs/ab-search-space-1213.md` (R1, D1, D2, the transfer-chain floors).
-/

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.ComposableArrows
public import Mathlib.CategoryTheory.Triangulated.Generators
public import StacksFrontier.Homology.DerivedCategory.StrongGenerator

@[expose] public section

open CategoryTheory

namespace DependencyGhost

universe u v

section Abstract

variable {C : Type u} {D : Type v} [Category C] [Category D] [HasZeroMorphisms D]

/-- **Ghost leg.** A morphism is a ghost for the content functor `H` when its
image under `H` is the zero morphism. Read schema-wise: the leg's induced map
on the relevant homology is zero, i.e. the constraint slot the leg feeds is
vacuous at the pin valuation. -/
def IsGhostLeg (H : C ⥤ D) {X Y : C} (f : X ⟶ Y) : Prop :=
  H.map f = 0

theorem isGhostLeg_postcomp {H : C ⥤ D} {X Y Z : C} {f : X ⟶ Y}
    (hf : IsGhostLeg H f) (g : Y ⟶ Z) : IsGhostLeg H (f ≫ g) := by
  show H.map (f ≫ g) = 0
  rw [Functor.map_comp, (show H.map f = 0 from hf), comp_zero]

theorem isGhostLeg_precomp {H : C ⥤ D} {X Y Z : C} {f : Y ⟶ Z}
    (hf : IsGhostLeg H f) (g : X ⟶ Y) : IsGhostLeg H (g ≫ f) := by
  show H.map (g ≫ f) = 0
  rw [Functor.map_comp, (show H.map f = 0 from hf), zero_comp]

/-- **Ghost factors.** A morphism that factors through a ghost is a ghost:
`f = g ≫ h` with `g` `H`-ghost forces `f` `H`-ghost, and dually. This is the
one-factor version of the 0FXH closure and the reason one vacuous slot in a
derivation chain kills the whole chain. -/
theorem isGhostLeg_of_factor_left {H : C ⥤ D} {X Y Z : C} (g : X ⟶ Z) (h : Z ⟶ Y)
    (hg : IsGhostLeg H g) {f : X ⟶ Y} (r : f = g ≫ h) : IsGhostLeg H f := by
  rw [r]; exact isGhostLeg_postcomp hg h

theorem isGhostLeg_of_factor_right {H : C ⥤ D} {X Y Z : C} (g : X ⟶ Z) (h : Z ⟶ Y)
    (hh : IsGhostLeg H h) {f : X ⟶ Y} (r : f = g ≫ h) : IsGhostLeg H f := by
  rw [r]; exact isGhostLeg_precomp hh g

/-- A ghost predicate on morphisms, closed under composition with arbitrary
morphisms on both sides. `IsGhostLeg H` and per-degree homological vanishing
are the instances used below. -/
class IsGhostPredicate {C : Type u} [Category C]
    (G : ∀ {X Y : C}, (X ⟶ Y) → Prop) : Prop where
  precomp : ∀ {X Y Z : C} (f : Y ⟶ Z) (g : X ⟶ Y), G f → G (g ≫ f)
  postcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), G f → G (f ≫ g)

/-- `IsGhostLeg H` is a ghost predicate: ghosts are a two-sided ideal, purely
by functoriality. -/
instance (H : C ⥤ D) : IsGhostPredicate (C := C) (fun {X Y} (f : X ⟶ Y) => IsGhostLeg H f) where
  precomp := fun f g hg => isGhostLeg_precomp hg g
  postcomp := fun f g hg => isGhostLeg_postcomp hg g

/-- **The 0FXH ghost-chain predicate, ported publicly.**
`IsGhostChain G n f` says `f` factors as a chain of `n` `G`-ghost legs
followed by an arbitrary leg — the recursive shape of the private
`IsGhostComposite` of `DerivedCategory/StrongGenerator.lean` (the chain behind
[stacks 0FXH]), generalized from per-degree homology vanishing to an
arbitrary ghost predicate closed under composition. At `n = 0` every morphism
is a chain (an empty ghost prefix), matching the original. -/
def IsGhostChain {C : Type u} [Category C] (G : ∀ {X Y : C}, (X ⟶ Y) → Prop) :
    (n : ℕ) → {X Y : C} → (X ⟶ Y) → Prop
  | 0, _, _, _ => True
  | n + 1, X, Y, f => ∃ (Z : C) (g : X ⟶ Z) (h : Z ⟶ Y),
      G g ∧ IsGhostChain G n h ∧ g ≫ h = f

variable {G : ∀ {X Y : C}, (X ⟶ Y) → Prop} [IsGhostPredicate G]

theorem composableArrows_precomp_hom {n : ℕ} (F : ComposableArrows C n)
    {X : C} (f : X ⟶ F.left) :
    (F.precomp f).hom = f ≫ F.hom := by
  cases n with
  | zero =>
    show f = f ≫ F.map (𝟙 _)
    rw [F.map_id, Category.comp_id]
  | succ n => rfl

/-- Postcomposition closure: appending any leg after a ghost chain leaves the
composite ghostly (the chain's ghost prefix is untouched). -/
theorem IsGhostChain.postcomp {n : ℕ} {X Y Z : C} {f : X ⟶ Y}
    (hf : IsGhostChain G n f) (g : Y ⟶ Z) : IsGhostChain G n (f ≫ g) := by
  induction n generalizing X Y Z with
  | zero => trivial
  | succ n ih =>
    obtain ⟨T, a, b, ha, hb, rfl⟩ := hf
    exact ⟨T, a, b ≫ g, ha, ih hb g, (Category.assoc _ _ _).symm⟩

/-- Precomposition closure: precomposing a ghost chain with any leg keeps it
ghostly, because the first ghost factor still dominates the composite. -/
theorem IsGhostChain.precomp {n : ℕ} {X Y Z : C} {f : Y ⟶ Z}
    (hf : IsGhostChain G n f) (g : X ⟶ Y) : IsGhostChain G n (g ≫ f) := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨T, a, b, ha, hb, rfl⟩ := hf
    refine ⟨T, g ≫ a, b, IsGhostPredicate.precomp a g ha, hb, Category.assoc _ _ _⟩

/-- Iterate closure: an `n`-ghost chain followed by an `m`-ghost chain is an
`(n + m)`-ghost chain. -/
theorem IsGhostChain.comp {n m : ℕ} {X Y Z : C} {f : X ⟶ Y}
    (hf : IsGhostChain G n f) (g : Y ⟶ Z) (hg : IsGhostChain G m g) :
    IsGhostChain G (n + m) (f ≫ g) := by
  induction n generalizing X Y Z f with
  | zero =>
      rw [Nat.zero_add]
      exact IsGhostChain.precomp hg f
  | succ n ih =>
      obtain ⟨T, a, b, ha, hb, rfl⟩ := hf
      rw [Nat.succ_add]
      refine ⟨T, a, b ≫ g, ha, ih hb g hg, ?_⟩
      rw [Category.assoc]

/-- A chain with at least one ghost step is itself ghost for `G`: this is the
"composite of `n` cohomologically zero morphisms is cohomologically zero"
half of the 0FXH pattern. -/
theorem IsGhostChain.isGhost {n : ℕ} {X Y : C} {f : X ⟶ Y}
    (hf : IsGhostChain G (n + 1) f) : G f := by
  obtain ⟨T, a, b, ha, _hb, rfl⟩ := hf
  exact IsGhostPredicate.postcomp a b ha

/-- A ghost chain is exactly the hom of a `ComposableArrows` chain of ghost
factors, up to pre/post composition: port of the private
`IsGhostComposite.exists_composableArrows` of
`DerivedCategory/StrongGenerator.lean`, so it can feed [stacks 0FXH]
publicly. -/
theorem IsGhostChain.exists_composableArrows {n : ℕ} {X Y : C} {f : X ⟶ Y}
    (hf : IsGhostChain G n f) :
    ∃ (F : ComposableArrows C n) (e : X ≅ F.left) (g : F.right ⟶ Y),
      e.hom ≫ F.hom ≫ g = f ∧
      ∀ (i : ℕ) (hi : i < n), G (F.map' i (i + 1)) := by
  induction n generalizing X Y with
  | zero =>
    refine ⟨ComposableArrows.mk₀ X, Iso.refl X, f, ?_, fun i hi => by omega⟩
    show 𝟙 X ≫ 𝟙 X ≫ f = f
    simp
  | succ n ih =>
    obtain ⟨Z, a, b, ha, hb, rfl⟩ := hf
    obtain ⟨F, e, g, hfg, hF⟩ := ih hb
    refine ⟨F.precomp (a ≫ e.hom), Iso.refl X, g, ?_, ?_⟩
    · simp only [Iso.refl_hom, Category.id_comp, composableArrows_precomp_hom,
        Category.assoc, hfg]
    · intro i hi
      cases i with
      | zero =>
        show G (a ≫ e.hom)
        exact IsGhostPredicate.postcomp a e.hom ha
      | succ i => exact hF i (by omega)

end Abstract

section DerivedGhost

variable {C : Type u} [Abelian C]

/-- **Homological ghost** (derived layer): the 0FXH hypothesis itself — the
map induces zero on cohomology in every degree. -/
def DerivedHomologyGhost {X Y : DerivedCategory C} (f : X ⟶ Y) : Prop :=
  ∀ j : ℤ, IsGhostLeg (DerivedCategory.homologyFunctor C j) f

instance : IsGhostPredicate (C := DerivedCategory C) DerivedHomologyGhost where
  precomp := by
    intro X Y Z f g hg j
    show (DerivedCategory.homologyFunctor C j).map (g ≫ f) = 0
    have hj : (DerivedCategory.homologyFunctor C j).map f = 0 := hg j
    rw [Functor.map_comp, hj, zero_comp]
  postcomp := by
    intro X Y Z f g hg j
    show (DerivedCategory.homologyFunctor C j).map (f ≫ g) = 0
    have hj : (DerivedCategory.homologyFunctor C j).map f = 0 := hg j
    rw [Functor.map_comp, hj, comp_zero]

/-- Shift closure ported from the private `IsGhostComposite.shift` of
`DerivedCategory/StrongGenerator.lean`: a ghost chain shifted by any degree is
again a ghost chain (cohomology of a shift is a shift of cohomology). -/
theorem IsGhostChain.shift {n : ℕ} {X Y : DerivedCategory C} {f : X ⟶ Y}
    (hf : IsGhostChain DerivedHomologyGhost n f) (k : ℤ) :
    IsGhostChain DerivedHomologyGhost n (f⟦k⟧') := by
  induction n generalizing X Y with
  | zero => trivial
  | succ n ih =>
    obtain ⟨Z, g, h, hg, hh, rfl⟩ := hf
    refine ⟨Z⟦k⟧, g⟦k⟧', h⟦k⟧', ?_, ih hh, (Functor.map_comp _ _ _).symm⟩
    intro i
    let e := Functor.ShiftSequence.shiftIso
      (F := DerivedCategory.homologyFunctor C 0) k i (k + i) rfl
    have he := e.hom.naturality g
    change (DerivedCategory.homologyFunctor C i).map (g⟦k⟧') ≫ e.hom.app Z =
      e.hom.app X ≫ (DerivedCategory.homologyFunctor C (k + i)).map g at he
    have hkgi : (DerivedCategory.homologyFunctor C (k + i)).map g = 0 := hg (k + i)
    rw [hkgi, comp_zero] at he
    exact (cancel_mono (e.hom.app Z)).1 (by simpa using he)

/-- **Ghost composite vanishing (0FXH pattern, public port).** An `(n+1)`-step
chain of homologically ghost morphisms out of the stage `⟨R[0]⟩ₙ` of the
triangulated envelope of `R[0]` is zero in `D(R)`. This is the content of the
private `ghostComposite_eq_zero_of_mem_triangEnvelopeIter`
(`DerivedCategory/StrongGenerator.lean:582`), re-proved publicly here through
the public [stacks 0FXH] lemma `StrongGeneration.comp_eq_zero_of_mem_triangEnvelopeIter`
and the ports above. For the schema detector this is the soundness backbone:
any derivation leg whose support is a chain through detected zero slots
carries no content. -/
theorem isGhostChain_eq_zero_of_mem_triangEnvelopeIter {R : Type u} [Ring R]
    {n : ℕ} {X Y : DerivedCategory (ModuleCat.{u} R)} {f : X ⟶ Y}
    (hf : IsGhostChain (DerivedHomologyGhost (C := ModuleCat.{u} R)) (n + 1) f)
    (hX :
      (ObjectProperty.singleton
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)))
        .triangEnvelopeIter n X) :
    f = 0 := by
  obtain ⟨F, e, g, hfg, hF⟩ := hf.exists_composableArrows
  have hFleft :=
    (ObjectProperty.singleton
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)))
        .triangEnvelopeIter n |>.prop_of_iso e hX
  have hz := StrongGeneration.comp_eq_zero_of_mem_triangEnvelopeIter
    (n + 1) (by omega) F (by simpa only [Nat.add_sub_cancel] using hFleft)
    (by intro i hi j; exact hF i hi j)
  rw [← hfg, hz, zero_comp, comp_zero]

end DerivedGhost

/-! ## The decidable graph layer -/

variable {n : ℕ}

/-- **Dependency leg.** `src` constrains a slot of `tgt` at the pins;
`zeroAtPin = true` records that the leg's slot is cohomologically zero at the
pin valuation — a ghost leg (the measured instance: the Alpöge–Buckmaster
`size` clause bounds `cert.coercivePin` only through `vecNorm (targetGap q)`,
and `instantiation.target_eq` pins that factor to `0`). -/
structure Leg (n : ℕ) where
  src : Fin n
  tgt : Fin n
  zeroAtPin : Bool

/-- A finite field-dependency web: a list of derivation legs over `n` fields.
Parallel legs between the same pair are distinct entries, so a vacuous slot
can be ghost while another leg between the same two fields stays live. -/
def FieldWeb (n : ℕ) := List (Leg n)

def Leg.live (e : Leg n) : Bool := !e.zeroAtPin

/-- One BFS extension: `v` is entered from `seen` along a web leg. -/
def webStep (W : FieldWeb n) (seen : Fin n → Bool) (v : Fin n) : Bool :=
  W.any fun e => seen e.src && e.tgt == v

/-- One BFS extension along **live** legs only. -/
def liveStep (W : FieldWeb n) (seen : Fin n → Bool) (v : Fin n) : Bool :=
  W.any fun e => e.live && seen e.src && e.tgt == v

/-- `closure step k s` is the `k`-step BFS closure of `s`: the set of vertices
entered from `s` by a chain of at most `k` allowed steps. On `Fin n` the
transitive closure saturates by step `n` (a simple chain has at most `n - 1`
legs), which is what makes the pruning decidable. -/
def closure (step : (Fin n → Bool) → Fin n → Bool) :
    ℕ → (Fin n → Bool) → Fin n → Bool
  | 0, s, v => s v
  | k + 1, s, v => closure step k s v || step (closure step k s) v

theorem closure_zero (step : (Fin n → Bool) → Fin n → Bool)
    (s : Fin n → Bool) (v : Fin n) : closure step 0 s v = s v := rfl

theorem closure_succ (step : (Fin n → Bool) → Fin n → Bool) (k : ℕ)
    (s : Fin n → Bool) (v : Fin n) :
    closure step (Nat.succ k) s v = (closure step k s v || step (closure step k s) v) := rfl

/-- If `s` already contains `v`, every closure stage contains `v`. -/
theorem closure_seed_le (step : (Fin n → Bool) → Fin n → Bool)
    {s : Fin n → Bool} {v : Fin n} {k : ℕ} (h : s v = true) :
    closure step k s v = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [closure_succ, Bool.or_eq_true]
    exact Or.inl ih

/-- Closure is monotone in the step budget. -/
theorem closure_le (step : (Fin n → Bool) → Fin n → Bool) {k m : ℕ}
    {s : Fin n → Bool} {v : Fin n} (h : closure step k s v = true) :
    closure step (k + m) s v = true := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Nat.add_succ, closure_succ, Bool.or_eq_true]
    exact Or.inl ih

/-- One closure step as function iteration. -/
def stepMap (step : (Fin n → Bool) → Fin n → Bool) (s : Fin n → Bool) : Fin n → Bool :=
  fun v => s v || step s v

theorem closure_iterate (step : (Fin n → Bool) → Fin n → Bool) :
    ∀ (k : ℕ) (s : Fin n → Bool), closure step k s = (stepMap step)^[k] s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
      intro s
      funext v
      have h1 : closure step (k + 1) s v = stepMap step (closure step k s) v := rfl
      rw [h1, ih, Function.iterate_succ_apply']

theorem closure_add (step : (Fin n → Bool) → Fin n → Bool) (a b : ℕ)
    (s : Fin n → Bool) :
    closure step (a + b) s = closure step b (closure step a s) := by
  have hf : (stepMap step)^[a + b] = (stepMap step)^[b] ∘ (stepMap step)^[a] := by
    rw [Nat.add_comm, Function.iterate_add]
  calc closure step (a + b) s
      = (stepMap step)^[a + b] s := (closure_iterate step (a + b) s).symm
    _ = (stepMap step)^[b] ((stepMap step)^[a] s) := by rw [hf]
    _ = closure step b (closure step a s) := by
        rw [closure_iterate]

/-- `webReach W u v` says a support chain from `u` to `v` exists in the web
(raw legs, ghosts included): the leg is asserted at literal level. -/
def webReach (W : FieldWeb n) (u v : Fin n) : Bool :=
  closure (webStep W) n (fun w => w == u) v

/-- `survives W u v` says the leg `u → v` has a support chain of live legs
only — it carries content at the pins. -/
def survives (W : FieldWeb n) (u v : Fin n) : Bool :=
  closure (liveStep W) n (fun w => w == u) v && u != v

/-- **Structurally ghost.** The leg `u → v` exists in the web but every
support chain through it meets a zero-at-pin leg: the pair's constraint
content runs only through detected ghosts, so the whole leg is ghost at graph
level and is pruned. Self-pairs are excluded: pruning targets legs between
distinct fields. -/
def structGhost (W : FieldWeb n) (u v : Fin n) : Bool :=
  u != v && webReach W u v && !survives W u v

/-- The pruning output of the detector: all structurally ghost legs of the web.
Decidable — a `Finset` of field pairs computed by BFS. -/
def deadLegs (W : FieldWeb n) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun p => structGhost W p.1 p.2

/-- The primary legs the pin valuation marks vacuous. -/
def ghostPrimaries (W : FieldWeb n) : List (Leg n) :=
  W.filter fun e => e.zeroAtPin

/-- **Support chain** (data, so morphism composites can be built from it):
a nonempty, composable sequence of web legs from `u` to `v`. -/
inductive Chain (W : FieldWeb n) : Fin n → Fin n → Type
  | edge (e : Leg n) (he : e ∈ W) : Chain W e.src e.tgt
  | comp {u v w : Fin n} (c : Chain W u v) (d : Chain W v w) : Chain W u w

def Chain.length {W : FieldWeb n} {u v : Fin n} : Chain W u v → ℕ
  | .edge _ _ => 1
  | .comp c d => c.length + d.length

def Chain.isLive {W : FieldWeb n} {u v : Fin n} : Chain W u v → Bool
  | .edge e _ => e.live
  | .comp c d => c.isLive && d.isLive

/-- The composite of a support chain under an edge realization
`E : ∀ a b, X a ⟶ X b` (only values at web legs are used). -/
def Chain.hom {C : Type u} [Category C] {W : FieldWeb n} {a b : Fin n}
    (X : Fin n → C) (E : ∀ u v : Fin n, X u ⟶ X v) : Chain W a b → X a ⟶ X b
  | .edge e _ => E e.src e.tgt
  | .comp c d => c.hom X E ≫ d.hom X E

/-- Monotonicity of one live step: a pointwise-larger seen set enters more
vertices. -/
theorem liveStep_mono {W : FieldWeb n} {s t : Fin n → Bool}
    (hst : ∀ w, s w = true → t w = true) (v : Fin n)
    (h : liveStep W s v = true) : liveStep W t v = true := by
  simp only [liveStep, List.any_eq_true] at h ⊢
  obtain ⟨e, he, h⟩ := h
  obtain ⟨h1, h2, h3⟩ : e.live = true ∧ s e.src = true ∧ e.tgt == v = true := by
    simpa using h
  exact ⟨e, he, by simp [h1, hst e.src h2, h3]⟩

/-- BFS is monotone in the starting set: a larger set (pointwise in the
`Bool` order) reaches at least as much at every step budget. -/
theorem closure_live_mono {W : FieldWeb n} :
    ∀ {k : ℕ} {s t : Fin n → Bool}, (∀ w, s w = true → t w = true) → ∀ {v : Fin n},
      closure (liveStep W) k s v = true → closure (liveStep W) k t v = true := by
  intro k
  induction k with
  | zero =>
      intro s t hst v h
      rw [closure_zero] at h ⊢
      exact hst v h
  | succ k ih =>
      intro s t hst v h
      rw [closure_succ] at h ⊢
      rw [Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (ih hst h)
      · exact Or.inr (liveStep_mono (fun w hw => ih hst hw) v h)

/-- BFS completeness, bounded form: a live support chain of its own length
reaches its target from the seed `{u}`. -/
theorem Chain.reach_self {W : FieldWeb n} {u v : Fin n} (c : Chain W u v)
    (hl : c.isLive = true) :
    closure (liveStep W) c.length (fun w => w == u) v = true := by
  induction c with
  | @edge e he =>
      have heL : e.live = true := by simpa [Chain.isLive] using hl
      show closure (liveStep W) 1 (fun w => w == e.src) e.tgt = true
      rw [show (1 : ℕ) = Nat.succ 0 from rfl, closure_succ, Bool.or_eq_true]
      refine Or.inr ?_
      simp only [liveStep, List.any_eq_true]
      exact ⟨e, he, by simp [heL, closure_zero]⟩
  | @comp u w v c d ihc ihd =>
      obtain ⟨hcl, hdL⟩ : c.isLive = true ∧ d.isLive = true := by
        simpa [Chain.isLive] using hl
      show closure (liveStep W) (c.length + d.length) (fun x => x == u) v = true
      rw [closure_add]
      refine closure_live_mono ?_ (ihd hdL)
      intro x hx
      by_cases hxw : x = w
      · subst hxw; exact ihc hcl
      · exact absurd (by simpa using hx) hxw

/-- BFS completeness: a live support chain of length `≤ k` puts `v` in the
`k`-step live closure of any set containing `u`. -/
theorem Chain.reach {W : FieldWeb n} {u v : Fin n} (c : Chain W u v) (s : Fin n → Bool)
    (hs : s u = true) (hl : c.isLive = true) (k : ℕ) (hlen : c.length ≤ k) :
    closure (liveStep W) k s v = true := by
  obtain ⟨m, rfl⟩ : ∃ m, k = c.length + m := ⟨k - c.length, by omega⟩
  have hself : closure (liveStep W) c.length (fun w => w == u) v = true := c.reach_self hl
  refine closure_live_mono ?_ (closure_le (liveStep W) hself)
  intro x hx
  have hxu : x = u := by simpa using hx
  subst hxu
  exact hs

/-- A live support chain between distinct fields establishes survival. -/
theorem Chain.survives_of_live {W : FieldWeb n} {u v : Fin n} (c : Chain W u v)
    (hl : c.isLive = true) (hlen : c.length ≤ n) (hu : u ≠ v) :
    survives W u v = true := by
  simp only [survives, Bool.and_eq_true]
  exact ⟨c.reach (fun w => w == u) (by simp) hl n hlen, by simpa using hu⟩

/-- **Factor-ghost closure at chain level.** A support chain that is not live
(i.e. contains a zero-at-pin leg) realizes as an `H`-ghost under any
realization in which zero-at-pin legs are `H`-ghosts: the composite factors
through the ghost, and ghosts are a two-sided ideal (`IsGhostLeg`). -/
theorem Chain.hom_isGhost_of_notLive
    {W : FieldWeb n} {C D : Type*} [Category C] [Category D] [HasZeroMorphisms D]
    (H : C ⥤ D) {X : Fin n → C} (E : ∀ u v : Fin n, X u ⟶ X v)
    (hsound : ∀ (e : Leg n), e ∈ W → e.zeroAtPin = true → IsGhostLeg H (E e.src e.tgt))
    {u v : Fin n} (c : Chain W u v) (hnl : c.isLive = false) :
    IsGhostLeg H (c.hom X E) := by
  induction c with
  | edge e he =>
      show IsGhostLeg H (E e.src e.tgt)
      simp only [Chain.isLive] at hnl
      cases hzp : e.zeroAtPin with
      | true => exact hsound e he hzp
      | false =>
          simp only [Leg.live] at hnl
          rw [hzp, Bool.not_false] at hnl
          exact absurd hnl (by decide)
  | comp c d ihc ihd =>
      simp only [Chain.isLive, Chain.hom] at hnl ⊢
      by_cases hcl : c.isLive = true
      · rw [hcl, Bool.true_and] at hnl
        exact isGhostLeg_precomp (ihd hnl) _
      · cases hc : c.isLive with
        | true => contradiction
        | false => exact isGhostLeg_postcomp (ihc hc) _

/-- **Graph-level pruning (subtree kill).** Let the leg `u → v` be
structurally ghost under the pin valuation (`structGhost W u v`, computed —
decidable on every finite web), and suppose the consumer realizes the leg
`l u v` as the composite of a support chain of the web (length `≤ n`, which
any support chain may be loop-erased to). Then `l u v` is an `H`-ghost: it
carries no homological content, so the leg is prunable at graph level — and
every leg whose only support runs through a zero-at-pin leg dies with it. -/
theorem isGhost_of_structGhost
    {W : FieldWeb n} {C D : Type*} [Category C] [Category D] [HasZeroMorphisms D]
    (H : C ⥤ D) {X : Fin n → C} (l : ∀ u v : Fin n, X u ⟶ X v)
    (E : ∀ u v : Fin n, X u ⟶ X v)
    (hsound : ∀ (e : Leg n), e ∈ W → e.zeroAtPin = true → IsGhostLeg H (E e.src e.tgt))
    {u v : Fin n} (hdead : structGhost W u v = true)
    (c : Chain W u v) (hle : c.length ≤ n) (hl : l u v = c.hom X E) :
    IsGhostLeg H (l u v) := by
  rw [hl]
  refine Chain.hom_isGhost_of_notLive H E hsound c ?_
  cases h : c.isLive with
  | true =>
      simp only [structGhost, Bool.and_eq_true] at hdead
      obtain ⟨hu, _hr, hn⟩ := hdead
      rw [Bool.not_eq_true] at hn
      rw [Chain.survives_of_live c h hle (by simpa using hu)] at hn
      simp at hn
  | false => exact h

end DependencyGhost

/-! ## Worked mini-example: the published 15-field `CellSystemCondition` web

The vertices are the 15 fields of the Alpöge–Buckmaster
`Breakdown.CertCell.CellLayerSystem.CellSystemCondition`
(`tristanbuckmaster/navier-stokes` @ `ad53419`; cited by hash, nothing
vendored — reference-by-hash is the estate posture for that unlicensed
package). The legs and the `zeroAtPin` valuation reproduce the measured
findings of `navier` @ `ef7cca5`
(`docs/ab-schema-field-graph-1213.md`, `docs/ab-search-space-1213.md`):

* **R1** (literal duplicates / trivial implications):
  `coerciveL2_ge`/`coercivePin_ge` ⟹ the `certificate` nonneg clauses are
  valid unconditionally (`Real.sqrt ≥ 0` in Lean), so those legs carry no
  pin content; `cell` ⟹ `shape_valueSets.weight_pos` is derivable from
  `cell.weightFn_eq` + `shape.weight_const`, a dominated duplicate.
* **D1** (vacuous upper-bound slot): `instantiation.target_eq` forces
  `vecNorm (targetGap q) = 0`, and the `certificate.size` clause bounds
  `cert.coercivePin` only through that factor, so the leg
  `certificate → coercivePin_ge` is empty at the pins — any value (the docs
  set `cert.coercivePin := 130`) satisfies it.
* **D2** (degeneracy guards elsewhere): the nondegeneracy of
  `certificate`'s denominators is carried by the `cell` and
  `shape_valueSets` legs, so those stay live.
* Pin floors (measured, rational-exact): `coerciveL2 ≥ 50/3 ≈ 16.667`
  (structural floor, elasticity `16.667` per unit `epsSup`),
  `coercivePin ≥ √(50000/3) ≈ 129.099`,
  `rowBound ≥ √(400(1+2⁻¹⁸)/(3/50)) ≈ 81.646`, `defectBound q < 1/2000`. -/

namespace DependencyGhost.CellSystem

/-- Field vertices of the published bundle, in source order. -/
def cell : Fin 15 := 0
def shapeValueSets : Fin 15 := 1
def entryConditions : Fin 15 := 2
def enclosureNumbers : Fin 15 := 3
def coerciveL2Ge : Fin 15 := 4
def coercivePinGe : Fin 15 := 5
def certificate : Fin 15 := 6
def instantiation : Fin 15 := 7
def offsetExpansion : Fin 15 := 8
def shiftNumbers : Fin 15 := 9
def frozenForm : Fin 15 := 10
def adjointQuadratic : Fin 15 := 11
def adjointLinks : Fin 15 := 12
def potentialEntries : Fin 15 := 13
def adjointDefect : Fin 15 := 14

/-- Field names in vertex order, the name↔index correspondence of the published
`CellSystemCondition` bundle. -/
def fieldNames : List String :=
  ["cell", "shape_valueSets", "entry_conditions", "enclosure_numbers",
    "coerciveL2_ge", "coercivePin_ge", "certificate", "instantiation",
    "offset_expansion", "shift_numbers", "frozen_form", "adjoint_quadratic",
    "adjoint_links", "potential_entries", "adjoint_defect"]

/-- Helper constructor for the measured web. -/
def leg (u v : Fin 15) (z : Bool) : Leg 15 := ⟨u, v, z⟩

/-- The measured 15-field dependency web (`navier` @ `ef7cca5`). -/
def cellSystemWeb : FieldWeb 15 :=
  [ -- D2 + §2.4/§2.5: pinned constants (39/50, 3/50) and the pair_surrogate
    -- budget feed certificate's clauses: genuine content, live.
    leg cell certificate false,
    -- R1 item 4: weight_pos is derivable from cell.weightFn_eq +
    -- shape.weight_const — dominated duplicate clause, ghost at pins.
    leg cell shapeValueSets true,
    -- D2: shape.weight_pos guards certificate's denominators — live.
    leg shapeValueSets certificate false,
    -- table row entry_conditions: admissible ⟹ coercive record slot — live.
    leg entryConditions certificate false,
    -- §2.3: enclosure_numbers are the eps ceilings — live.
    leg enclosureNumbers certificate false,
    -- R1: coerciveL2_nonneg follows from Real.sqrt ≥ 0 unconditionally —
    -- implication valid, content zero at pins: ghost.
    leg coerciveL2Ge certificate true,
    -- R1: same for coercivePin_nonneg — ghost.
    leg coercivePinGe certificate true,
    -- D1: the size clause bounds cert.coercivePin only through
    -- vecNorm(targetGap q) = 0 (instantiation.target_eq, SD:3050) —
    -- vacuous upper-bound slot: ghost.
    leg certificate coercivePinGe true,
    -- table row instantiation: shiftValid_of_parts (h.instantiation.1) —
    -- distinct from the D1 slot and genuinely consumed: live.
    leg instantiation certificate false,
    -- table row offset_expansion: period_eq/multiplier_eq — live.
    leg offsetExpansion certificate false,
    -- table row shift_numbers: gap_sum/shift_sum — live.
    leg shiftNumbers certificate false,
    -- table row frozen_form: hM bridge — live.
    leg frozenForm certificate false,
    -- table row adjoint_quadratic: hQ bridge — live.
    leg adjointQuadratic certificate false,
    -- table row adjoint_links: hAS/fitted_empty — live.
    leg adjointLinks certificate false,
    -- §2.1: potential_entries closes the params box — live.
    leg potentialEntries certificate false,
    -- table row adjoint_defect: hA bridge — live.
    leg adjointDefect certificate false,
    -- R1 item 2: certificate.scale_ne_zero (∀ j) restricts to
    -- adjoint_defect.coordBound_stiff (∀ i ∈ adjointSet) — a proper
    -- restriction with real content: live.
    leg certificate adjointDefect false]

/-- D1's mechanism, computed exactly: the `size`-clause term is
`cert.coercivePin * vecNorm (targetGap q)`; with the factor pinned to `0`
(the published clause bounds the term by `1/2000`), every `cert.coercivePin`
satisfies the clause, so it constrains nothing — the leg is vacuous. -/
theorem sizeClause_vacuous : ∀ p : ℚ, p * 0 ≤ 1 / 2000 := by
  intro p
  rw [mul_zero]
  norm_num

/-- The measured pin floors, rational-exact (`navier` @ `ef7cca5` §3): the
transfer-chain domination `coerciveL2_floor = 50/3 < 129 < √(50000/3) =
coercivePin_floor`, pinning the gap the detector prices. -/
theorem pinFloors_domination : (50 : ℚ) / 3 < 129 ∧
    (129 : ℚ) ^ 2 < 50000 / 3 ∧ (1291 / 10 : ℚ) ^ 2 > 50000 / 3 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Ghost primaries, computed.** Exactly the four legs whose slots are
vacuous at the pins (R1 items 1, 3, 4 and D1). -/
theorem ghostPrimaries_eq :
    ghostPrimaries cellSystemWeb =
      [leg cell shapeValueSets true, leg coerciveL2Ge certificate true,
        leg coercivePinGe certificate true, leg certificate coercivePinGe true] := by
  decide

/-- **The pruning census, computed.** Given the measured web and the D1/R1
pin valuation, `structGhost` holds for exactly these 19 derived legs:

* the whole `coercivePin_ge` column (14 legs): the only leg into the pin
  field is the D1-vacuous `certificate → coercivePin_ge`, so *no* field can
  constrain `coercivePin_ge` through any content-carrying support — matching
  "no computed quantity is constrained by field 6 … any witness sets it to
  130";
* the `coerciveL2_ge` and `coercivePin_ge` subtrees (4 legs): both fields
  enter the web only through the R1 trivial `√`-nonneg legs, so their
  derived legs `(→ certificate)` and `(→ adjoint_defect)` are ghost too —
  the subtree kill in action: two detected zero legs delete six derived
  legs at once together with the pin column;
* the R1 duplicate `(cell, shape_valueSets)` (1 leg).

Every CONSUMED-DIRECT primary that is not vacuous at the pins survives, and
each of the other 13 fields still reaches `certificate` and
`adjoint_defect` through live legs — the detector refines the analysis at
class level; it does not contradict `15/15` at literal level. -/
theorem deadLegs_eq :
    (deadLegs cellSystemWeb : Finset (Fin 15 × Fin 15)) =
      {(cell, coercivePinGe), (shapeValueSets, coercivePinGe),
        (entryConditions, coercivePinGe), (enclosureNumbers, coercivePinGe),
        (coerciveL2Ge, coercivePinGe), (certificate, coercivePinGe),
        (instantiation, coercivePinGe), (offsetExpansion, coercivePinGe),
        (shiftNumbers, coercivePinGe), (frozenForm, coercivePinGe),
        (adjointQuadratic, coercivePinGe), (adjointLinks, coercivePinGe),
        (potentialEntries, coercivePinGe), (adjointDefect, coercivePinGe),
        (coerciveL2Ge, certificate), (coerciveL2Ge, adjointDefect),
        (coercivePinGe, certificate), (coercivePinGe, adjointDefect),
        (cell, shapeValueSets)} := by
  decide

/-- **Literal-level census (the 15/15 CONSUMED-DIRECT fact is preserved):**
every field of the published bundle is an endpoint of at least one measured
leg — nothing is unused at the syntactic level. -/
theorem literalCensus :
    ∀ v : Fin 15, cellSystemWeb.any (fun e => e.src == v || e.tgt == v) = true := by
  intro v
  fin_cases v <;> decide

/-- All thirteen non-vacuous primary legs survive the pruning — the ghosts
live at the slot/subtree level, not in the direct-consumption surface. -/
theorem livePrimaries_survive :
    List.filter (fun p : Fin 15 × Fin 15 => survives cellSystemWeb p.1 p.2)
        [(cell, certificate), (shapeValueSets, certificate),
          (entryConditions, certificate), (enclosureNumbers, certificate),
          (instantiation, certificate), (offsetExpansion, certificate),
          (shiftNumbers, certificate), (frozenForm, certificate),
          (adjointQuadratic, certificate), (adjointLinks, certificate),
          (potentialEntries, certificate), (adjointDefect, certificate),
          (certificate, adjointDefect)] =
      [(cell, certificate), (shapeValueSets, certificate),
        (entryConditions, certificate), (enclosureNumbers, certificate),
        (instantiation, certificate), (offsetExpansion, certificate),
        (shiftNumbers, certificate), (frozenForm, certificate),
        (adjointQuadratic, certificate), (adjointLinks, certificate),
        (potentialEntries, certificate), (adjointDefect, certificate),
        (certificate, adjointDefect)] := by
  decide

end DependencyGhost.CellSystem
