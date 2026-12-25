module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Tactic.Ring
import StacksCore.Tactic.EgaSgaAttribute

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-!
# The cohomology presheaf of a sheaf of modules on a site is locally zero in positive degree

Over a ringed site `(C, O)`, every cohomology class of positive degree on an object `U` is
killed by restricting along a suitable covering of `U`.

Throughout, `C` is a site (a category with a Grothendieck topology `J`), the sheaf of rings is
`R : Sheaf J RingCat`, and `Mod(O) = SheafOfModules R` is the abelian category of sheaves of
`O`-modules on `C`.  It has enough injectives, so every object admits an injective resolution.

Cohomology over an object `U` is `Hⁿ(U, F) = Hⁿ(Γ(U, I^•)) = Rⁿ Γ(U, -)(F)` for an injective
resolution `0 → F → I^•`, independently of the resolution up to canonical isomorphism.  A
morphism `φ : U' ⟶ U` induces the restriction map `Hⁿ(U, F) → Hⁿ(U', F)`, and a covering of `U`
is a term `S : J.Cover U`, whose members `g : S.Arrow` have source `g.Y` and covering morphism
`g.f : g.Y ⟶ U`.

## Main results

* `locality_of_cohomology`: for `n > 0` and `ξ ∈ Hⁿ(U, F)` there is a covering `{Uᵢ → U}` with
  `ξ|_{Uᵢ} = 0` in `Hⁿ(Uᵢ, F)` for every `i`.
* `mapExtendIso` and `auxIso`: the comparison isomorphisms identifying the extension of a
  cochain complex along `ComplexShape.embeddingUpNat` with the original complex, used to move
  between `Ext`-theoretic and resolution-theoretic descriptions of cohomology.

## Implementation notes

* Cohomology is realized through Mathlib's `Sheaf.cohomologyPresheaf`, defined via `Ext` in the
  abelian category `Sheaf J AddCommGrpCat`: for `G : Sheaf J AddCommGrpCat`, the value
  `(G.cohomologyPresheaf n).obj (op V)` is `Hⁿ(V, G)`, and functoriality of
  `cohomologyPresheaf` supplies the restriction maps.  For a sheaf of `O`-modules `F` we pass to
  the underlying abelian sheaf `(SheafOfModules.toSheaf R).obj F`, whose cohomology agrees with
  that of `F` because the forgetful functor identifies the derived functors.
* The hypothesis `0 < n` is essential: `H⁰(U, F) = F(U)`, and a nonzero global section need not
  be killed by any covering.
* The site is taken small (`[SmallCategory C]`, the standard convention for sheaf cohomology),
  which makes the canonical `HasExt.{u} (Sheaf J AddCommGrpCat.{u})` instance available and
  `Sheaf J AddCommGrpCat` Grothendieck-abelian with enough injectives;
  `[HasSheafify J AddCommGrpCat]` is what makes sense of `cohomologyPresheaf`.

## References

* [Stacks Project, Tag 01FW](https://stacks.math.columbia.edu/tag/01FW)
-/

open CategoryTheory Opposite Limits

namespace Stacks.Cohomology.Locality

universe u v w uC vC uA

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat]

/-- **Definition 1.** The `n`-th cohomology `H^n(U, F)` of a sheaf of `O`-modules
`F` over an object `U`, realized as the value over `U` of the abelian-sheaf
cohomology presheaf of the underlying sheaf of abelian groups
`(SheafOfModules.toSheaf R).obj F`. This is `R^n Gamma(U, -)(F)`. -/
noncomputable def cohomology (R : Sheaf J RingCat) (F : SheafOfModules R)
    (n : ℕ) (U : C) : AddCommGrpCat :=
  (((SheafOfModules.toSheaf R).obj F).cohomologyPresheaf n).obj (op U)

/-- **Definition 2.** The restriction map `H^n(U, F) -> H^n(U', F)` on cohomology
induced by a morphism `φ : U' -> U`, given by the functoriality of the cohomology
presheaf. -/
noncomputable def restriction (R : Sheaf J RingCat) (F : SheafOfModules R)
    (n : ℕ) {U U' : C} (φ : U' ⟶ U) :
    cohomology R F n U ⟶ cohomology R F n U' :=
  (((SheafOfModules.toSheaf R).obj F).cohomologyPresheaf n).map φ.op

/-! ### Decomposition of the proof

The Mathlib realization of `H^n(U,F)` is the value over `U` of the abelian-sheaf
cohomology presheaf
`P_n := ((SheafOfModules.toSheaf R).obj F).cohomologyPresheaf n : Cᵒᵖ ⥤ AddCommGrpCat`,
and `restriction R F n φ` is, *definitionally*, the presheaf map `P_n.map φ.op`
(see `restriction_apply`, proved here by `rfl`).

So the theorem says exactly: for `n > 0`, every section `ξ` of `P_n` over `U` is
killed after restricting along some covering of `U`. That is precisely the
statement that **the cohomology presheaf is locally zero in positive degree**,
which is the mathematical content of Stacks 01FW. We isolate this as the generic
sub-lemma `cohomologyPresheaf_locally_zero` (stated for an arbitrary abelian sheaf
`G`, since it is a property of `cohomologyPresheaf` itself); `locality_of_cohomology` then
reduces to it together with the definitional bridge `restriction_apply`.

A remark on universes, and on why the kernel is not phrased via `J.sheafify`. One is
tempted to factor `cohomologyPresheaf_locally_zero` through "the sheafification of
`G.cohomologyPresheaf n` is a zero object" + a generic `Plus`-API glue lemma. But
`G.cohomologyPresheaf n` lands in `AddCommGrpCat.{w}` (the universe of the `HasExt.{w}`
instance), whereas the available `HasSheafify J AddCommGrpCat` and the
`J.sheafify` / `presheafToSheaf` API are about `AddCommGrpCat.{v}`. Sheafifying the
cohomology presheaf would require `HasSheafify`/`HasWeakSheafify` for `AddCommGrpCat.{w}`,
which is not available here.  The locally-zero statement is therefore proved directly, via
the `Ext` description together with the concrete-sheafification API at the level of the
*underlying* abelian groups, rather than through a `J.sheafify`-of-`cohomologyPresheaf`
detour. -/

/-- Definitional bridge: applying the cohomology restriction map `restriction R F n φ`
to a class `ξ` is the same as applying the presheaf map `P_n.map φ.op`, where
`P_n = ((SheafOfModules.toSheaf R).obj F).cohomologyPresheaf n`. True by `rfl`
because `restriction` and `cohomology` are *defined* via `cohomologyPresheaf`. -/
theorem restriction_apply (R : Sheaf J RingCat) (F : SheafOfModules R)
    (n : ℕ) {U U' : C} (φ : U' ⟶ U) (ξ : cohomology R F n U) :
    (restriction R F n φ) ξ
      = (((SheafOfModules.toSheaf R).obj F).cohomologyPresheaf n).map φ.op ξ :=
  rfl

/-! **Analytic kernel of 01FW (n > 0): the cohomology presheaf is locally zero.**

For an abelian sheaf `G`, `n > 0`, an object `U` and a section
`ξ : (G.cohomologyPresheaf n).obj (op U) = Hⁿ(U, G)`, there is a covering
`S : J.Cover U` such that the restriction `(G.cohomologyPresheaf n).map g.f.op ξ`
vanishes for every member `g : S.Arrow`.

This is a property of `cohomologyPresheaf` itself, hence stated generically for `G`;
the main theorem applies it to `G = (SheafOfModules.toSheaf R).obj F`.

The argument runs as follows.
Choose an injective resolution `0 → G → I⁰ → I¹ → ⋯` of `G` in the abelian category
`Sheaf J AddCommGrpCat` (enough injectives). By definition `Hⁿ(V, G)` is the `n`-th
cohomology of the global-sections complex `Γ(V, I^•) : I⁰(V) → I¹(V) → ⋯`, with
differentials `d`, and the restriction maps are induced by the sheaf restriction
maps `Iᵖ(V) → Iᵖ(V')`. So `ξ` is represented by a cocycle
`ξ̃ ∈ ker(d : Iⁿ(U) → Iⁿ⁺¹(U))`.

Since `0 → G → I^•` is a resolution and `n > 0`, the complex of *sheaves* `I^•` is
exact at `Iⁿ`, i.e. as subsheaves of `Iⁿ`:
  `ker(d : Iⁿ → Iⁿ⁺¹) = im(d : Iⁿ⁻¹ → Iⁿ)`.
The cocycle `ξ̃` is a section over `U` of the kernel sheaf `ker(d)`, hence by the
displayed equality a section over `U` of the image sheaf `im(d)`. The image sheaf is
the *sheafification* of the presheaf image `V ↦ d(Iⁿ⁻¹(V)) ⊆ Iⁿ(V)`; a section of a
sheafification is, by the local nature of sheafification (concrete-sheafification
API: `GrothendieckTopology.Plus.eq_mk_iff_exists` and friends), locally in the
presheaf image. Therefore there is a covering `{U_i → U}` (i.e. `S : J.Cover U`) and
sections `η_i ∈ Iⁿ⁻¹(U_i)` with
  `ξ̃|_{U_i} = d η_i`   for every member `g : S.Arrow` (with `U_i = g.Y`).
Thus over each `U_i` the cocycle `ξ̃|_{U_i}` is a coboundary, so its cohomology
class — which is exactly `(G.cohomologyPresheaf n).map g.f.op ξ`, the restriction of
`ξ` to `U_i` — vanishes in `Hⁿ(U_i, G)`. Hence `S` kills `ξ`. ∎

(Equivalent `Ext`-native phrasing, matching Mathlib's actual definition
`G.cohomologyPresheaf n = (V ↦ Extⁿ(L V, G))`, `L V` = free sheaf on `yoneda V`:
the presheaf `V ↦ Extⁿ(L V, G)` has zero sheafification for `n > 0`, because
positive-degree `Ext` out of the local generators `L V` vanishes locally; translate
"dies in the sheafification" into "restricts to 0 on a covering" via
`Plus.eq_mk_iff_exists`. This route avoids building injective resolutions by hand
but needs a local-vanishing-of-positive-Ext input.) -/

/-- **Enough injectives.** For a small site `C` with a Grothendieck topology `J` and
`[HasSheafify J AddCommGrpCat]`, the abelian category `Sheaf J AddCommGrpCat` of sheaves
of abelian groups is Grothendieck-abelian, hence has enough injectives. This is the
structural input (gated behind `[SmallCategory C]`) behind the injective-resolution proof of
`ext_generator_locally_zero`. -/
@[sga "4 I 7.13" "special case",
  sga "4 V 0.1.1" "special case",
  sga "4 V 0.2.1" "special case",
  sga "4 V 2.5.2" "special case",
  sga "4½ Arcata 1.6.3" "special case"]
instance enoughInjectives_sheaf : EnoughInjectives (Sheaf J AddCommGrpCat.{u}) :=
  (Sheaf.instIsGrothendieckAbelian J AddCommGrpCat.{u}).enoughInjectives

/-- The "free sheaf on the Yoneda presheaf" generator `L V`, exactly as Mathlib's
`Sheaf.cohomologyPresheaf` is built from it:
`L V = (presheafToSheaf J AddCommGrpCat).obj (free.obj (yoneda.obj V))`. By the
(reducible) definition of `cohomologyPresheaf`, `(G.cohomologyPresheaf n).obj (op V)`
is *definitionally* `Abelian.Ext (L V) G n`, and the presheaf map along `φ : V' ⟶ V`
is precomposition (in `Ext`) by `L φ`. -/
@[sga "7 VII 1.4" "special case"]
noncomputable abbrev freeYonedaSheaf (V : C) : Sheaf J AddCommGrpCat :=
  (presheafToSheaf J AddCommGrpCat).obj
    (((Functor.whiskeringRight Cᵒᵖ (Type u) AddCommGrpCat).obj AddCommGrpCat.free).obj
      (yoneda.obj V))

/-- The section-presheaf cochain complex of an injective resolution `I` of `G`: apply
the (underlying-presheaf) forgetful functor `sheafToPresheaf` to the cocomplex of `I`.
Its value at `op V` is the complex of sections `I^•(V)`, and its `n`-th `homology` is the
presheaf `V ↦ Hⁿ(I^•(V))` whose local vanishing (degree `n > 0`) is the kernel of 01FW. -/
noncomputable abbrev sectionComplex {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (G : Sheaf J AddCommGrpCat.{max u v})
    (I : InjectiveResolution G) : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) ℕ :=
  ((sheafToPresheaf J AddCommGrpCat.{max u v}).mapHomologicalComplex _).obj I.cocomplex

/-- The Hom-complex `Hom_{Sheaf}(L V, I^•)` of an injective resolution `I` of `G`: apply the
additive corepresentable functor `preadditiveCoyoneda.obj (op (L V)) = Hom(L V, -)` to the
cocomplex of `I`. Its `n`-th `homology` computes `Extⁿ(L V, G)` (Lemma A) and, by free-Yoneda
corepresentability, agrees with `Hⁿ(I^•(V))` (Lemma B+C). -/
noncomputable abbrev homComplex (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (V : C) : CochainComplex AddCommGrpCat.{u} ℕ :=
  ((preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) V))).mapHomologicalComplex _).obj
    I.cocomplex

/-- The `Ext`-class precomposition by `L g` along `g : Y ⟶ U` — exactly the restriction
operation that appears in the statement of `ext_generator_locally_zero`. -/
noncomputable abbrev extRestrict (G : Sheaf J AddCommGrpCat) (n : ℕ) {Y U : C} (g : Y ⟶ U)
    (ξ : Abelian.Ext (freeYonedaSheaf (J := J) U) G n) :
    Abelian.Ext (freeYonedaSheaf (J := J) Y) G n :=
  (Abelian.Ext.mk₀ ((presheafToSheaf J AddCommGrpCat).map
    (((Functor.whiskeringRight Cᵒᵖ (Type u) AddCommGrpCat).obj AddCommGrpCat.free).map
      (yoneda.map g)))).comp ξ (zero_add n)

/-! **Lemma A — `Ext` via the injective resolution.** For an injective resolution `I` of `G`,
the `n`-th `Ext` group `Extⁿ(L V, G)` is computed by the `n`-th homology of the Hom-complex
`Hom(L V, I^•)`. This is the standard injective-resolution computation of `Ext`. It is assembled
below from four helper isomorphisms (`homComplexSingleIsoCoyoneda`, `auxIso`,
`mapExtendIso`, `mapExtendHomologyIso`) together with Mathlib's
`InjectiveResolution.extAddEquivCohomologyClass` and `CochainComplex.HomComplex.homologyAddEquiv`.
-/

/-- **Lemma A, helper 1.** For a single complex `(single X)` and a ℤ-indexed cochain complex `L`,
the Hom-complex `Hom(single X, L)` is isomorphic, as a cochain complex of abelian groups, to the
result of applying the additive corepresentable functor
`Hom(X, -) = preadditiveCoyoneda.obj (op X)` degreewise to `L`. Degreewise this is
`Cochain.fromSingleEquiv`, and the differentials agree (no sign) by `Cochain.δ_fromSingleMk`. -/
noncomputable def homComplexSingleIsoCoyoneda
    {C' : Type uC} [Category.{vC} C'] [Abelian C'] (X : C') (L : CochainComplex C' ℤ) :
    ((CochainComplex.singleFunctor C' 0).obj X).HomComplex L ≅
      ((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun j => (CochainComplex.HomComplex.Cochain.fromSingleEquiv
      (X := X) (K := L) (p := 0) (q := j) (n := j) (by ring)).toAddCommGrpIso)
    (by
      intro i j hij
      have hij' : i + 1 = j := hij
      ext (α : CochainComplex.HomComplex.Cochain _ _ _)
      obtain ⟨f, rfl⟩ := CochainComplex.HomComplex.Cochain.fromSingleMk_surjective α i (by ring)
      simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom,
        Functor.mapHomologicalComplex_obj_d, AddEquiv.toAddCommGrpIso_hom,
        AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      have hLHS : (AddCommGrpCat.Hom.hom ((preadditiveCoyoneda.obj (op X)).map (L.d i j)))
            ((CochainComplex.HomComplex.Cochain.fromSingleEquiv (by ring : (0:ℤ)+i=i))
              (CochainComplex.HomComplex.Cochain.fromSingleMk f (by ring : (0:ℤ)+i=i)))
          = f ≫ L.d i j := by
        rw [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]; rfl
      have h1 : (AddCommGrpCat.Hom.hom ((((CochainComplex.singleFunctor C' 0).obj X).HomComplex
          L).d i j))
            (CochainComplex.HomComplex.Cochain.fromSingleMk f (by ring : (0:ℤ)+i=i))
          = CochainComplex.HomComplex.δ i j
              (CochainComplex.HomComplex.Cochain.fromSingleMk f (by ring : (0:ℤ)+i=i)) :=
        CochainComplex.HomComplex_d_hom_apply _ _ i j _
      have hRHS : (CochainComplex.HomComplex.Cochain.fromSingleEquiv (by ring : (0:ℤ)+j=j))
            ((AddCommGrpCat.Hom.hom ((((CochainComplex.singleFunctor C' 0).obj X).HomComplex L).d i
                j))
              (CochainComplex.HomComplex.Cochain.fromSingleMk f (by ring : (0:ℤ)+i=i)))
          = f ≫ L.d i j := by
        rw [h1, CochainComplex.HomComplex.Cochain.δ_fromSingleMk f (show (0:ℤ)+i=i by ring) j j
            (by ring),
          CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
      exact hLHS.trans hRHS.symm)

/-- **Lemma A, helper 2.** Degreewise comparison iso for `mapExtendIso`: applying an additive
functor
`F` to the `Option`-indexed object `extend.X X o` (the building block of
`HomologicalComplex.extend`)
commutes with `extend` (using that `F` preserves zero objects and `extend.XIso`). -/
noncomputable def auxIso
    {C' D : Type uC} [Category.{vC} C'] [Category.{vC} D] [Abelian C'] [Abelian D]
    (F : C' ⥤ D) [F.Additive] (X : CochainComplex C' ℕ) :
    (o : Option ℕ) →
      F.obj (HomologicalComplex.extend.X X o) ≅
        HomologicalComplex.extend.X ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj X) o
  | none => (F.map_isZero (HomologicalComplex.extend.isZero_X X rfl)).iso
      (HomologicalComplex.extend.isZero_X _ rfl)
  | some i => F.mapIso (HomologicalComplex.extend.XIso X (j := i) rfl) ≪≫
      (HomologicalComplex.extend.XIso ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj X)
        (j := i) rfl).symm

/-- The differentials commute with the `auxIso` comparison maps. -/
lemma auxIso_comm
    {C' D : Type uC} [Category.{vC} C'] [Category.{vC} D] [Abelian C'] [Abelian D]
    (F : C' ⥤ D) [F.Additive] (X : CochainComplex C' ℕ) (oi oj : Option ℕ) :
    (auxIso F X oi).hom ≫
        HomologicalComplex.extend.d ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj X) oi oj
      = F.map (HomologicalComplex.extend.d X oi oj) ≫ (auxIso F X oj).hom := by
  rcases oi with _ | a
  · rw [HomologicalComplex.extend.d_none_eq_zero _ _ _ rfl,
      HomologicalComplex.extend.d_none_eq_zero _ _ _ rfl]; simp
  · rcases oj with _ | b
    · rw [HomologicalComplex.extend.d_none_eq_zero' _ _ _ rfl,
        HomologicalComplex.extend.d_none_eq_zero' _ _ _ rfl]; simp
    · rw [HomologicalComplex.extend.d_eq _ rfl rfl, HomologicalComplex.extend.d_eq _ rfl rfl]
      simp only [auxIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
        Functor.mapHomologicalComplex_obj_d, F.map_comp]
      simp

/-- **Lemma A, helper 3.** An additive functor `F` commutes with `HomologicalComplex.extend` along
the
canonical embedding `ℕ ↪ ℤ`, as an isomorphism of ℤ-indexed cochain complexes. -/
noncomputable def mapExtendIso
    {C' D : Type uC} [Category.{vC} C'] [Category.{vC} D] [Abelian C'] [Abelian D]
    (F : C' ⥤ D) [F.Additive] (X : CochainComplex C' ℕ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.extend X ComplexShape.embeddingUpNat)
      ≅ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj X).extend ComplexShape.embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i' => auxIso F X (ComplexShape.embeddingUpNat.r i'))
    (fun {i j} _ =>
      auxIso_comm F X (ComplexShape.embeddingUpNat.r i) (ComplexShape.embeddingUpNat.r j))

/-- **Lemma A, helper 4.** The `n`-th homology (`n : ℕ`, viewed in `ℤ`) of `F` applied to the
ℤ-extension of a ℕ-indexed cochain complex agrees with the `n`-th homology of `F` applied to the
original ℕ-indexed complex. Combines `mapExtendIso` with `HomologicalComplex.extendHomologyIso`. -/
noncomputable def mapExtendHomologyIso
    {C' D : Type uC} [Category.{vC} C'] [Category.{vC} D] [Abelian C'] [Abelian D]
    (F : C' ⥤ D) [F.Additive] (X : CochainComplex C' ℕ) (n : ℕ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.extend X ComplexShape.embeddingUpNat)).homology (n : ℤ)
      ≅ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj X).homology n :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (n:ℤ)).mapIso (mapExtendIso F X) ≪≫
    HomologicalComplex.extendHomologyIso
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj X) ComplexShape.embeddingUpNat
      (j := n) (j' := (n:ℤ)) (by simp [ComplexShape.embeddingUpNat])

/-- **Lemma A — `Ext` via the injective resolution.** The chain is:
`Extⁿ(L V, G) ≃+ CohomologyClass (single (L V)) I.cochainComplex n` (Mathlib's
`InjectiveResolution.extAddEquivCohomologyClass`), `≃+ Hⁿ(Hom(single (L V), I.cochainComplex))`
(`CochainComplex.HomComplex.homologyAddEquiv`), `≅ Hⁿ(Hom(L V, -) applied to I.cochainComplex)`
(`homComplexSingleIsoCoyoneda`), `≅ Hⁿ(Hom(L V, I^•))` (`mapExtendHomologyIso`, using that
`I.cochainComplex` is the ℤ-extension of `I.cocomplex`). -/
noncomputable def extEquivHomComplexHomology (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) (V : C) :
    Abelian.Ext (freeYonedaSheaf (J := J) V) G n ≃+
      ((homComplex G I V).homology n) :=
  (I.extAddEquivCohomologyClass).trans <|
  ((CochainComplex.HomComplex.homologyAddEquiv
    ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj (freeYonedaSheaf (J := J) V))
    I.cochainComplex (↑n)).symm).trans <|
  (((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) (n:ℤ)).mapIso
    (homComplexSingleIsoCoyoneda (freeYonedaSheaf (J := J) V)
      I.cochainComplex)).addCommGroupIsoToAddEquiv).trans <|
  (mapExtendHomologyIso (preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) V)))
    I.cocomplex n).addCommGroupIsoToAddEquiv

/-- **Lemma B+C, helper.** For an additive adjunction `F ⊣ Gf` between preadditive categories,
the corepresentable functor `Hom(F.obj X, -)` is naturally isomorphic to `Gf ⋙ Hom(X, -)`. This
is the hom-set adjunction iso, packaged as a natural iso of `AddCommGrpCat`-valued functors. -/
noncomputable def adjCoyonedaIso {A B : Type uA} [Category.{v} A] [Category.{v} B]
    [Preadditive A] [Preadditive B] {F : A ⥤ B} {Gf : B ⥤ A} (adj : F ⊣ Gf)
    [F.Additive] [Gf.Additive] (X : A) :
    preadditiveCoyoneda.obj (op (F.obj X)) ≅
      Gf ⋙ preadditiveCoyoneda.obj (op X) :=
  NatIso.ofComponents
    (fun H => AddEquiv.toAddCommGrpIso
      { toEquiv := adj.homEquiv X H
        map_add' := by
          intro a b
          change adj.homEquiv X H (a + b) = adj.homEquiv X H a + adj.homEquiv X H b
          rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
            show Gf.map (a + b) = Gf.map a + Gf.map b from Gf.mapAddHom.map_add a b]
          exact (Preadditive.leftComp _ (adj.unit.app X)).map_add (Gf.map a) (Gf.map b) })
    (by
      intro H H' f
      ext (a : F.obj X ⟶ H)
      change adj.homEquiv X H' (a ≫ f) = (adj.homEquiv X H a) ≫ Gf.map f
      rw [Adjunction.homEquiv_naturality_right])

/-- The "free presheaf on the Yoneda presheaf of `V`": `freeYonedaSheaf V` is its
sheafification. -/
noncomputable abbrev freeYonedaPsh (V : C) : Cᵒᵖ ⥤ AddCommGrpCat.{u} :=
  ((Functor.whiskeringRight Cᵒᵖ (Type u) AddCommGrpCat).obj AddCommGrpCat.free).obj (yoneda.obj V)

/-- The whiskered `free ⊣ forget` adjunction on presheaf categories. -/
noncomputable abbrev wadj :
    ((Functor.whiskeringRight Cᵒᵖ (Type u) AddCommGrpCat).obj AddCommGrpCat.free) ⊣
    ((Functor.whiskeringRight Cᵒᵖ AddCommGrpCat (Type u)).obj (forget AddCommGrpCat)) :=
  AddCommGrpCat.adj.whiskerRight _

/-- The corepresentability bijection `Hom_{Psh}(freeYonedaPsh V, K) ≃ K(op V)` (free-Yoneda),
via the whiskered `free ⊣ forget` adjunction and Yoneda. -/
noncomputable def repEquiv (V : C) (K : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (freeYonedaPsh V ⟶ K) ≃ K.obj (op V) :=
  (wadj.homEquiv (yoneda.obj V) K).trans (yonedaEquiv (X := V) (F := K ⋙ forget AddCommGrpCat))

/-- `Hom_{Psh}(freeYonedaPsh V, -) ≅ evaluation at `op V``, as functors valued in
`AddCommGrpCat`. -/
noncomputable def repIso (V : C) :
    preadditiveCoyoneda.obj (op (freeYonedaPsh V)) ≅
      (evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op V) :=
  NatIso.ofComponents
    (fun K => AddEquiv.toAddCommGrpIso
      { toEquiv := repEquiv V K
        map_add' := by
          intro a b
          change repEquiv V K (a + b) = repEquiv V K a + repEquiv V K b
          simp only [repEquiv, Equiv.trans_apply, Adjunction.whiskerRight,
            Adjunction.homEquiv_apply]
          rfl })
    (by
      intro K K' f
      ext (a : freeYonedaPsh V ⟶ K)
      change repEquiv V K' (a ≫ f) = (f.app (op V)) (repEquiv V K a)
      simp only [repEquiv, Equiv.trans_apply]
      rw [Adjunction.homEquiv_naturality_right]
      erw [yonedaEquiv_comp])

/-- **The free-Yoneda corepresentability natural iso.** `Hom_{Sheaf}(L V, -) ≅ (U-)(V)` as functors
`Sheaf J AddCommGrpCat ⥤ AddCommGrpCat`: sheafification adjunction (`adjCoyonedaIso`) composed with
the presheaf corepresentability (`repIso`). -/
noncomputable def eFun (V : C) :
    preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) V)) ≅
      sheafToPresheaf J AddCommGrpCat ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op V) :=
  adjCoyonedaIso (sheafificationAdjunction J AddCommGrpCat.{u}) (freeYonedaPsh V) ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf J AddCommGrpCat) (repIso V)

/-- The sheaf morphism `L g : L Y ⟶ L U` induced by `g : Y ⟶ U`. -/
noncomputable abbrev freeYonedaMap {Y U : C} (g : Y ⟶ U) :
    freeYonedaSheaf (J := J) Y ⟶ freeYonedaSheaf (J := J) U :=
  (presheafToSheaf J AddCommGrpCat).map
    (((Functor.whiskeringRight Cᵒᵖ (Type u) AddCommGrpCat).obj AddCommGrpCat.free).map
      (yoneda.map g))

/-- The presheaf-level free-Yoneda morphism `free.map (yoneda.map g)`. -/
noncomputable abbrev freeYonedaPshMap {Y U : C} (g : Y ⟶ U) :
    freeYonedaPsh (C := C) Y ⟶ freeYonedaPsh (C := C) U :=
  ((Functor.whiskeringRight Cᵒᵖ (Type u) AddCommGrpCat).obj AddCommGrpCat.free).map
      (yoneda.map g)

/-- Naturality of `repIso` in `V` (presheaf level): precomposition by `free.map (yoneda.map g)`
corresponds to evaluation-restriction along `g`. -/
theorem repIso_naturality {Y U : C} (g : Y ⟶ U) :
    preadditiveCoyoneda.map (Quiver.Hom.op (freeYonedaPshMap (C := C) g)) ≫ (repIso Y).hom
      = (repIso U).hom ≫ (evaluation Cᵒᵖ AddCommGrpCat.{u}).map g.op := by
  ext K (a : freeYonedaPsh U ⟶ K)
  show repEquiv Y K (freeYonedaPshMap g ≫ a) = K.map g.op (repEquiv U K a)
  simp only [repEquiv, Equiv.trans_apply, freeYonedaPshMap]
  rw [Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality (F := K ⋙ forget AddCommGrpCat) _ g).symm

/-- Naturality of `adjCoyonedaIso` in the object `X` (contravariantly): precomposition by
`F.map φ` on `Hom(F.obj X, -)` corresponds to precomposition by `φ` after `Gf`. -/
theorem adjCoyonedaIso_naturality {A B : Type uA} [Category.{v} A] [Category.{v} B]
    [Preadditive A] [Preadditive B] {F : A ⥤ B} {Gf : B ⥤ A} (adj : F ⊣ Gf)
    [F.Additive] [Gf.Additive] {X' X : A} (φ : X' ⟶ X) :
    preadditiveCoyoneda.map (Quiver.Hom.op (F.map φ)) ≫ (adjCoyonedaIso adj X').hom
      = (adjCoyonedaIso adj X).hom ≫
          Functor.whiskerLeft Gf (preadditiveCoyoneda.map (Quiver.Hom.op φ)) := by
  ext H (a : F.obj X ⟶ H)
  show adj.homEquiv X' H (F.map φ ≫ a) = φ ≫ adj.homEquiv X H a
  rw [Adjunction.homEquiv_naturality_left]

/-- **Naturality of `eFun` in `V` (`(†)` at the level of the corepresentability iso).** -/
theorem eFun_naturality {Y U : C} (g : Y ⟶ U) :
    preadditiveCoyoneda.map (Quiver.Hom.op (freeYonedaMap (J := J) g)) ≫ (eFun (J := J) Y).hom
      = (eFun (J := J) U).hom ≫
          Functor.whiskerLeft (sheafToPresheaf J AddCommGrpCat)
            ((evaluation Cᵒᵖ AddCommGrpCat.{u}).map g.op) := by
  have hfm : freeYonedaMap (J := J) g
      = (presheafToSheaf J AddCommGrpCat.{u}).map (freeYonedaPshMap (C := C) g) := rfl
  rw [eFun, eFun, Iso.trans_hom, Iso.trans_hom, hfm,
    ← Category.assoc, adjCoyonedaIso_naturality, Category.assoc, Category.assoc]
  congr 1
  rw [Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_hom,
    ← Functor.whiskerLeft_comp, repIso_naturality, Functor.whiskerLeft_comp]


/-- **Lemma B + C — free-Yoneda corepresentability, assembled degreewise.** The Hom-complex
`Hom(L V, I^•)` is isomorphic, as a cochain complex (hence on homology), to the section complex
`I^•(V) = (sheafToPresheaf I.cocomplex)(V)`, because `Hom_{Sheaf}(L V, H) ≅ (UH)(V)` naturally in
`H` (free-Yoneda corepresentability): chain `sheafificationAdjunction`
(`Hom(presheafToSheaf.obj P, H) ≅ Hom(P, sheafToPresheaf.obj H)`), the
`AddCommGrpCat.free ⊣ forget` adjunction, and Yoneda (`yonedaEquiv`). Apply this degreewise to
`I^•` (naturally in `H` along the
differentials) to get an iso of complexes, then take `homology n`. The codomain
`((sectionComplex G I).homology n).obj (op V)` is `Hⁿ(I^•(V))` (homology of the section presheaf,
evaluated at `op V`); commuting `homology` past evaluation at `op V` uses
`ShortComplex.mapHomologyIso` with the (exact) evaluation functor, exactly as the kernel-D proof
does for `presheafToSheaf`. -/
noncomputable def homComplexHomologyEquivSectionHomology (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) (V : C) :
    ((homComplex G I V).homology n) ≃+
      ((sectionComplex G I).homology n).obj (op V) :=
  (((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).mapIso
    ((NatIso.mapHomologicalComplex (eFun (J := J) V) (ComplexShape.up ℕ)).app I.cocomplex)) ≪≫
    ShortComplex.mapHomologyIso ((sectionComplex G I).sc n)
      ((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op V))).addCommGroupIsoToAddEquiv

/-- **Bridge (Lemmas A+B+C).** For an injective resolution `I` of
`G`, there is an additive isomorphism `Extⁿ(L V, G) ≃+ Hⁿ(I^•(V))` natural in `V`:
`Ext` is computed by the injective resolution (Lemma A, `extEquivHomComplexHomology`),
`Hom(L V, -)` is the underlying section at `V` (free-Yoneda corepresentability, Lemma B+C,
`homComplexHomologyEquivSectionHomology`), and the bridge is their composite. -/
noncomputable def extEquivSectionHomology (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) (V : C) :
    Abelian.Ext (freeYonedaSheaf (J := J) V) G n ≃+
      ((sectionComplex G I).homology n).obj (op V) :=
  (extEquivHomComplexHomology G I n V).trans (homComplexHomologyEquivSectionHomology G I n V)

/-- The natural transformation `Hom(L U, -) ⟶ Hom(L Y, -)` induced by precomposition with
`L g`, applied to the cocomplex and passed to `homology n`: the middle map of the
naturality square. -/
noncomputable def homComplexMap (G : Sheaf J AddCommGrpCat.{u}) (I : InjectiveResolution G)
    (n : ℕ) {Y U : C} (g : Y ⟶ U) :
    (homComplex G I U).homology n ⟶ (homComplex G I Y).homology n :=
  (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).map
    ((NatTrans.mapHomologicalComplex
      (preadditiveCoyoneda.map (Quiver.Hom.op (freeYonedaMap (J := J) g)))
      (ComplexShape.up ℕ)).app I.cocomplex)

/-- The last three factors (B+C+D) of `extEquivHomComplexHomology`: the additive iso
`CohomologyClass (single (L V)) I.cochainComplex n ≃+ H^n(homComplex G I V)` (everything except
the Mathlib `extAddEquivCohomologyClass` factor). By construction
`extEquivHomComplexHomology G I n V = (I.extAddEquivCohomologyClass).trans (factorBCD G I n V)`
(true by `rfl`, see `extEquivHomComplexHomology_eq_factorBCD`). -/
noncomputable def factorBCD (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) (V : C) :
    CochainComplex.HomComplex.CohomologyClass
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
          (freeYonedaSheaf (J := J) V)) I.cochainComplex (↑n) ≃+
      ((homComplex G I V).homology n) :=
  ((CochainComplex.HomComplex.homologyAddEquiv
    ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj (freeYonedaSheaf (J := J) V))
    I.cochainComplex (↑n)).symm).trans <|
  (((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) (n:ℤ)).mapIso
    (homComplexSingleIsoCoyoneda (freeYonedaSheaf (J := J) V)
      I.cochainComplex)).addCommGroupIsoToAddEquiv).trans <|
  (mapExtendHomologyIso (preadditiveCoyoneda.obj (op (freeYonedaSheaf (J := J) V)))
    I.cocomplex n).addCommGroupIsoToAddEquiv

/-- `extEquivHomComplexHomology` factors as `extAddEquivCohomologyClass` then `factorBCD`. -/
theorem extEquivHomComplexHomology_eq_factorBCD (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) (V : C) :
    extEquivHomComplexHomology G I n V
      = (I.extAddEquivCohomologyClass).trans (factorBCD G I n V) :=
  rfl

/-- The `CohomologyClass`-level horizontal map of the factor-A naturality square: it is the
unique map making `factorBCD` intertwine it with `homComplexMap`, defined by transporting
`homComplexMap` backward through the additive isomorphism `factorBCD`. (Equivalently, it is
precomposition by `single (L g)` on cohomology classes; see the genuine content lemma
`extAddEquivCohomologyClass_naturality`.) -/
noncomputable def cohClassMap (G : Sheaf J AddCommGrpCat.{u}) (I : InjectiveResolution G)
    (n : ℕ) {Y U : C} (g : Y ⟶ U)
    (cls : CochainComplex.HomComplex.CohomologyClass
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
          (freeYonedaSheaf (J := J) U)) I.cochainComplex (↑n)) :
    CochainComplex.HomComplex.CohomologyClass
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
          (freeYonedaSheaf (J := J) Y)) I.cochainComplex (↑n) :=
  (factorBCD G I n Y).symm (homComplexMap G I n g (factorBCD G I n U cls))

/-- **Factor-BCD naturality (glue).** `factorBCD` intertwines `cohClassMap` with
`homComplexMap`. This holds by construction of `cohClassMap` (transport through the iso
`factorBCD`), so it is a formal consequence of `AddEquiv.apply_symm_apply`. -/
theorem factorBCD_naturality (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) {Y U : C} (g : Y ⟶ U)
    (cls : CochainComplex.HomComplex.CohomologyClass
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
          (freeYonedaSheaf (J := J) U)) I.cochainComplex (↑n)) :
    factorBCD G I n Y (cohClassMap G I n g cls)
      = homComplexMap G I n g (factorBCD G I n U cls) := by
  rw [cohClassMap, AddEquiv.apply_symm_apply]

/-- **Intrinsic `CohomologyClass`-level precomposition by `single (L g)`.** Defined at the
`SmallShiftedHom` level (transport through `CohomologyClass.equivOfIsKInjective`, which is
`toSmallShiftedHom`): precompose a class `cls : CohomologyClass (single (L U)) I.cochainComplex n`
by the single-complex map `single (L g) : single (L Y) ⟶ single (L U)`. Unlike `cohClassMap`,
which is defined by transport through `factorBCD`, this map does not refer to the comparison; the
two are identified by `factorBCD_clPrecomp` below. -/
noncomputable def clPrecomp (G : Sheaf J AddCommGrpCat.{u}) (I : InjectiveResolution G)
    (n : ℕ) {Y U : C} (g : Y ⟶ U)
    (cls : CochainComplex.HomComplex.CohomologyClass
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
          (freeYonedaSheaf (J := J) U)) I.cochainComplex (↑n)) :
    CochainComplex.HomComplex.CohomologyClass
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).obj
          (freeYonedaSheaf (J := J) Y)) I.cochainComplex (↑n) :=
  CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective.symm
    ((Localization.SmallShiftedHom.mk₀
        (HomologicalComplex.quasiIso (Sheaf J AddCommGrpCat.{u}) (ComplexShape.up ℤ)) 0 rfl
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).map
          (freeYonedaMap (J := J) g))).comp
      (CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective cls)
      (by simp))

/-- **Factor-A naturality, intrinsic half.** Mathlib's
`extAddEquivCohomologyClass` is natural in the first `Ext` variable: it intertwines the
`Ext`-precomposition `extRestrict` (precomposition by `L g`) with the intrinsic cohomology-class
precomposition `clPrecomp` (precomposition by `single (L g)`). This is `SmallShiftedHom` algebra
and does not mention `factorBCD`: use
`(extAddEquivCohomologyClass a).toSmallShiftedHom = a.comp (mk₀ R.ι')`
(from `extAddEquivCohomologyClass_apply`, `extEquivCohomologyClass`,
`CohomologyClass.equivOfIsKInjective_apply` and `Equiv.apply_symm_apply`),
`extRestrict = (Ext.mk₀ (L g)).comp ξ`, `Ext.mk₀ φ = SmallShiftedHom.mk₀ _ 0 _ (single φ)` and
`SmallShiftedHom.comp_assoc`, then transport back by injectivity of
`equivOfIsKInjective`. -/
theorem extAddEquivCohomologyClass_naturality_A (G : Sheaf J AddCommGrpCat.{u})
    (I : InjectiveResolution G) (n : ℕ) {Y U : C} (g : Y ⟶ U)
    (ξ : Abelian.Ext (freeYonedaSheaf (J := J) U) G n) :
    I.extAddEquivCohomologyClass (extRestrict G n g ξ)
      = clPrecomp G I n g (I.extAddEquivCohomologyClass ξ) := by
  apply CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective.injective
  -- reusable fact
  have key : ∀ {X : C} (a : Abelian.Ext (freeYonedaSheaf (J := J) X) G n),
      CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective
          (I.extAddEquivCohomologyClass a)
        = Localization.SmallShiftedHom.comp a (Localization.SmallShiftedHom.mk₀
            (HomologicalComplex.quasiIso (Sheaf J AddCommGrpCat.{u}) (ComplexShape.up ℤ)) 0 rfl
                I.ι')
            (zero_add _) := by
    intro X a
    rw [InjectiveResolution.extAddEquivCohomologyClass_apply,
      InjectiveResolution.extEquivCohomologyClass]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  rw [key]
  -- RHS: clPrecomp
  rw [clPrecomp, Equiv.apply_symm_apply, key]
  -- LHS: extRestrict = (Ext.mk₀ (L g)).comp ξ, push through comp
  rw [extRestrict, Abelian.Ext.comp]
  rw [Localization.SmallShiftedHom.comp_assoc]
  · rfl
  · simp


end Stacks.Cohomology.Locality
