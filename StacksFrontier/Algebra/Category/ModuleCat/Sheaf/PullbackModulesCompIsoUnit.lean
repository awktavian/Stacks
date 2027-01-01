module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorMate
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorStep1CompositionLaw

/-!
# The compositor of Stacks 03D8 against the units of extension of scalars

The comparison `(ψ ∘ φ)^* ≅ ψ^* ⋙ φ^*` of pullbacks of sheaves of modules —
`Stacks.SheafOfModules.pullbackModulesCompAdjIso`, the compositor of **Stacks 03D8** — is defined as
`CategoryTheory.Adjunction.leftAdjointUniq` of the two adjunctions of Stacks 03D7 it compares, so
the only thing it carries is its compatibility with their *units*. This file converts that into the
compatibility with the units of extension of scalars of **Stacks 03CZ**, on underlying sheaves of
sets:

`η^{ψ∘φ}_A ≫ c_A = φ⁻¹(η^ψ_A) ≫ η^φ_{ψ^*A}`,

where `η^h : h⁻¹M ⟶ h^*M` is `Stacks.Sheaves.RingedToposModules.extendScalarsUnitSheafHom`.

That is the compositor analogue of
`Stacks.Sheaves.RingedToposModules.extendScalarsUnitSheafHom_comp_mate`, and it is the identity the
monoidality of the compositor reduces to: the comparison of Stacks 03EL is the preimage of the
identity under the chain of bijections of that tag, and the bottom of the chain pairs two local
sections of the inverse images by the pure tensor of their images under `η`
(`Stacks.SheafOfModules.pairingApp_pullbackTensorBottom`).

## Main results

* `Stacks.SheafOfModules.unit_comp_pushforwardModules_map_pullbackModulesCompAdjIso`: the
  compatibility of the compositor with the unit of Stacks 03D7 for the composite, with the
  comparison of direct images moved to the far side.
* `Stacks.SheafOfModules.extendScalarsUnitSheafHom_comp_pullbackModulesCompAdjIso`: **the
  compositor of Stacks 03D8 against the units of extension of scalars of Stacks 03CZ.**

## Implementation notes

*Why the unit of the topos adjunction can be cancelled.* The identity proved here is an equation
between two morphisms of sheaves of sets out of `(ψ ∘ φ)⁻¹A`, whereas what the compositor carries is
an equation with the unit of `(ψ ∘ φ)⁻¹ ⊣ (ψ ∘ φ)_*` in front of both sides. Those two are
*equivalent*, not merely related, because `CategoryTheory.Adjunction.homEquiv` is a bijection and
`CategoryTheory.Adjunction.homEquiv_unit` says it is precomposition with the unit: so transposing
along the adjunction of Stacks 03D3 for the composite turns the identity below into the identity the
compositor carries. This is exactly how
`Stacks.Sheaves.RingedToposModules.extendScalarsUnitSheafHom_comp_mate` is proved for a mate.

*The step that is abstract.* Moving the comparison of direct images from the adjunction
`CategoryTheory.Adjunction.ofNatIsoRight` that the compositor is defined through to the far side of
the equation is a fact about adjunctions and a natural transformation of left adjoints, with no
sheaf of modules in it; it is `unit_comp_map_of_unit_ofNatIsoRight` below, stated over abstract
categories and applied by `exact`.

*Why the left adjoints are left arbitrary.* The two intermediate identities,
`moduleSheafFunctor_map_comp_unit_app` and
`homEquiv_extendScalarsUnitSheafHom_comp_pullbackModulesCompAdjIso`, are stated for arbitrary left
adjoints of the direct images of sheaves of modules, the factorisations of their units through the
topos units taken as hypotheses, and the pullbacks of Stacks 03D6 are put in only in the last step.
Their proofs keep comparing the underlying sheaf of sets of a direct image of a sheaf of modules
with the direct image of its underlying sheaf of sets, which agree by definition. At a sheaf of
modules made by a pullback, whose sections are those of the sealed sheafification
`Stacks.SheafOfModules.Tensor.sheafification`, the unifier unfolds the pullback down to the seal
again at each of these comparisons; at a value of an arbitrary functor it has nothing to unfold.

*The comparison of direct images.* On underlying sheaves of sets the comparison
`ψ_*(φ_*M) ≅ (ψ ∘ φ)_*M` is the identity, but the two sheaves of modules it compares are not equal
by definition. `comp_moduleSheafFunctor_map_pushforwardModulesCompIso_hom_app` removes it with the
morphism in front typed at the direct image of the underlying sheaf of sets, so that the unifier
never compares the two sheaves of modules themselves.

## References

* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 03D3](https://stacks.math.columbia.edu/tag/03D3)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry CategoryTheory.Sheaf
open AlgebraicGeometry.SheafOfModules Stacks.Sheaves.RingedToposModules

namespace Stacks.SheafOfModules

universe w w' w'' v u v' u' v'' u''

/-- **The unit identity of a natural transformation of left adjoints, with the comparison of the
right adjoints moved to the far side.** Let `adj : L ⊣ R` and let `adjc : L₁ ⋙ L₂ ⊣ R₂ ⋙ R₁` be a
second adjunction, let `e : R₂ ⋙ R₁ ≅ R` compare the two right adjoints and let `c : L ⟶ L₁ ⋙ L₂`.
If `c` satisfies the unit identity for `adj` transported along `e` — which is what
`CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app` supplies — then it satisfies the same
identity for `adj` itself, at the price of the comparison `e` after the unit of `adjc`.

Stated over abstract categories and applied by `exact`: the content is the naturality of `e.inv`
at `c`, and at the concrete adjunctions of Stacks 03D7 a rewrite of it is expensive. -/
private lemma unit_comp_map_of_unit_ofNatIsoRight
    {𝒜 : Type*} [Category 𝒜] {ℬ : Type*} [Category ℬ] {ℰ : Type*} [Category ℰ]
    {L₁ : 𝒜 ⥤ ℬ} {R₁ : ℬ ⥤ 𝒜} {L₂ : ℬ ⥤ ℰ} {R₂ : ℰ ⥤ ℬ} {L : 𝒜 ⥤ ℰ} {R : ℰ ⥤ 𝒜}
    (adj : L ⊣ R) (adjc : L₁ ⋙ L₂ ⊣ R₂ ⋙ R₁) (e : R₂ ⋙ R₁ ≅ R) (c : L ⟶ L₁ ⋙ L₂) (X : 𝒜)
    (h : (adj.ofNatIsoRight e.symm).unit.app X ≫ (R₂ ⋙ R₁).map (c.app X) =
      adjc.unit.app X) :
    adj.unit.app X ≫ R.map (c.app X) =
      adjc.unit.app X ≫ e.hom.app ((L₁ ⋙ L₂).obj X) := by
  have hu : (adj.ofNatIsoRight e.symm).unit.app X =
      adj.unit.app X ≫ e.inv.app (L.obj X) := by simp
  have key : adj.unit.app X ≫ R.map (c.app X) ≫ e.inv.app ((L₁ ⋙ L₂).obj X) =
      adjc.unit.app X := by
    rw [← h, hu, Category.assoc, ← e.inv.naturality (c.app X)]
  rw [← key, Category.assoc, Category.assoc, e.inv_hom_id_app, Category.comp_id]

/-- **The unit of a composite adjunction against two factorisations through units.** Let
`adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂`, and let `η₁ : L₁X ⟶ Y` and `η₂ : L₂Y ⟶ W`. The unit of
`adj₁` followed by `R₁η₁`, followed by `R₁` of the unit of `adj₂` followed by `R₂η₂`, is the unit
of the composite adjunction followed by `R₁R₂(L₂η₁ ≫ η₂)`: the unit of `adj₂` is moved across
`η₁` by its naturality. In terms of transposes this is
`CategoryTheory.Adjunction.comp_homEquiv` with the naturality of the two bijections. -/
private lemma unit_comp_map_comp_map_eq_comp_unit_app_comp_map
    {𝒜 : Type*} [Category 𝒜] {ℬ : Type*} [Category ℬ] {ℰ : Type*} [Category ℰ]
    {L₁ : 𝒜 ⥤ ℬ} {R₁ : ℬ ⥤ 𝒜} {L₂ : ℬ ⥤ ℰ} {R₂ : ℰ ⥤ ℬ} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    {X : 𝒜} {Y : ℬ} {W : ℰ} (η₁ : L₁.obj X ⟶ Y) (η₂ : L₂.obj Y ⟶ W) :
    (adj₁.unit.app X ≫ R₁.map η₁) ≫ R₁.map (adj₂.unit.app Y ≫ R₂.map η₂) =
      (adj₁.comp adj₂).unit.app X ≫ (R₂ ⋙ R₁).map (L₂.map η₁ ≫ η₂) := by
  rw [Adjunction.comp_unit_app, Functor.comp_map, Category.assoc, ← R₁.map_comp,
    ← adj₂.unit_naturality_assoc, R₂.map_comp, R₁.map_comp, Category.assoc]

section Unit

variable {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w'}}
  {Z : RingedSite.{u'', v'', w''}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (φ : AlgebraicGeometry.RingedToposHom X Y) (ψ : AlgebraicGeometry.RingedToposHom Y Z)
  (A : SheafOfModules.{w''} (Stacks.SheafOfModules.Tensor.ringSheaf Z.O))

/-- **The compositor of Stacks 03D8 against the unit of Stacks 03D7 for the composite.** The unit
for `ψ ∘ φ` followed by the direct image along `ψ ∘ φ` of the compositor is the unit of the
composite of the two adjunctions, followed by the comparison `ψ_*(φ_*M) ≅ (ψ ∘ φ)_*M` of direct
images.

This is `Stacks.Sheaves.RingedToposModules.unit_pullbackModulesCompIso_hom_app` — the identity the
compositor is defined by — with the comparison of direct images moved out of the adjunction it is
stated through. -/
theorem unit_comp_pushforwardModules_map_pullbackModulesCompAdjIso :
    (pullbackAdjPushforwardModules (ψ.comp φ).toModulesHom).unit.app A ≫
        (pushforwardModules (ψ.comp φ).toModulesHom).map
          ((pullbackModulesCompAdjIso φ ψ).hom.app A) =
      ((pullbackAdjPushforwardModules ψ.toModulesHom).comp
            (pullbackAdjPushforwardModules φ.toModulesHom)).unit.app A ≫
        (pushforwardModulesCompIso φ.toModulesHom ψ.toModulesHom (ψ.comp φ).toModulesHom
          (compPushforwardToposIso φ ψ) (compPushforwardToposIso_fSharpSet φ ψ)).hom.app
          ((φ.toModulesHom.pullbackModules).obj
            ((ψ.toModulesHom.pullbackModules).obj A)) :=
  unit_comp_map_of_unit_ofNatIsoRight
    (pullbackAdjPushforwardModules (ψ.comp φ).toModulesHom)
    ((pullbackAdjPushforwardModules ψ.toModulesHom).comp
      (pullbackAdjPushforwardModules φ.toModulesHom))
    (pushforwardModulesCompIso φ.toModulesHom ψ.toModulesHom (ψ.comp φ).toModulesHom
      (compPushforwardToposIso φ ψ) (compPushforwardToposIso_fSharpSet φ ψ))
    (pullbackModulesCompAdjIso φ ψ).hom A
    (unit_pullbackModulesCompIso_hom_app φ.toModulesHom ψ.toModulesHom
      (ψ.comp φ).toModulesHom (compPushforwardToposIso φ ψ)
      (compPushforwardToposIso_fSharpSet φ ψ) A)

omit [X.J.HasSheafCompose (forget AddCommGrpCat)] [Y.J.HasSheafCompose (forget AddCommGrpCat)]
  [Z.J.HasSheafCompose (forget AddCommGrpCat)] [HasWeakSheafify X.J AddCommGrpCat]
  [X.J.WEqualsLocallyBijective AddCommGrpCat] [HasWeakSheafify Y.J AddCommGrpCat]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat] in
/-- **The comparison of the geometric direct images for the composite is the identity.**
`Stacks.SheafOfModules.compPushforwardToposIso` is `CategoryTheory.Iso.refl`, so each of its
components is an identity; the object it is the identity of is written out, which is what lets it
be cancelled against a morphism whose target is spelled that way. -/
lemma compPushforwardToposIso_hom_app (S : Sheaf X.J (Type w)) :
    (compPushforwardToposIso φ ψ).hom.app S =
      𝟙 ((φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward).obj S) := rfl

omit [HasWeakSheafify X.J AddCommGrpCat] [X.J.WEqualsLocallyBijective AddCommGrpCat]
  [HasWeakSheafify Y.J AddCommGrpCat] [Y.J.WEqualsLocallyBijective AddCommGrpCat] in
/-- **The unit of a composite of two adjunctions with direct images of sheaves of modules, on
underlying sheaves of sets.** Let `aψ : Lψ ⊣ ψ_*` and `aφ : Lφ ⊣ φ_*` be adjunctions with the
direct images of sheaves of modules of Stacks 03D6, whose units, on underlying sheaves of sets,
are the units of `ψ⁻¹ ⊣ ψ_*` and of `φ⁻¹ ⊣ φ_*` followed by the direct images of `ηψ` and `ηφ`.
Then the unit of the composite adjunction, on underlying sheaves of sets, is the unit of
`(ψ ∘ φ)⁻¹ ⊣ (ψ ∘ φ)_*` followed by the direct image along the composite of `φ⁻¹(ηψ) ≫ ηφ`.

For the adjunctions of Stacks 03D7, `η` is the unit of extension of scalars of Stacks 03CZ and
the two factorisations are
`Stacks.Sheaves.RingedToposModules.moduleSheafFunctor_map_pullbackAdjPushforwardModules_unit_app`.
The identity is `CategoryTheory.Adjunction.comp_unit_app` twice — once for the two adjunctions
with direct images of sheaves of modules, once for the two of Stacks 03D3 — with the unit of
`φ⁻¹ ⊣ φ_*` moved across `ηψ` by its own naturality
(`unit_comp_map_comp_map_eq_comp_unit_app_comp_map`). The left adjoints are arbitrary for the
reason given in the implementation notes of this file. -/
private lemma moduleSheafFunctor_map_comp_unit_app
    {Lψ : SheafOfModules.{w''} (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) ⥤
      SheafOfModules.{w'} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)}
    {Lφ : SheafOfModules.{w'} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) ⥤
      SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)}
    (aψ : Lψ ⊣ pushforwardModules ψ.toModulesHom) (aφ : Lφ ⊣ pushforwardModules φ.toModulesHom)
    (ηψ : ψ.toModulesHom.toToposHom.inverseImage.obj
        (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) A) ⟶
      Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) (Lψ.obj A))
    (ηφ : φ.toModulesHom.toToposHom.inverseImage.obj
        (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) (Lψ.obj A)) ⟶
      Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O) (Lφ.obj (Lψ.obj A)))
    (hψ : (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Z.O)).map
        (aψ.unit.app A) =
      ψ.toModulesHom.toToposHom.adj.unit.app
          (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) A) ≫
        ψ.toModulesHom.toToposHom.pushforward.map ηψ)
    (hφ : (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)).map
        (aφ.unit.app (Lψ.obj A)) =
      φ.toModulesHom.toToposHom.adj.unit.app
          (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) (Lψ.obj A)) ≫
        φ.toModulesHom.toToposHom.pushforward.map ηφ) :
    (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Z.O)).map
        ((aψ.comp aφ).unit.app A) =
      (ψ.toToposHom.comp φ.toToposHom).adj.unit.app
          (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) A) ≫
        (ψ.toToposHom.comp φ.toToposHom).pushforward.map
          (φ.toToposHom.inverseImage.map ηψ ≫ ηφ) := by
  rw [Adjunction.comp_unit_app,
    (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Z.O)).map_comp, hψ,
    moduleSheafFunctor_map_pushforwardModules_map ψ.toModulesHom (aφ.unit.app (Lψ.obj A)), hφ]
  exact unit_comp_map_comp_map_eq_comp_unit_app_comp_map ψ.toToposHom.adj
    φ.toToposHom.adj ηψ ηφ

omit [HasWeakSheafify X.J AddCommGrpCat] [X.J.WEqualsLocallyBijective AddCommGrpCat]
  [HasWeakSheafify Y.J AddCommGrpCat] [Y.J.WEqualsLocallyBijective AddCommGrpCat] in
/-- **The comparison of the direct images of a sheaf of modules is the identity on underlying
sheaves of sets.** On underlying sheaves of sets the comparison `ψ_*(φ_*M) ≅ (ψ ∘ φ)_*M` is
`Stacks.SheafOfModules.compPushforwardToposIso`
(`Stacks.Sheaves.RingedToposModules.moduleSheafFunctor_map_pushforwardModulesCompIso_hom_app`),
which is the identity (`compPushforwardToposIso_hom_app`), so it changes no morphism `f` in front
of it. The target of `f` is written as the direct image of the underlying sheaf of sets of `M`:
the underlying sheaves of sets of `ψ_*(φ_*M)` and of `(ψ ∘ φ)_*M` are that sheaf by definition,
while the two sheaves of modules are not equal by definition, and the unifier would compare them
first if `f` were typed at either of them. -/
private lemma comp_moduleSheafFunctor_map_pushforwardModulesCompIso_hom_app
    {T : Sheaf Z.J (Type w'')} (M : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))
    (f : T ⟶ (ψ.toToposHom.comp φ.toToposHom).pushforward.obj
      (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O) M)) :
    f ≫ (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Z.O)).map
        ((pushforwardModulesCompIso φ.toModulesHom ψ.toModulesHom (ψ.comp φ).toModulesHom
          (compPushforwardToposIso φ ψ) (compPushforwardToposIso_fSharpSet φ ψ)).hom.app M) =
      f :=
  (whisker_eq f (moduleSheafFunctor_map_pushforwardModulesCompIso_hom_app φ.toModulesHom
    ψ.toModulesHom (ψ.comp φ).toModulesHom (compPushforwardToposIso φ ψ)
    (compPushforwardToposIso_fSharpSet φ ψ) M)).trans
  ((whisker_eq f (compPushforwardToposIso_hom_app φ ψ
    (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O) M))).trans
    (Category.comp_id f))

omit [HasWeakSheafify X.J AddCommGrpCat] [X.J.WEqualsLocallyBijective AddCommGrpCat]
  [HasWeakSheafify Y.J AddCommGrpCat] [Y.J.WEqualsLocallyBijective AddCommGrpCat] in
/-- **The transpose of a unit factorisation for the composite followed by a compositor.** Let
`aψ : Lψ ⊣ ψ_*`, `aφ : Lφ ⊣ φ_*` and `aχ : Lχ ⊣ (ψ ∘ φ)_*` be adjunctions with the direct images
of sheaves of modules whose units factor on underlying sheaves of sets through `ηψ`, `ηφ` and
`ηχ` as in `moduleSheafFunctor_map_comp_unit_app`, and let `c : Lχ ⟶ Lψ ⋙ Lφ` satisfy the unit
identity `Stacks.SheafOfModules.unit_comp_pushforwardModules_map_pullbackModulesCompAdjIso` that
the compositor of Stacks 03D8 satisfies. Transposed along the adjunction of Stacks 03D3 for the
composite, `ηχ` followed by `c` is the topos unit followed by the direct image along the composite
of `φ⁻¹(ηψ) ≫ ηφ` — which is the transpose of the right-hand side of the identity this file
proves.

On underlying sheaves of sets the transpose of `ηχ ≫ c` is the unit of `aχ` followed by the
direct image of `c`; by the unit identity that is the unit of the composite adjunction followed by
the comparison of direct images, and `moduleSheafFunctor_map_comp_unit_app` and
`comp_moduleSheafFunctor_map_pushforwardModulesCompIso_hom_app` compute the two. The left adjoints
are arbitrary for the reason given in the implementation notes of this file. -/
private lemma homEquiv_extendScalarsUnitSheafHom_comp_pullbackModulesCompAdjIso
    {Lψ : SheafOfModules.{w''} (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) ⥤
      SheafOfModules.{w'} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)}
    {Lφ : SheafOfModules.{w'} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) ⥤
      SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)}
    {Lχ : SheafOfModules.{w''} (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) ⥤
      SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)}
    (aψ : Lψ ⊣ pushforwardModules ψ.toModulesHom) (aφ : Lφ ⊣ pushforwardModules φ.toModulesHom)
    (aχ : Lχ ⊣ pushforwardModules (ψ.comp φ).toModulesHom) (c : Lχ ⟶ Lψ ⋙ Lφ)
    (hc : aχ.unit.app A ≫ (pushforwardModules (ψ.comp φ).toModulesHom).map (c.app A) =
      (aψ.comp aφ).unit.app A ≫
        (pushforwardModulesCompIso φ.toModulesHom ψ.toModulesHom (ψ.comp φ).toModulesHom
          (compPushforwardToposIso φ ψ) (compPushforwardToposIso_fSharpSet φ ψ)).hom.app
          (Lφ.obj (Lψ.obj A)))
    (ηψ : ψ.toModulesHom.toToposHom.inverseImage.obj
        (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) A) ⟶
      Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) (Lψ.obj A))
    (ηφ : φ.toModulesHom.toToposHom.inverseImage.obj
        (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) (Lψ.obj A)) ⟶
      Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O) (Lφ.obj (Lψ.obj A)))
    (ηχ : (ψ.comp φ).toModulesHom.toToposHom.inverseImage.obj
        (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) A) ⟶
      Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O) (Lχ.obj A))
    (hψ : (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Z.O)).map
        (aψ.unit.app A) =
      ψ.toModulesHom.toToposHom.adj.unit.app
          (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) A) ≫
        ψ.toModulesHom.toToposHom.pushforward.map ηψ)
    (hφ : (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)).map
        (aφ.unit.app (Lψ.obj A)) =
      φ.toModulesHom.toToposHom.adj.unit.app
          (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) (Lψ.obj A)) ≫
        φ.toModulesHom.toToposHom.pushforward.map ηφ)
    (hχ : (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Z.O)).map
        (aχ.unit.app A) =
      (ψ.comp φ).toModulesHom.toToposHom.adj.unit.app
          (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) A) ≫
        (ψ.comp φ).toModulesHom.toToposHom.pushforward.map ηχ) :
    (ψ.toToposHom.comp φ.toToposHom).adj.homEquiv
        (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) A)
        (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O) (Lφ.obj (Lψ.obj A)))
        (ηχ ≫ (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf X.O)).map
          (c.app A)) =
      (ψ.toToposHom.comp φ.toToposHom).adj.unit.app
          (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) A) ≫
        (ψ.toToposHom.comp φ.toToposHom).pushforward.map
          (φ.toToposHom.inverseImage.map ηψ ≫ ηφ) := by
  refine Eq.trans (Adjunction.homEquiv_unit _ _ _ _) ?_
  refine Eq.trans (whisker_eq _
    ((ψ.toToposHom.comp φ.toToposHom).pushforward.map_comp _ _)) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (eq_whisker hχ.symm _) ?_
  refine Eq.trans (whisker_eq _
    (moduleSheafFunctor_map_pushforwardModules_map (ψ.comp φ).toModulesHom (c.app A)).symm) ?_
  refine Eq.trans
    ((Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Z.O)).map_comp _ _).symm ?_
  refine Eq.trans (congrArg
    (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Z.O)).map hc) ?_
  refine Eq.trans
    ((Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Z.O)).map_comp _ _) ?_
  refine Eq.trans (eq_whisker
    (moduleSheafFunctor_map_comp_unit_app φ ψ A aψ aφ ηψ ηφ hψ hφ) _) ?_
  exact comp_moduleSheafFunctor_map_pushforwardModulesCompIso_hom_app φ ψ (Lφ.obj (Lψ.obj A))
    ((ψ.toToposHom.comp φ.toToposHom).adj.unit.app
        (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) A) ≫
      (ψ.toToposHom.comp φ.toToposHom).pushforward.map
        (φ.toToposHom.inverseImage.map ηψ ≫ ηφ))

/-- **The compositor of Stacks 03D8 against the units of extension of scalars of Stacks 03CZ.**

On underlying sheaves of sets, the unit of extension of scalars for the composite followed by the
compositor is the inverse image along `φ` of the unit for `ψ`, followed by the unit for `φ` at
`ψ^*A`:

`η^{ψ∘φ}_A ≫ c_A = φ⁻¹(η^ψ_A) ≫ η^φ_{ψ^*A}`.

This is the compositor analogue of
`Stacks.Sheaves.RingedToposModules.extendScalarsUnitSheafHom_comp_mate`, and it is proved the same
way: both sides are morphisms out of `(ψ ∘ φ)⁻¹A`, so the identity is equivalent — by the bijection
`CategoryTheory.Adjunction.homEquiv` of the adjunction of Stacks 03D3 for the composite, which by
`CategoryTheory.Adjunction.homEquiv_unit` is precomposition with the topos unit — to the identity
with that unit in front, and that one is the unit identity the compositor is defined by, read on
underlying sheaves of sets. -/
theorem extendScalarsUnitSheafHom_comp_pullbackModulesCompAdjIso :
    extendScalarsUnitSheafHom (ψ.comp φ).toModulesHom A ≫
        (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf X.O)).map
          ((pullbackModulesCompAdjIso φ ψ).hom.app A) =
      φ.toToposHom.inverseImage.map (extendScalarsUnitSheafHom ψ.toModulesHom A) ≫
        extendScalarsUnitSheafHom φ.toModulesHom
          ((ψ.toModulesHom.pullbackModules).obj A) := by
  refine ((ψ.toToposHom.comp φ.toToposHom).adj.homEquiv
    (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Z.O) A)
    (Sheaf.moduleSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O)
      ((φ.toModulesHom.pullbackModules).obj
        ((ψ.toModulesHom.pullbackModules).obj A)))).injective ?_
  exact (homEquiv_extendScalarsUnitSheafHom_comp_pullbackModulesCompAdjIso φ ψ A
    (pullbackAdjPushforwardModules ψ.toModulesHom) (pullbackAdjPushforwardModules φ.toModulesHom)
    (pullbackAdjPushforwardModules (ψ.comp φ).toModulesHom) (pullbackModulesCompAdjIso φ ψ).hom
    (unit_comp_pushforwardModules_map_pullbackModulesCompAdjIso φ ψ A)
    (extendScalarsUnitSheafHom ψ.toModulesHom A)
    (extendScalarsUnitSheafHom φ.toModulesHom ((ψ.toModulesHom.pullbackModules).obj A))
    (extendScalarsUnitSheafHom (ψ.comp φ).toModulesHom A)
    (moduleSheafFunctor_map_pullbackAdjPushforwardModules_unit_app ψ.toModulesHom A)
    (moduleSheafFunctor_map_pullbackAdjPushforwardModules_unit_app φ.toModulesHom
      ((ψ.toModulesHom.pullbackModules).obj A))
    (moduleSheafFunctor_map_pullbackAdjPushforwardModules_unit_app (ψ.comp φ).toModulesHom
      A)).trans (Adjunction.homEquiv_unit _ _ _ _).symm

end Unit

end Stacks.SheafOfModules

end
