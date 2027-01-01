module

public import StacksFrontier.Deformation.InfinitesimalAutomorphism.Basic.Independence

/-!
# Infinitesimal automorphisms of a localization

For a category cofibred in groupoids over `𝒞_Λ` and an object `x₀` over `k`, the identification
of the infinitesimal automorphism group of the localization `F_{x₀}` with the infinitesimal
automorphisms of `F` at `x₀`: `Inf(F_{x₀}) = Inf_{x₀}(F)` (Tag 06JS).
-/

@[expose] public section

namespace Deformation

/-! ### Infinitesimal automorphisms of a localization -/

section
open CategoryTheory
universe u v w u₁ v₁

/-- The functor from the fibre of `objectsOverFunctor p x` over `A` to the fibre of `p` over
`A` forgetting the arrow to `x`. -/
private abbrev objectsOverFiberForget {F C : Type*} [Category* F] [Category* C]
    (p : F ⥤ C) (x : F) (A : C) :
    (objectsOverFunctor p x).Fiber A ⥤ p.Fiber A where
  obj Y := ⟨Y.val.left, by simpa using Y.property⟩
  map {Y Z} f := ⟨f.val.left, by
    let : (objectsOverFunctor p x).IsHomLift (𝟙 A) f.val := f.property
    apply IsHomLift.of_fac' (p := p) (𝟙 A) f.val.left Y.property Z.property
    simpa [objectsOverFunctor] using IsHomLift.fac' (objectsOverFunctor p x) (𝟙 A) f.val⟩

/-- Forgetting the arrow to `x` is injective on automorphisms. -/
private lemma objectsOverFiberForget_mapAut_injective {F C : Type*} [Category* F] [Category* C]
    {p : F ⥤ C} {x : F} {A : C}
    (y : (objectsOverFunctor p x).Fiber A) :
    Function.Injective ((objectsOverFiberForget p x A).mapAut y) := by
  intro a b hm
  apply Aut.ext
  apply Iso.ext
  apply Functor.Fiber.hom_ext
  apply CostructuredArrow.hom_ext
  exact congrArg (fun z : Aut ((objectsOverFiberForget p x A).obj y) => z.asIso.hom.val) hm

/-- An automorphism of the underlying object commuting with the arrow to `x` lifts to an
automorphism of an object of the fibre of `objectsOverFunctor p x`. -/
private lemma exists_objectsOverFiberForget_mapAut_eq {F C : Type*} [Category* F] [Category* C]
    {p : F ⥤ C} {x : F} {A : C}
    (y : (objectsOverFunctor p x).Fiber A) (b : Aut ((objectsOverFiberForget p x A).obj y))
    (hw : b.asIso.hom.val ≫ y.val.hom = y.val.hom) :
    ∃ a : Aut y, (objectsOverFiberForget p x A).mapAut y a = b := by
  let αO : y.val ≅ y.val := Over.isoMk (Functor.Fiber.fiberInclusion.mapIso b.asIso) hw
  have hαhom : αO.hom.left = b.asIso.hom.val := by
    simp [αO, Functor.Fiber.fiberInclusion, Functor.mapIso]
  have hαinv : αO.inv.left = b.asIso.inv.val := by
    simp [αO, Functor.Fiber.fiberInclusion, Functor.mapIso]
  have hlift (f : y.val ⟶ y.val) (c : (objectsOverFiberForget p x A).obj y ⟶
        (objectsOverFiberForget p x A).obj y)
      (hf : f.left = c.val) : (objectsOverFunctor p x).IsHomLift (𝟙 A) f := by
    apply IsHomLift.of_fac' (p := objectsOverFunctor p x) (𝟙 A) f y.property y.property
    let : p.IsHomLift (𝟙 A) c.val := c.property
    change p.map f.left = eqToHom y.property ≫ 𝟙 A ≫ eqToHom y.property.symm
    rw [hf]
    simpa using IsHomLift.fac' p (𝟙 A) c.val
  have hqhom := hlift αO.hom b.asIso.hom hαhom
  have hqinv := hlift αO.inv b.asIso.inv hαinv
  exact ⟨.of {
    hom := ⟨αO.hom, hqhom⟩
    inv := ⟨αO.inv, hqinv⟩
    hom_inv_id := Functor.Fiber.hom_ext αO.hom_inv_id
    inv_hom_id := Functor.Fiber.hom_ext αO.inv_hom_id },
    Aut.ext (Iso.ext (Functor.Fiber.hom_ext hαhom))⟩

private lemma fiberInclusion_mapIso_eqToIso {F C : Type*} [Category* F] [Category* C]
    {p : F ⥤ C} {A : C} {X Y : p.Fiber A}
    (hx : X = Y) (hε : X.val = Y.val) :
    Functor.Fiber.fiberInclusion.mapIso (eqToIso hx) = eqToIso hε := by
  apply Iso.ext
  cases hx
  cases hε
  rfl

private lemma eqToHom_conj_comp_eq_iff {F : Type*} [Category* F]
    {X X' Y Y' : F} (hε : X = X') (h₀ : Y = Y')
    (a : X ⟶ X) (r : X' ⟶ Y') :
    a ≫ eqToHom hε ≫ r ≫ eqToHom h₀.symm = eqToHom hε ≫ r ≫ eqToHom h₀.symm ↔
      (eqToHom hε.symm ≫ a ≫ eqToHom hε) ≫ r = r := by
  subst hε h₀
  simp

/-- The canonical retraction of `j` among objects over `x₀` is induced by the canonical
retraction of `i`. -/
private lemma canonicalRetraction_objectsOverFunctor_left
    {Λ : Type u} {k : Type w} [CommRing Λ] [Field k] [Algebra Λ k]
    {F : Type u₁} [Category.{v₁} F]
    {p : F ⥤ ArtinianLocalAlgCat.{u, max v w, w} Λ k}
    (hp : IsCofiberedInGroupoids p)
    {Aε : ArtinianLocalAlgCat.{u, max v w, w} Λ k}
    {x₀ : p.Fiber (residueFieldObject Λ k)} {xε : p.Fiber Aε}
    (g : residueFieldObject Λ k ⟶ Aε)
    (e : Aε ⟶ residueFieldObject Λ k)
    (hpair : IsCanonicalDualNumberPair g e)
    (i : x₀.val ⟶ xε.val) (hi : p.IsHomLift g i)
    {y₀ : (objectsOverFunctor p x₀.val).Fiber
      (residueFieldObject Λ k)}
    {yε : (objectsOverFunctor p x₀.val).Fiber Aε}
    (j : y₀.val ⟶ yε.val)
    (hj : (objectsOverFunctor p x₀.val).IsHomLift g j)
    (h₀ : y₀.val.left = x₀.val) (hε : yε.val.left = xε.val)
    (h₀hom : y₀.val.hom = eqToHom h₀)
    (hεhom : yε.val.hom = eqToHom hε ≫
      (canonicalRetraction hp g e hpair.split i hi).val)
    (hjleft : j.left ≫ eqToHom hε = eqToHom h₀ ≫ i) :
    (canonicalRetraction (isPredeformationCategory_objectsOverFunctor p hp x₀).cofibered
      g e hpair.split j hj).val.left =
      eqToHom hε ≫ (canonicalRetraction hp g e hpair.split i hi).val ≫
        eqToHom h₀.symm := by
  let hpq := isPredeformationCategory_objectsOverFunctor p hp x₀
  let r := (canonicalRetraction hp g e hpair.split i hi).val
  let rQ := (canonicalRetraction hpq.cofibered g e hpair.split j hj).val
  let he : yε.val.left ⟶ xε.val := eqToHom hε
  let h0i : x₀.val ⟶ y₀.val.left := eqToHom h₀.symm
  let t : yε.val.left ⟶ y₀.val.left := he ≫ r ≫ h0i
  let tQ : yε.val ⟶ y₀.val := Over.homMk t (by
    dsimp [t, he, h0i]
    rw [h₀hom, hεhom]
    simp [r, Category.assoc])
  have htQ : j ≫ tQ = 𝟙 y₀.val := by
    apply CostructuredArrow.hom_ext
    change j.left ≫ t = 𝟙 y₀.val.left
    dsimp [t, he, h0i]
    calc
      j.left ≫ (eqToHom hε ≫ r ≫ eqToHom h₀.symm) =
          (j.left ≫ eqToHom hε) ≫ r ≫ eqToHom h₀.symm := by
            simp [Category.assoc]
      _ = (eqToHom h₀ ≫ i) ≫ r ≫ eqToHom h₀.symm := by rw [hjleft]
      _ = 𝟙 y₀.val.left := by
        simp [r, Category.assoc, canonicalRetraction]
  obtain ⟨_, _, huniq⟩ := existsUnique_retraction hpq.cofibered g e hpair j hj
  exact congrArg Over.Hom.left ((huniq rQ
    (canonicalRetraction hpq.cofibered g e hpair.split j hj).property.2).trans
      (huniq tQ htQ).symm)

/-- An automorphism over `x₀` is infinitesimal exactly when the induced automorphism of `xε` is. -/
private lemma mem_infinitesimalAutomorphisms_objectsOverFunctor_iff
    {Λ : Type u} {k : Type w} [CommRing Λ] [Field k] [Algebra Λ k]
    {F : Type u₁} [Category.{v₁} F]
    {p : F ⥤ ArtinianLocalAlgCat.{u, max v w, w} Λ k}
    (hp : IsCofiberedInGroupoids p)
    {Aε : ArtinianLocalAlgCat.{u, max v w, w} Λ k}
    {x₀ : p.Fiber (residueFieldObject Λ k)} {xε : p.Fiber Aε}
    (g : residueFieldObject Λ k ⟶ Aε)
    (e : Aε ⟶ residueFieldObject Λ k)
    (hpair : IsCanonicalDualNumberPair g e)
    (i : x₀.val ⟶ xε.val) (hi : p.IsHomLift g i)
    {y₀ : (objectsOverFunctor p x₀.val).Fiber
      (residueFieldObject Λ k)}
    {yε : (objectsOverFunctor p x₀.val).Fiber Aε}
    (j : y₀.val ⟶ yε.val)
    (hj : (objectsOverFunctor p x₀.val).IsHomLift g j)
    (h₀ : y₀.val.left = x₀.val) (hε : yε.val.left = xε.val)
    (h₀hom : y₀.val.hom = eqToHom h₀)
    (hεhom : yε.val.hom = eqToHom hε ≫
      (canonicalRetraction hp g e hpair.split i hi).val)
    (hjleft : j.left ≫ eqToHom hε = eqToHom h₀ ≫ i)
    (a : Aut yε) :
    a ∈ infinitesimalAutomorphisms
        (isPredeformationCategory_objectsOverFunctor p hp x₀).cofibered g e hpair j hj ↔
      (eqToHom hε.symm ≫ a.asIso.hom.val.left ≫ eqToHom hε) ≫
          (canonicalRetraction hp g e hpair.split i hi).val =
        (canonicalRetraction hp g e hpair.split i hi).val := by
  rw [mem_infinitesimalAutomorphisms_iff, ← eqToHom_conj_comp_eq_iff hε h₀,
    ← canonicalRetraction_objectsOverFunctor_left hp g e hpair i hi j hj h₀ hε h₀hom hεhom hjleft]
  constructor
  · intro h
    simpa using congrArg Over.Hom.left h
  · intro h
    apply CostructuredArrow.hom_ext
    simpa using h

/-- An infinitesimal automorphism of `xε` lifts to an automorphism of an object `yε` over `x₀`
whose structure map is the canonical retraction. -/
private lemma exists_conjAut_objectsOverFiberForget_mapAut_eq
    {Λ : Type u} {k : Type w} [CommRing Λ] [Field k] [Algebra Λ k]
    {F : Type u₁} [Category.{v₁} F]
    {p : F ⥤ ArtinianLocalAlgCat.{u, max v w, w} Λ k}
    (hp : IsCofiberedInGroupoids p)
    {Aε : ArtinianLocalAlgCat.{u, max v w, w} Λ k}
    {x₀ : p.Fiber (residueFieldObject Λ k)} {xε : p.Fiber Aε}
    (g : residueFieldObject Λ k ⟶ Aε)
    (e : Aε ⟶ residueFieldObject Λ k)
    (hpair : IsCanonicalDualNumberPair g e)
    (i : x₀.val ⟶ xε.val) (hi : p.IsHomLift g i)
    {yε : (objectsOverFunctor p x₀.val).Fiber Aε} (hε : yε.val.left = xε.val)
    (hεhom : yε.val.hom = eqToHom hε ≫
      (canonicalRetraction hp g e hpair.split i hi).val)
    (a : Aut xε) (ha : a ∈ infinitesimalAutomorphisms hp g e hpair i hi) :
    ∃ b : Aut yε,
      (eqToIso (show (objectsOverFiberForget p x₀.val Aε).obj yε = xε from Subtype.ext hε)).conjAut
        ((objectsOverFiberForget p x₀.val Aε).mapAut yε b) = a := by
  let G := objectsOverFiberForget p x₀.val Aε
  have hx : G.obj yε = xε := Subtype.ext hε
  let b : Aut (G.obj yε) := (eqToIso hx).conjAut.symm a
  have hb : b.asIso.hom.val ≫ eqToHom hε = eqToHom hε ≫ a.asIso.hom.val := by
    have hc : (eqToIso hx).conjAut b = a := (eqToIso hx).conjAut.apply_symm_apply a
    have hm : ((eqToIso hε).conjAut (Functor.Fiber.fiberInclusion.mapAut _ b)).asIso =
        Functor.Fiber.fiberInclusion.mapIso a.asIso := by
      have hm' := congrArg (fun z => Functor.Fiber.fiberInclusion.mapIso z.asIso) hc
      rwa [Functor.map_conjAut, fiberInclusion_mapIso_eqToIso hx hε] at hm'
    have hmhom' : eqToHom hε.symm ≫ b.asIso.hom.val ≫ eqToHom hε = a.asIso.hom.val :=
      congrArg (fun z => z.hom) hm
    simpa [Category.assoc] using congrArg (fun z => eqToHom hε ≫ z) hmhom'
  have hw : b.asIso.hom.val ≫ yε.val.hom = yε.val.hom := by
    rw [hεhom, ← Category.assoc, hb, Category.assoc,
      (mem_infinitesimalAutomorphisms_iff hp g e hpair i hi a).mp ha]
  obtain ⟨αQ, hαQ⟩ := exists_objectsOverFiberForget_mapAut_eq yε b hw
  refine ⟨αQ, ?_⟩
  change (eqToIso hx).conjAut (G.mapAut yε αQ) = a
  rw [hαQ]
  simp [b]

/-- **Stacks Project, Tag 06JS (localization).** For a category `p` cofibred in groupoids over
`𝒞_Λ` and an object `x₀` over `k`, the infinitesimal automorphism group `Inf(F_{x₀})` of the
predeformation category `F_{x₀} = objectsOverFunctor p x₀` (formed at an object `y₀` lying over
`x₀` and its pushforward `yε` to the dual numbers) is identified with the pointwise
infinitesimal automorphism group `Inf_{x₀}(F)` of Tag 06JQ, formed at the pushforward `xε`
of `x₀` underlying `yε`. The identification is the unique group isomorphism that forgets the
arrow to `x₀`, i.e. sends an automorphism of `yε` to its underlying automorphism of `xε`.
Compare `tangentSpaceAtPoint`, Tag 06IK. -/
@[stacks 06JS "infinitesimal_automorphisms_of_localization"]
public theorem existsUnique_infinitesimalAutomorphismGroup_objectsOverFunctor_mulEquiv
    {Λ : Type u} {k : Type w} [CommRing Λ] [Field k] [Algebra Λ k]
    {F : Type u₁} [Category.{v₁} F]
    {p : F ⥤ ArtinianLocalAlgCat.{u, max v w, w} Λ k}
    (hp : IsCofiberedInGroupoids p)
    {Aε : ArtinianLocalAlgCat.{u, max v w, w} Λ k}
    {x₀ : p.Fiber (residueFieldObject Λ k)} {xε : p.Fiber Aε}
    (g : residueFieldObject Λ k ⟶ Aε)
    (e : Aε ⟶ residueFieldObject Λ k)
    (hpair : IsCanonicalDualNumberPair g e)
    (i : x₀.val ⟶ xε.val) (hi : p.IsHomLift g i)
    {y₀ : (objectsOverFunctor p x₀.val).Fiber
      (residueFieldObject Λ k)}
    {yε : (objectsOverFunctor p x₀.val).Fiber Aε}
    (j : y₀.val ⟶ yε.val)
    (hj : (objectsOverFunctor p x₀.val).IsHomLift g j)
    (h₀ : y₀.val.left = x₀.val) (hε : yε.val.left = xε.val)
    (h₀hom : y₀.val.hom = eqToHom h₀)
    (hεhom : yε.val.hom = eqToHom hε ≫
      (canonicalRetraction hp g e hpair.split i hi).val)
    (hjleft : j.left ≫ eqToHom hε = eqToHom h₀ ≫ i) :
    ∃! E :
      infinitesimalAutomorphismGroup
        (isPredeformationCategory_objectsOverFunctor p hp x₀)
        g e hpair j hj ≃* ↥(infinitesimalAutomorphisms hp g e hpair i hi),
      ∀ a, (E a).val.asIso.hom.val =
        eqToHom hε.symm ≫ a.val.asIso.hom.val.left ≫ eqToHom hε := by
  let hpq := isPredeformationCategory_objectsOverFunctor p hp x₀
  let G := objectsOverFiberForget p x₀.val Aε
  have hx : G.obj yε = xε := Subtype.ext hε
  let φ : Aut yε →* Aut xε := (eqToIso hx).conjAut.toMonoidHom.comp (G.mapAut yε)
  have hφ (a : Aut yε) :
      (φ a).asIso.hom.val = eqToHom hε.symm ≫ a.asIso.hom.val.left ≫ eqToHom hε := by
    change (Functor.Fiber.fiberInclusion.mapIso
      ((eqToIso hx).conjAut (G.mapAut yε a)).asIso).hom = _
    rw [Functor.map_conjAut, fiberInclusion_mapIso_eqToIso hx hε]
    rfl
  let S : Subgroup (Aut xε) := infinitesimalAutomorphisms hp g e hpair i hi
  let T : Subgroup (Aut yε) := infinitesimalAutomorphisms hpq.cofibered g e hpair j hj
  have hmem (a : Aut yε) : a ∈ T ↔ φ a ∈ S := by
    rw [mem_infinitesimalAutomorphisms_iff hp g e hpair i hi, hφ]
    exact mem_infinitesimalAutomorphisms_objectsOverFunctor_iff hp g e hpair i hi j hj h₀ hε
      h₀hom hεhom hjleft a
  have hφ_injective : Function.Injective φ := fun a b hab =>
    objectsOverFiberForget_mapAut_injective yε ((eqToIso hx).conjAut.injective hab)
  have hmap : T.map φ = S := by
    ext a
    refine ⟨fun ⟨b, hb, hba⟩ => hba ▸ (hmem b).mp hb, fun ha => ?_⟩
    obtain ⟨b, rfl⟩ :=
      exists_conjAut_objectsOverFiberForget_mapAut_eq hp g e hpair i hi hε hεhom a ha
    exact ⟨b, (hmem b).mpr ha, rfl⟩
  let E : T ≃* S := (T.equivMapOfInjective φ hφ_injective).trans (MulEquiv.subgroupCongr hmap)
  have hE (a : T) : (E a).val = φ a.val := rfl
  have hEval (a : T) :
      (E a).val.asIso.hom.val = eqToHom hε.symm ≫ a.val.asIso.hom.val.left ≫ eqToHom hε :=
    (congrArg (fun z => z.asIso.hom.val) (hE a)).trans (hφ a.val)
  exact ⟨E, hEval, fun E' hE' => MulEquiv.ext fun a => Subtype.ext <| Aut.ext <| Iso.ext <|
    Functor.Fiber.hom_ext <| (hE' a).trans (hEval a).symm⟩

/-- The special case of
`existsUnique_infinitesimalAutomorphismGroup_objectsOverFunctor_mulEquiv` (Tag 06JS) in which
`p` is itself a predeformation category, so that the right-hand side is its infinitesimal
automorphism group `infinitesimalAutomorphismGroup hp`. Only `hp.cofibered` is used; the
general statement assumes just that `p` is cofibred in groupoids. -/
public theorem infinitesimalAutomorphismGroup_objectsOverFunctor
    {Λ : Type u} {k : Type w} [CommRing Λ] [Field k] [Algebra Λ k]
    {F : Type u₁} [Category.{v₁} F]
    {p : F ⥤ ArtinianLocalAlgCat.{u, max v w, w} Λ k}
    (hp : IsPredeformationCategory p)
    {Aε : ArtinianLocalAlgCat.{u, max v w, w} Λ k}
    {x₀ : p.Fiber (residueFieldObject Λ k)} {xε : p.Fiber Aε}
    (g : residueFieldObject Λ k ⟶ Aε)
    (e : Aε ⟶ residueFieldObject Λ k)
    (hpair : IsCanonicalDualNumberPair g e)
    (i : x₀.val ⟶ xε.val) (hi : p.IsHomLift g i)
    {y₀ : (objectsOverFunctor p x₀.val).Fiber
      (residueFieldObject Λ k)}
    {yε : (objectsOverFunctor p x₀.val).Fiber Aε}
    (j : y₀.val ⟶ yε.val)
    (hj : (objectsOverFunctor p x₀.val).IsHomLift g j)
    (h₀ : y₀.val.left = x₀.val) (hε : yε.val.left = xε.val)
    (h₀hom : y₀.val.hom = eqToHom h₀)
    (hεhom : yε.val.hom = eqToHom hε ≫
      (canonicalRetraction hp.cofibered g e hpair.split i hi).val)
    (hjleft : j.left ≫ eqToHom hε = eqToHom h₀ ≫ i) :
    ∃! E :
      infinitesimalAutomorphismGroup
        (isPredeformationCategory_objectsOverFunctor p hp.cofibered x₀)
        g e hpair j hj ≃* infinitesimalAutomorphismGroup hp g e hpair i hi,
      ∀ a, (E a).val.asIso.hom.val =
        eqToHom hε.symm ≫ a.val.asIso.hom.val.left ≫ eqToHom hε :=
  existsUnique_infinitesimalAutomorphismGroup_objectsOverFunctor_mulEquiv hp.cofibered g e hpair
    i hi j hj h₀ hε h₀hom hεhom hjleft
end

end Deformation
