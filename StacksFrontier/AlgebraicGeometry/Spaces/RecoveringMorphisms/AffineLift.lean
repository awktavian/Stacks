module

public import StacksFrontier.AlgebraicGeometry.Spaces.RecoveringMorphisms.StalkHenselian
public import StacksFrontier.CategoryTheory.Sites.LeftAdjointCoveringLift

/-!
# Lifting points of the inverse-image stalk to affine charts

Let `(g, g♯)` be a morphism of the small étale ringed topoi of two algebraic spaces `X` and `Y`
and `x̄` a geometric point of `X`.  The functor `F ↦ (g⁻¹F)_x̄` is a left adjoint, so its points
lift along coverings (`CategoryTheory.Sheaf.exists_map_yoneda_map_eq`).  This file records the
two instances of that used in the proof of Stacks 04KL: a point of `(g⁻¹h_P)_x̄` lifts to an
affine open of the chart `P`, and `(g⁻¹h_V)_x̄` is nonempty for some affine étale chart `V` of `Y`.

## Main results

* `AlgebraicGeometry.Space.exists_affineOpen_lift`: a point over a chart lifts to an affine open
  of it.
* `AlgebraicGeometry.Space.exists_affine_invStalk`: some affine chart has a point.

## References

* [Stacks Project, Tag 04KL](https://stacks.math.columbia.edu/tag/04KL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS}
  (g : RingedToposHom (smallEtaleRingedTopos B S hS X) (smallEtaleRingedTopos B S hS Y))
  (x : GeometricPoint B S hS X.obj)

attribute [local instance] smallEtaleTopology_subcanonical

/-- The affine opens of an étale chart, restricted to as charts, cover it. -/
theorem generate_ofArrows_affineOpens_mem_topology (P : SmallEtale B S hS Y.obj) :
    Sieve.generate (Presieve.ofArrows
        (fun O : ((BigFppfOver.toScheme B S hS).obj P.obj.left).affineOpens =>
          chartOpenRestriction B S hS Y.obj P O.val)
        (fun O => chartOpenRestrictionHom B S hS Y.obj P O.val)) ∈
      SmallEtale.topology B S hS Y.obj P := by
  refine smallEtale_sieve_of_pointwise_covering B S hS Y.obj P _ fun z ↦ ?_
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ z)
  refine ⟨chartOpenRestriction B S hS Y.obj P V, chartOpenRestrictionHom B S hS Y.obj P V,
    Sieve.le_generate _ _ _ (Presieve.ofArrows.mk (⟨V, hV⟩ :
      ((BigFppfOver.toScheme B S hS).obj P.obj.left).affineOpens)), ⟨z, hzV⟩, ?_⟩
  have h : (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS Y.obj).map
      (chartOpenRestrictionHom B S hS Y.obj P V)) = V.ι :=
    chartOpenRestrictionHom_toScheme B S hS Y.obj P V
  rw [h]
  rfl

/-- **A point of the inverse-image stalk over a chart lifts to an affine open of the chart.** -/
theorem exists_affineOpen_lift (P : SmallEtale B S hS Y.obj)
    (τ : (invStalk g x).obj ((SmallEtale.topology B S hS Y.obj).yoneda.obj P)) :
    ∃ (O : ((BigFppfOver.toScheme B S hS).obj P.obj.left).affineOpens)
      (τ' : (invStalk g x).obj ((SmallEtale.topology B S hS Y.obj).yoneda.obj
        (chartOpenRestriction B S hS Y.obj P O.val))),
      (invStalk g x).map ((SmallEtale.topology B S hS Y.obj).yoneda.map
        (chartOpenRestrictionHom B S hS Y.obj P O.val)) τ' = τ :=
  Sheaf.exists_map_yoneda_map_eq (invStalk g x)
    (fun O : ((BigFppfOver.toScheme B S hS).obj P.obj.left).affineOpens =>
      chartOpenRestriction B S hS Y.obj P O.val)
    (fun O => chartOpenRestrictionHom B S hS Y.obj P O.val)
    (generate_ofArrows_affineOpens_mem_topology P) τ

/-- **Some affine étale chart of `Y` has a point in the inverse-image stalk.** The functor
`F ↦ (g⁻¹F)_x̄` carries the terminal sheaf to a point, which lifts along the covering of the
terminal sheaf by an atlas of `Y`, and then to an affine open of the atlas. -/
theorem exists_affine_invStalk :
    ∃ (V₀ : SmallEtale B S hS Y.obj) (_ : IsAffine (chartSch V₀)),
      Nonempty ((invStalk g x).obj ((SmallEtale.topology B S hS Y.obj).yoneda.obj V₀)) := by
  have : HasFiniteProducts (Sheaf (SmallEtale.topology B S hS Y.obj) (Type u)) := inferInstance
  have hlim : PreservesFiniteLimits (invStalk g x) := by
    have := g.toToposHom.preservesFiniteLimits
    exact comp_preservesFiniteLimits _ _
  have : PreservesFiniteProducts (invStalk g x) :=
    ⟨fun n => PreservesFiniteLimits.preservesFiniteLimits (Discrete (Fin n))⟩
  obtain ⟨T, a, hsurj, hetale⟩ := Y.property.exists_atlas
  set Va : SmallEtale B S hS Y.obj := ⟨CostructuredArrow.mk a, hetale⟩
  have hsub : ∀ W : SmallEtale B S hS Y.obj,
      Subsingleton ((⊤_ Sheaf (SmallEtale.topology B S hS Y.obj) (Type u)).obj.obj (op W)) :=
    fun W => @Unique.instSubsingleton _
      (Functor.uniqueTerminalObj (P := Sheaf.sectionsFunctor.{u} (SmallEtale.topology B S hS Y.obj)
        (op W)))
  obtain ⟨-, σ, -⟩ := Sheaf.exists_map_yonedaEquiv_symm_eq (invStalk g x)
    (F := ⊤_ Sheaf (SmallEtale.topology B S hS Y.obj) (Type u)) (K := PUnit.{u + 1})
    (fun _ => Va)
    (fun _ => (default : (Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.obj) (op Va)).obj
      (⊤_ Sheaf (SmallEtale.topology B S hS Y.obj) (Type u)))) (fun W _ ↦ by
      refine ⟨Sieve.generate (Presieve.singleton (SmallEtale.prodFst B S hS Y.obj W Va)), ?_,
        fun W' i hi ↦ ?_⟩
      · refine smallEtale_sieve_of_pointwise_covering B S hS Y.obj W _ fun z ↦ ?_
        have hs : Surjective ((BigFppfOver.toScheme B S hS).map (W.property.rep.fst' a)) :=
          hsurj.property W.obj.hom _ _ (W.property.rep.isPullback' a).flip
        obtain ⟨z', hz'⟩ := hs.surj z
        exact ⟨SmallEtale.prodObj B S hS Y.obj W Va, SmallEtale.prodFst B S hS Y.obj W Va,
          Sieve.le_generate _ _ _ (Presieve.singleton.mk), z', hz'⟩
      · obtain ⟨_, h, _, ⟨⟩, -⟩ := hi
        exact ⟨PUnit.unit, h ≫ SmallEtale.prodSnd B S hS _ W Va, (hsub W').elim _ _⟩)
    (Functor.uniqueTerminalObj (P := invStalk g x)).default
  obtain ⟨O, τ', -⟩ := exists_affineOpen_lift g x Va σ
  exact ⟨chartOpenRestriction B S hS Y.obj Va O.val, O.property, ⟨τ'⟩⟩

end AlgebraicGeometry.Space
