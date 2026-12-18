module

public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

/-!
# Filtered measurements on descent data

A filter is a compatible endomorphism, not necessarily an idempotent. A
measurement is a compatible morphism to a possibly different descent datum.
This example uses the descent API registered by Stacks Tag 026B. It does not
assert existence of global objects realizing arbitrary local descent data.
-/

@[expose] public section
open CategoryTheory Limits Opposite

namespace StacksFrontier.Examples

universe u v u' v' t

variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  {sq : ∀ i j, ChosenPullback (f i) (f j)}
  {sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)}
  {A B : F.DescentData' sq sq₃}

/-- The compatible composite represents filtering before measurement. -/
def filteredMeasurement (filter : A ⟶ A) (measure : A ⟶ B) : A ⟶ B :=
  filter ≫ measure

theorem filteredMeasurement_local (filter : A ⟶ A) (measure : A ⟶ B) (i : ι) :
    (filteredMeasurement filter measure).hom i = filter.hom i ≫ measure.hom i := rfl

theorem filteredMeasurement_seam (filter : A ⟶ A) (measure : A ⟶ B) (i j : ι) :
    (F.map (sq i j).p₁.op.toLoc).toFunctor.map (filter.hom i ≫ measure.hom i) ≫ B.hom i j =
      A.hom i j ≫ (F.map (sq i j).p₂.op.toLoc).toFunctor.map (filter.hom j ≫ measure.hom j) :=
  (filteredMeasurement filter measure).comm i j

/-- A postmeasurement seam can hide a filter defect unless the pulled-back
measurement is monic. This is the abstract cancellation direction. -/
theorem seam_reflected_by_mono {D E R : C} (left right : D ⟶ E)
    (measure : E ⟶ R) [Mono measure] (h : left ≫ measure = right ≫ measure) :
    left = right :=
  (cancel_mono measure).mp h

/-- Once source and target are global objects and the restriction functor
is fully faithful, the compatible filter-measurement pipeline has a unique
global realization. This proves descent of the arrow, not of its objects. -/
theorem existsUnique_global_filteredMeasurement
    {D : Type*} [Category D] (restrict : D ⥤ F.DescentData' sq sq₃)
    [restrict.Full] [restrict.Faithful] {U V : D}
    (filter : restrict.obj U ⟶ restrict.obj U) (measure : restrict.obj U ⟶ restrict.obj V) :
    ∃! global : U ⟶ V, restrict.map global = filteredMeasurement filter measure := by
  refine ⟨restrict.preimage (filteredMeasurement filter measure), restrict.map_preimage _, ?_⟩
  intro g hg
  apply restrict.map_injective
  rw [restrict.map_preimage]
  exact hg

#print axioms existsUnique_global_filteredMeasurement
#print axioms seam_reflected_by_mono
#print axioms filteredMeasurement_local
#print axioms filteredMeasurement_seam

end StacksFrontier.Examples
