module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

public section
namespace StacksFrontier.FiniteCounting

variable {V E : Type*} [Fintype E]

def cutEdge (w : ℕ) (u v : Bool) : ℕ := if u = v then 0 else w

def opposite (a b c d : Bool) : Bool :=
  (a && !b && !c && d) || (!a && b && c && !d)

theorem cutEdge_uncross (w : ℕ) (a b c d : Bool) :
    cutEdge w a c + cutEdge w b d =
      cutEdge w (a && b) (c && d) + cutEdge w (a || b) (c || d) +
        2 * (if opposite a b c d then w else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [cutEdge, opposite] <;> omega

/-- Edge indices are counted once; multiple edges are allowed. -/
def cut (src dst : E → V) (w : E → ℕ) (a : V → Bool) : ℕ :=
  ∑ e, cutEdge (w e) (a (src e)) (a (dst e))

def skewWeight (src dst : E → V) (w : E → ℕ) (a b : V → Bool) : ℕ :=
  ∑ e, if opposite (a (src e)) (b (src e)) (a (dst e)) (b (dst e)) then w e else 0

theorem cut_uncross_exact (src dst : E → V) (w : E → ℕ) (a b : V → Bool) :
    cut src dst w a + cut src dst w b =
      cut src dst w (fun v => a v && b v) + cut src dst w (fun v => a v || b v) +
        2 * skewWeight src dst w a b := by
  unfold cut skewWeight
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun e _ =>
    cutEdge_uncross (w e) (a (src e)) (b (src e)) (a (dst e)) (b (dst e)))

theorem cut_uncross_tight (src dst : E → V) (w : E → ℕ) (a b : V → Bool) :
    cut src dst w a + cut src dst w b =
      cut src dst w (fun v => a v && b v) + cut src dst w (fun v => a v || b v) ↔
      skewWeight src dst w a b = 0 := by
  have h := cut_uncross_exact src dst w a b
  omega

/-- If both uncrossed sets are admissible above the same cut threshold,
two tight crossing cuts force both new cuts tight and no skew slack. -/
theorem cut_uncross_threshold (src dst : E → V) (w : E → ℕ) (a b : V → Bool)
    (k : ℕ)
    (ha : cut src dst w a = k) (hb : cut src dst w b = k)
    (hi : k ≤ cut src dst w (fun v => a v && b v))
    (hu : k ≤ cut src dst w (fun v => a v || b v)) :
    cut src dst w (fun v => a v && b v) = k ∧
      cut src dst w (fun v => a v || b v) = k ∧
      skewWeight src dst w a b = 0 := by
  have h := cut_uncross_exact src dst w a b
  omega

#print axioms cutEdge_uncross
#print axioms cut_uncross_exact
#print axioms cut_uncross_tight
#print axioms cut_uncross_threshold

end StacksFrontier.FiniteCounting
