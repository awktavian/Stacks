module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

public section

namespace StacksFrontier.FiniteCounting

/-- Given ordinary and twisted traces, recover the two parity channels. -/
noncomputable def parityChannels (total twisted : ℝ) : ℝ × ℝ :=
  ((total + twisted) / 2, (total - twisted) / 2)

theorem parityChannels_exact (even odd : ℝ) :
    parityChannels (even + odd) (even - odd) = (even, odd) := by
  unfold parityChannels
  congr 1 <;> ring

theorem parityChannels_total_blind (e o δ : ℝ) :
    (e + δ) + (o - δ) = e + o := by ring

theorem parityChannels_error (T S T' S' ε η : ℝ)
    (hT : |T' - T| ≤ ε) (hS : |S' - S| ≤ η) :
    |(parityChannels T' S').1 - (parityChannels T S).1| ≤ (ε + η) / 2 ∧
      |(parityChannels T' S').2 - (parityChannels T S).2| ≤ (ε + η) / 2 := by
  change |(T' + S') / 2 - (T + S) / 2| ≤ _ ∧ |(T' - S') / 2 - (T - S) / 2| ≤ _
  rw [show (T' + S') / 2 - (T + S) / 2 = ((T' - T) + (S' - S)) / 2 by ring,
    show (T' - S') / 2 - (T - S) / 2 = ((T' - T) + -(S' - S)) / 2 by ring]
  simp only [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  constructor
  · exact (div_le_div_iff_of_pos_right (by norm_num)).mpr
      ((abs_add_le ..).trans (add_le_add hT hS))
  · exact (div_le_div_iff_of_pos_right (by norm_num)).mpr
      ((abs_add_le ..).trans (by rw [abs_neg]; exact add_le_add hT hS))

/-- Equal-sign errors attain the even bound, and opposite signs attain the odd bound. -/
theorem parityChannels_bound_sharp (ε η : ℝ) (he : 0 ≤ ε) (hh : 0 ≤ η) :
    |(parityChannels ε η).1 - (parityChannels 0 0).1| = (ε + η) / 2 ∧
      |(parityChannels ε (-η)).2 - (parityChannels 0 0).2| = (ε + η) / 2 := by
  have h : 0 ≤ (ε + η) / 2 := div_nonneg (add_nonneg he hh) (by norm_num)
  simp [parityChannels, abs_of_nonneg h]

#print axioms parityChannels_exact
#print axioms parityChannels_total_blind
#print axioms parityChannels_error
#print axioms parityChannels_bound_sharp

end StacksFrontier.FiniteCounting
