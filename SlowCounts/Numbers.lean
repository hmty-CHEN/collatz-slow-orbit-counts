import ExtremeStopping.Intervals.Bounds
import SlowCounts.Exponent

/-!
# The coefficient 7.65

El Jaouhari's preprint states the exponent 0.8968 at this coefficient. The
proof evaluates the parametric theorem at `v = 1.9533`.
-/

namespace Extreme.Sharp
open Real Finset Filter

/-- Copied from AxelHu's `Intervals/Bounds.lean`, where it is private. -/
private theorem log_interval (x m : ℝ) (hx : 0 < x) (n : ℕ)
    (h : let t := (x-1)/(x+1)
         |2 * (∑ i ∈ range n, t ^ (2*i+1) / (2*(i:ℝ)+1)) - m| +
           2 * (|t| ^ (2*n+1) / (1 - t^2)) ≤ 1/10^10) :
    |log x - m| ≤ 1/10^10 := by
  let t := (x-1)/(x+1)
  have hp : 0 < x+1 := by linarith
  have h1 : |t| < 1 := by
    rw [abs_lt]
    exact ⟨(lt_div_iff₀ hp).mpr (by linarith),(div_lt_iff₀ hp).mpr (by linarith)⟩
  have ha := sum_range_sub_log_div_le h1 n
  have hq : (1+t)/(1-t) = x := by
    rw [div_eq_iff (sub_pos.mpr (abs_lt.mp h1).2).ne']
    unfold t
    field_simp
    ring
  rw [hq] at ha
  dsimp only at h
  rw [abs_le]
  have hleft := (abs_le.mp ha).1
  have hright := (abs_le.mp ha).2
  have hi := (abs_le.mp (le_sub_iff_add_le.mpr h)).1
  have hj := (abs_le.mp (le_sub_iff_add_le.mpr h)).2
  unfold t at hleft hright
  constructor <;> linarith only [hleft,hright,hi,hj]

private theorem log2_bound : |log 2 - 0.69314718056| ≤ 1/10^10 :=
  log_interval _ _ (by norm_num) 12 (by norm_num [sum_range_succ])

private theorem log3_bound : |log 3 - 1.09861228867| ≤ 1/10^10 :=
  log_interval _ _ (by norm_num) 18 (by norm_num [sum_range_succ])

private theorem logv_bound : |log 1.9533 - 0.66952024993| ≤ 1/10^10 :=
  log_interval _ _ (by norm_num) 12 (by norm_num [sum_range_succ])

private theorem logw_bound : |log 0.9533 - (-0.04782562948)| ≤ 1/10^10 :=
  log_interval _ _ (by norm_num) 5 (by norm_num [sum_range_succ])

/-- Every large `[X, A X)` contains at least `X ^ 0.9978` odd integers `b`,
prime to three, with `7.65 log b < τ(b) < ∞`. -/
theorem count_at_765 :
    ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ,
      X^(0.9978:ℝ) ≤ (t.card : ℝ) ∧ ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A*X ∧
        Odd b ∧ ¬ 3 ∣ b ∧ ∃ n : ℕ, First b 1 n ∧ 7.65 * log (b : ℝ) < (n : ℝ) := by
  obtain ⟨l2,u2⟩ := abs_le.mp log2_bound
  obtain ⟨l3,u3⟩ := abs_le.mp log3_bound
  obtain ⟨lv,uv⟩ := abs_le.mp logv_bound
  obtain ⟨lw,uw⟩ := abs_le.mp logw_bound
  have e : G 1.9533 = 1.9533 * log 1.9533 - 0.9533 * log 0.9533 := by
    rw [G, show (1.9533:ℝ) - 1 = 0.9533 by norm_num]
  have hd : (0:ℝ) < 1.9533 * log 2 - log 3 := by linarith only [l2,u3]
  refine count_of_gap (v := 1.9533) (by norm_num) (by norm_num) ?_ ?_ ?_
  · rw [e]; linarith only [lv,uw,u3]
  · rw [lt_div_iff₀ hd]; linarith only [u2,l3]
  · rw [e]; linarith only [u2,l3,u3,lv,uw]

end Extreme.Sharp
