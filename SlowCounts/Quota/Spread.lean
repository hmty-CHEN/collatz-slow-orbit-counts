import ExtremeStopping.Quota.Spread
import SlowCounts.Quota.Average

/-!
Adapted from AxelHu's `ExtremeStopping/Quota/Spread.lean` (MIT license),
with the quota `2 ^ ⌈n / B⌉` replaced by a quota of arbitrary real rate `B`.
-/

namespace Extreme.Sharp
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section

theorem trimmed_spread {C l n : ℕ} {B : ℝ} (hC : 11 ≤ C) (hB : Good B)
    (x : ℕ) (y : Block n) {a r : ℝ} (hr : 0 < r) (hn : (0:ℝ)<n) (hl : (l:ℝ) ≤ n)
    (high : (a-r)*((l:ℝ)+n) ≤ meanPrice C B (l+n) (x+3^l*y.val))
    (low : meanPrice C B l x ≤ (a+r)*l)
    (cap : ∀ z, meanPrice C B n z ≤ (a+r)*n) :
    a*l-3*r*n ≤ meanPrice C B l x ∧
      ∃ c : Fin (C*l+1), ∃ U : Lot, U ⊆ bestLot C B l x ∧
        ((bestLot C B l x).card:ℝ) ≤ 2*((↑(C*l):ℝ)+1)*U.card ∧
        ∀ w ∈ U, clk w = c.val ∧ a*n-7*(r*n) ≤ meanPrice C B n (residual x w y).val := by
  let W := bestLot C B l x
  let f := fun w => meanPrice C B n (residual x w y).val
  have eq : W.card = quota B l := bestLot_card hC hB l x
  have hq : (0:ℝ)<W.card := by rw [eq]; exact quota_pos_real B l
  have H : (W.card:ℝ) * (meanPrice C B (l+n) (x+3^l*y.val) - meanPrice C B l x) ≤
      ∑ w ∈ W, f w := by rw [eq]; exact meanPrice_add hC hB l x y
  have hln := mul_le_mul_of_nonneg_left hl hr.le
  constructor
  · have c : (∑ w ∈ W, f w) ≤ (W.card:ℝ)*((a+r)*n) := by
      refine (sum_le_sum (s:=W) (fun w _ => (show f w ≤ (a+r)*n from cap _))).trans ?_
      rw [sum_const,nsmul_eq_mul]
    have m := (mul_le_mul_iff_right₀ hq).mp (H.trans c)
    linarith only [m,high,hln]
  · have h : (W.card:ℝ) * (a*n-3*(r*n)) ≤ ∑ w ∈ W, f w := by
      refine (mul_le_mul_of_nonneg_left ?_ hq.le).trans H
      linarith only [hln,high,low]
    obtain ⟨A,hA,hW,hf⟩ := spread_high W f (mul_pos hr hn) h
      (fun w _ => by rw [←add_mul]; exact cap _)
    obtain ⟨c,U,hU,hc,hh⟩ := spread_clock (b:=C*l) A
      (fun w hw => (bestLot_cheap hC hB (hA hw)).2.1)
    refine ⟨c,U,hU.trans hA,?_,fun w hw => ⟨hh w hw,hf w (hU hw)⟩⟩
    change (W.card:ℝ) ≤ _
    linarith only [hc,hW]

end
end Extreme.Sharp
