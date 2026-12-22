import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import SlowCounts.Interval
import SlowCounts.Reserve

/-!
# The exponent predicted by the stochastic model

The parametric statement uses the mean gap `v = 1 / θ`, where `θ` is the
fraction of odd steps. The closed form in the coefficient `c` follows by
continuity at `v = c log 3 / (c log 2 - 1)`.
-/

namespace Extreme.Sharp
open Real Filter Topology

theorem G_eq_entropy {v : ℝ} (hv : 1 < v) : G v = v * binEntropy (1/v) := by
  have h0 : 0 < v := zero_lt_one.trans hv
  have h1 : 0 < v - 1 := sub_pos.mpr hv
  have e : 1 - 1/v = (v-1)/v := by field_simp
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog, e,
    log_div one_ne_zero h0.ne', log_one, log_div h1.ne' h0.ne', G]
  field_simp
  ring

theorem G_two : G 2 = 2 * log 2 := by norm_num [G]

theorem G_le {v : ℝ} (hv : 1 < v) : G v ≤ v * log 2 := by
  rw [G_eq_entropy hv]
  exact mul_le_mul_of_nonneg_left binEntropy_le_log_two (zero_lt_one.trans hv).le

/-- Parametric form. For a mean gap `v` with `log 3 < G v` and `v ≤ 2`, every
coefficient below `v / (v log 2 - log 3)` occurs with every counting exponent
below `(G v - log 3) / (v log 2 - log 3)`. -/
theorem count_of_gap {v c α : ℝ} (hv : 1 < v) (hv2 : v ≤ 2) (hG : log 3 < G v)
    (hc : c < v/(v * log 2 - log 3)) (hα : α * (v * log 2 - log 3) < G v - log 3) :
    ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ,
      X^α ≤ (t.card : ℝ) ∧ ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A*X ∧
        Odd b ∧ ¬ 3 ∣ b ∧ ∃ n : ℕ, First b 1 n ∧ c * log (b : ℝ) < (n : ℝ) := by
  have h23 : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
  have hvd : log 3 < v * log 2 := hG.trans_le (G_le hv)
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt (sub_pos.mpr hG) hα)
  obtain ⟨hr0,hrα⟩ := max_lt_iff.mp hr
  obtain ⟨ρ,hrρ,hρ⟩ := exists_between hr'
  obtain ⟨r₁,hρr,hr₁⟩ := exists_between hρ
  -- a slightly smaller gap whose entropy still exceeds r₁ + log 3
  have hnear : ∀ᶠ w : ℝ in 𝓝[<] v, r₁ + log 3 < G w :=
    (continuous_G.continuousAt (x := v)).continuousWithinAt.eventually
      (lt_mem_nhds (by linarith only [hr₁]))
  have hlow : ∀ᶠ w : ℝ in 𝓝[<] v, 1 < w := nhdsWithin_le_nhds (lt_mem_nhds hv)
  have hup : ∀ᶠ w : ℝ in 𝓝[<] v, w < v := self_mem_nhdsWithin
  obtain ⟨w,hwG,hw1,hwv⟩ := (hnear.and (hlow.and hup)).exists
  have hr₁0 : 0 < r₁ := hr0.trans (hrρ.trans hρr)
  have hr₁2 : r₁ < log 2 := by
    have hm := strictMonoOn_G.monotoneOn (Set.mem_Ioi.mpr hv)
      (Set.mem_Ioi.mpr (by norm_num : (1:ℝ) < 2)) hv2
    rw [G_two] at hm
    linarith only [hm,hr₁,h23]
  obtain ⟨K,B,H,hW,hB,hd,hH,hK⟩ := wide_of_reserve (zero_lt_one.trans hw1) hwv hvd
    (hr0.trans hrρ) hρr (uniform_reserve hw1 hr₁0 hr₁2 hwG)
  exact (hW.supplies hB hd hH hr0 hrρ hK).every_interval hvd hr0 hc hrα

/-- `1 - c (log 2 - H(θ))` with `θ = (log 2 - 1/c) / log 3`, the fraction of odd
steps that produces the coefficient `c`, and `H` the natural binary entropy. -/
noncomputable def exponent (c : ℝ) : ℝ :=
  1 - c * (log 2 - binEntropy ((log 2 - 1/c)/log 3))

/-- **Main theorem.** Let `u > 1` solve `G u = log 3`. For every coefficient `c`
with `2 / log (4/3) ≤ c < u / (u log 2 - log 3) = 41.677...` and every
`α < exponent c`, each interval `[X, A X)` with `X` large contains at least
`X ^ α` odd integers prime to three whose first hitting time of `1` is finite
and larger than `c log b`. -/
theorem slow_orbit_count {u : ℝ} (hu : 1 < u) (he : G u = log 3) {c α : ℝ}
    (hμ : 2/log (4/3) ≤ c) (hΓ : c < u/(u * log 2 - log 3)) (hα : α < exponent c) :
    ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ,
      X^α ≤ (t.card : ℝ) ∧ ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A*X ∧
        Odd b ∧ ¬ 3 ∣ b ∧ ∃ n : ℕ, First b 1 n ∧ c * log (b : ℝ) < (n : ℝ) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have h43 : log (4/3) = 2 * log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  have hg : 0 < log (4/3) := log_pos (by norm_num)
  have hc0 : 0 < c := (div_pos two_pos hg).trans_le hμ
  have hμ' : 2 ≤ c * (2 * log 2 - log 3) := by
    rw [← h43]; exact (div_le_iff₀ hg).mp hμ
  have hk : 0 < c * log 2 - 1 := by linarith only [hμ', mul_pos hc0 h3]
  have hud := critical_drift hu he
  have hΓ' : c * (u * log 2 - log 3) < u := (lt_div_iff₀ (sub_pos.mpr hud)).mp hΓ
  let w := c * log 3/(c * log 2 - 1)
  have hw : w * (c * log 2 - 1) = c * log 3 := div_mul_cancel₀ _ hk.ne'
  have hw2 : w ≤ 2 := (div_le_iff₀ hk).mpr (by linarith only [hμ'])
  have huw : u < w := (lt_div_iff₀ hk).mpr (by linarith only [hΓ'])
  have hw1 : 1 < w := hu.trans huw
  have hw0 : 0 < w := zero_lt_one.trans hw1
  have hinv : (log 2 - 1/c)/log 3 = 1/w := by
    rw [div_eq_div_iff h3.ne' hw0.ne']
    field_simp
    linarith only [hw]
  have hcw : c * (w * log 2 - log 3) = w := by linarith only [hw]
  have hexp : c * (G w - log 3 - α * (w * log 2 - log 3)) = w * (exponent c - α) := by
    rw [exponent, hinv, G_eq_entropy hw1]
    linear_combination (-α + 1) * hcw
  have hpos : 0 < G w - log 3 - α * (w * log 2 - log 3) :=
    (mul_pos_iff_of_pos_left hc0).mp (hexp ▸ mul_pos hw0 (sub_pos.mpr hα))
  have hcont : Continuous (fun x : ℝ => G x - log 3 - α * (x * log 2 - log 3)) :=
    (continuous_G.sub continuous_const).sub
      (continuous_const.mul ((continuous_id'.mul continuous_const).sub continuous_const))
  have hnear : ∀ᶠ x : ℝ in 𝓝[<] w, 0 < G x - log 3 - α * (x * log 2 - log 3) :=
    (hcont.continuousAt (x := w)).continuousWithinAt.eventually (lt_mem_nhds hpos)
  have hlow : ∀ᶠ x : ℝ in 𝓝[<] w, u < x := nhdsWithin_le_nhds (lt_mem_nhds huw)
  have hup : ∀ᶠ x : ℝ in 𝓝[<] w, x < w := self_mem_nhdsWithin
  obtain ⟨v,hvα,hvu,hvw⟩ := (hnear.and (hlow.and hup)).exists
  have hv1 := hu.trans hvu
  have hvG : log 3 < G v := he ▸ strictMonoOn_G hu hv1 hvu
  have hvd : log 3 < v * log 2 := hvG.trans_le (G_le hv1)
  refine count_of_gap hv1 (hvw.le.trans hw2) hvG ?_ (by linarith only [hvα])
  rw [lt_div_iff₀ (sub_pos.mpr hvd)]
  linarith only [hw, mul_lt_mul_of_pos_right hvw hk]

end Extreme.Sharp
