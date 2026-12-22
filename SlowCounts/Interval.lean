import ExtremeStopping.Intervals.Octave
import SlowCounts.Supply

/-!
# From exact times to multiplicative intervals

AxelHu's `Intervals/Octave.lean` keeps half of the exponential rate, which is
enough for a positive exponent. Here the whole rate is kept.
-/

namespace Extreme.Sharp
open Filter Real

/-- Copied from `Intervals/Octave.lean`, where it is private. -/
private theorem clock_interval {A X : ℝ} (hA : 1 < A) (hX : 0 < X)
    {m n b : ℕ} (hb : 0 < b)
    (hlo : log X + log A / 4 < (n : ℝ) * log 2 - (m : ℝ) * log 3)
    (hhi : (n : ℝ) * log 2 - (m : ℝ) * log 3 ≤ log X + log A / 2)
    (hl : (1 - (1 - exp (-(log A / 4)))) * (2 : ℝ)^n ≤ (b : ℝ)*3^m)
    (hu : (b : ℝ)*3^m ≤ (2 : ℝ)^n) :
    X ≤ (b : ℝ) ∧ (b : ℝ) < A * X ∧ log (b : ℝ) ≤ log X + log A := by
  have hp : 0 < (b : ℝ) := by positivity
  have ha : 0 < A := by linarith
  rw [sub_sub_cancel] at hl
  have hl' := log_le_log (by positivity) hl
  have hu' := log_le_log (by positivity) hu
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow,
    log_mul hp.ne' (by positivity), log_pow] at hl'
  rw [log_mul hp.ne' (by positivity), log_pow, log_pow] at hu'
  have h := log_pos hA
  have hup : log (b : ℝ) < log X + log A := by linarith only [hu', hhi, h]
  refine ⟨(log_le_log_iff hX hp).mp ?_, (log_lt_log_iff hp (by positivity)).mp ?_, hup.le⟩
  · linarith only [hl', hlo]
  · rw [log_mul ha.ne' hX.ne', add_comm]; exact hup

private theorem eventual_clocks {v g a ε c r α : ℝ} (N : ℕ)
    (hgdef : g = v * log 2 - log 3) (hg : 0 < g) (hv : 0 < v)
    (ha : 0 < a) (hε : 0 < ε) (hc : c < v/g) (hr : 0 < r) (hα : α*g < r) :
    ∀ᶠ X : ℝ in atTop, ∃ m n : ℕ, N ≤ m ∧
      |(n : ℝ) - v*m| ≤ ε*m ∧ α * log X ≤ r * (m : ℝ) ∧
      c * (log X + a) < (n : ℝ) ∧
      log X + a/4 < (n : ℝ) * log 2 - (m : ℝ) * log 3 ∧
      (n : ℝ) * log 2 - (m : ℝ) * log 3 ≤ log X + a/2 := by
  obtain ⟨C,hC,happrox⟩ := bounded_clock_shift v ha
  have hgap : 0 < v - c*g := sub_pos.mpr ((lt_div_iff₀ hg).mp hc)
  have ht : Tendsto (fun X => log X / g) atTop atTop := tendsto_log_atTop.atTop_div_const hg
  filter_upwards [ht.eventually (eventually_ge_atTop (2*C + (N : ℝ))),
    (ht.atTop_mul_const hv).eventually (eventually_ge_atTop C),
    (ht.atTop_mul_const hε).eventually (eventually_ge_atTop ((1 + v)*C + ε*C)),
    (ht.atTop_mul_const hgap).eventually (eventually_gt_atTop (C+c*a)),
    (ht.atTop_mul_const (sub_pos.mpr hα)).eventually (eventually_ge_atTop (r*C))]
    with X htm htn hte htc htr
  let t := log X / g
  change 2*C + (N : ℝ) ≤ t at htm
  change C ≤ t*v at htn
  change (1 + v)*C + ε*C ≤ t*ε at hte
  change C + c*a < t*(v-c*g) at htc
  change r*C ≤ t*(r-α*g) at htr
  have htX : g*t = log X := mul_div_cancel₀ _ hg.ne'
  obtain ⟨m,n,hm,hn,hlo,hhi⟩ := happrox t
  rw [← hgdef, htX] at hlo hhi
  rw [abs_le] at hm hn
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hmN : (N : ℝ) ≤ m := by linarith only [htm, hm.1, hC]
  have hm0 : 0 ≤ m := by exact_mod_cast hN.trans hmN
  have hn0 : 0 ≤ n := by
    have : (0 : ℝ) ≤ n := by linarith only [hn.1, htn]
    exact_mod_cast this
  have em : (m.toNat : ℝ) = m := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
  have en : (n.toNat : ℝ) = n := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn0]
  refine ⟨m.toNat, n.toNat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (N : ℝ) ≤ m.toNat := by rwa [em]
    exact_mod_cast this
  · rw [em, en, abs_le]
    have he := mul_le_mul_of_nonneg_left hm.1 hε.le
    constructor
    · linarith only [hn.1, he, hte, mul_le_mul_of_nonneg_left hm.2 hv.le]
    · linarith only [hn.2, he, hte, mul_le_mul_of_nonneg_left hm.1 hv.le]
  · rw [em, ← htX]
    linarith only [htr, mul_le_mul_of_nonneg_left hm.1 hr.le]
  · rw [en, ← htX]
    linarith only [hn.1, htc]
  · rwa [en, em]
  · rwa [en, em]

/-- A supply of rate `r` at slope `v` yields every exponent below
`r / (v log 2 - log 3)` in every large interval `[X, A X)`. -/
theorem Supplies.every_interval {v r c α : ℝ} (hv : log 3 < v * log 2)
    (h : Supplies v r) (hr : 0 < r) (hc : c < v/(v * log 2 - log 3))
    (hα : α * (v * log 2 - log 3) < r) :
    ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ,
      X^α ≤ (t.card : ℝ) ∧ ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A*X ∧
        Odd b ∧ ¬ 3 ∣ b ∧ ∃ n : ℕ, First b 1 n ∧ c * log (b : ℝ) < (n : ℝ) := by
  let g := v * log 2 - log 3
  have hg : 0 < g := sub_pos.mpr hv
  have hv' : 0 < v := (mul_pos_iff_of_pos_right (log_pos (by norm_num : (1:ℝ)<2))).mp
    (lt_trans (log_pos (by norm_num : (1:ℝ)<3)) hv)
  have hc' : max c 0 < v/g := max_lt hc (div_pos hv' hg)
  obtain ⟨ε,hε,hs⟩ := h
  intro A hA
  have ha : 0 < log A := log_pos hA
  have hη : 0 < 1 - exp (-(log A / 4)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs _ hη)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventual_clocks N rfl hg hv' ha hε hc' hr hα] with X hX hcl
  obtain ⟨m,n,hm,hdiff,hrate,hslow,hlo,hhi⟩ := hcl
  obtain ⟨s,hsize,hs'⟩ := hN m hm n hdiff
  refine ⟨s, ?_, ?_⟩
  · rw [rpow_def_of_pos hX, mul_comm]
    exact (exp_le_exp.mpr hrate).trans hsize
  · intro b hb
    obtain ⟨hpos,ho,hnd,hfirst,hl,hu⟩ := hs' b hb
    obtain ⟨hl',hu',hlog⟩ := clock_interval hA hX hpos hlo hhi hl hu
    refine ⟨hl', hu', ho, hnd, n, hfirst, ?_⟩
    have hlog0 : 0 ≤ log (b : ℝ) := log_nonneg (by exact_mod_cast hpos)
    calc
      c * log (b : ℝ) ≤ max c 0 * log (b : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0
      _ ≤ max c 0 * (log X + log A) :=
        mul_le_mul_of_nonneg_left hlog (le_max_right _ _)
      _ < (n : ℝ) := hslow

end Extreme.Sharp
