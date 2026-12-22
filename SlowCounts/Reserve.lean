import ExtremeStopping.Quota.Reserve
import SlowCounts.Quota.Expand
import SlowCounts.Menu

/-!
# The uniform reserve at the entropy rate

AxelHu's uniform reserve gives every ternary target *some* exponential number
of cheap legal words. Here the rate is optimal: `exp (r l)` words for every
`r < G v - log 3`, the logarithmic number of words per target on average.
-/

namespace Extreme.Sharp
open Real Filter Finset CollatzEntropyBlock Extreme.Book
open scoped Classical

theorem uniform_means {s d : ℕ} (hd : 2 ≤ d) (hs : d ≤ s)
    (hcard : 3^d < (s-2).choose (d-2)) {r : ℝ} (hr : Good r)
    (hrate : r*d < log (factor d ((s-2).choose (d-2)))) {u : ℝ} (hu : (s : ℝ) < u*d) :
    ∃ C : ℕ, 11 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, meanPrice C r n x ≤ u*n := by
  obtain ⟨C,hC,typ⟩ := typical_menu hd hs hcard hr hrate
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨w,hw,hwu⟩ := exists_between ((div_lt_iff₀ hd').mpr hu)
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) (hw.trans hwu)
  let P := trimmed hC hr
  have hno : ¬ P.cofinal u := by
    intro hc
    obtain ⟨a,hua,env⟩ := P.envelope_of_cofinal hc
    have ha := hu0.trans_le hua
    exact P.squeeze ha env
      (trimmed_saving hC hr (hwu.trans_le hua) (typ w ((div_lt_iff₀ hd').mp hw)) env)
      (trimmed_expansion hC hr ha env)
  unfold Price.cofinal at hno
  push Not at hno
  obtain ⟨N,hN⟩ := hno
  exact ⟨C,hC,eventually_atTop.mpr ⟨N,fun n hn x => (hN n hn trivial () x).le⟩⟩

theorem retained_of_mean {C n x : ℕ} {r : ℝ} (hC : 11 ≤ C) (hr : Good r) (hn : 0 < n)
    {u v : ℝ} (hu : 0 < u) (hv : u < v) (h : meanPrice C r n x ≤ u*n) :
    ∃ F : Lot, (quota r n : ℝ) * ((v-u)/v) ≤ (F.card : ℝ) ∧
      ∀ w ∈ F, w.length = n ∧ (clk w : ℝ) ≤ v*n ∧ Legal w x := by
  let A := bestLot C r n x
  let P := fun w : Word => (clk w : ℝ) ≤ v*n
  let F := A.filter P
  have hs : (∑ _w ∈ A, v*(n : ℝ)) ≤
      ∑ w ∈ A, ((if P w then v*n else 0) + (clk w : ℝ)) := by
    apply sum_le_sum
    intro w _
    by_cases hw : P w
    · rw [if_pos hw]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · rw [if_neg hw,zero_add]
      exact le_of_not_ge hw
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hs
  change (A.card : ℝ)*(v*n) ≤ (F.card : ℝ)*(v*n) + ∑ w ∈ A, (clk w : ℝ) at hs
  rw [show A.card = quota r n from bestLot_card hC hr n x, ← quota_mul_meanPrice] at hs
  refine ⟨F, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ (hu.trans hv)]
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<n by exact_mod_cast hn)).mp
    linarith only [hs, mul_le_mul_of_nonneg_left h (quota_pos_real r n).le]
  · intro w hw
    obtain ⟨ha,hp⟩ := mem_filter.mp hw
    obtain ⟨hl,_,hx⟩ := bestLot_cheap hC hr ha
    exact ⟨hl,hp,hx⟩

/-- **Uniform reserve at the entropy rate.** For large `l`, every ternary
target has at least `exp (r l)` legal words of length `l` and clock at most
`v l`, for each `r < G v - log 3`. (The bound `r < log 2` is automatic
in the range `v ≤ 2` used below.) -/
theorem uniform_reserve {v r : ℝ} (hv : 1 < v) (hr : 0 < r) (hr2 : r < log 2)
    (hG : r + log 3 < G v) :
    ∀ᶠ l : ℕ in atTop, ∀ x : ℕ, ∃ F : Finset Word, exp (r*l) ≤ (F.card:ℝ) ∧
      ∀ w ∈ F, w.length = l ∧ (clk w:ℝ) ≤ v*l ∧ Legal w x := by
  obtain ⟨r₁,hrr,hr₁⟩ := exists_between (lt_min hr2 (lt_sub_iff_add_lt.mpr hG))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hr₁
  have good : Good r₁ := ⟨hr.trans hrr,h1.le⟩
  obtain ⟨s,d,hd,hs,hsv,hbig⟩ := exists_entropic_menu (ℓ := r₁ + log 3) hv
    (by linarith only [h2])
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hM : (0:ℝ) < ((s-2).choose (d-2) : ℕ) := by
    exact_mod_cast Nat.choose_pos (show d-2 ≤ s-2 by omega)
  have hrate : r₁*d < log (factor d ((s-2).choose (d-2))) := by
    rw [factor,log_div hM.ne' (by positivity),log_pow]
    linarith only [hbig]
  have hcard : 3^d < (s-2).choose (d-2) := by
    have h : (3:ℝ)^d < ((s-2).choose (d-2) : ℕ) := by
      apply (log_lt_log_iff (by positivity) hM).mp
      rw [log_pow]
      linarith only [hbig, mul_pos good.1 hd']
    exact_mod_cast h
  obtain ⟨u,hsu,huv⟩ := exists_between ((div_lt_iff₀ hd').mpr hsv)
  have hu : 0 < u := lt_of_le_of_lt (by positivity) hsu
  obtain ⟨C,hC,hm⟩ := uniform_means hd hs hcard good hrate ((div_lt_iff₀ hd').mp hsu)
  have hp : 0 < (v-u)/v := div_pos (sub_pos.mpr huv) (hu.trans huv)
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (sub_pos.mpr hrr)
  filter_upwards [hm, eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop (-log ((v-u)/v)))] with n hn h0 hlarge x
  obtain ⟨F,hF,hgood⟩ := retained_of_mean hC good h0 hu huv (hn x)
  refine ⟨F,?_,hgood⟩
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (le_quota r₁ n) hp.le).trans hF)
  change -log ((v-u)/v) ≤ (n:ℝ)*(r₁-r) at hlarge
  rw [← exp_log hp, ← exp_add]
  exact exp_le_exp.mpr (by linarith only [hlarge])

end Extreme.Sharp
