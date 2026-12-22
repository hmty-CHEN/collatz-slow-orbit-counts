import SlowCounts.Progression
import SlowCounts.Ratio

/-!
# The proportion of odd steps, in residue classes and for an arbitrary target

`Ratio.lean` for a first visit to a number `a` prime to three. The identity for
`log b` gains the constant `log a ≥ 0`. The bound used for the correction allows for the
term `1`, which adds at most `1/3`; it can only occur for `b = 1`.
-/

namespace Extreme.Sharp
open Real Finset Filter Topology

/-- The orbit identity for a first visit to `a`, with the bound `1/3 + log (n+1) / 6`
for the correction. -/
theorem log_le_of_first {a b n : ℕ} (ha : 0 < a) (h : First b a n) :
    n * log 2 - oddSteps b n * log 3 - (1/3 + log ((n:ℝ)+1)/6) ≤ log (b:ℝ) := by
  have pos : ∀ j ≤ n, 0 < T^[j] b := fun j hj => Nat.pos_of_ne_zero fun h0 => by
    have e := h.1
    rw [← Nat.sub_add_cancel hj, Function.iterate_add_apply, h0,
      Function.iterate_fixed (show T 0 = 0 from rfl)] at e
    omega
  have key : ∀ i j, i < j → j < n → T^[i] b ≠ T^[j] b := fun i j hij hj e => by
    refine h.2 (n-j+i) (by omega) ?_
    rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le]
    exact h.1
  let J := {j ∈ range n | Odd (T^[j] b)}
  have hi : Set.InjOn (fun j => T^[j] b) (J : Set ℕ) := fun i hi j hj e => by
    have hi := mem_range.mp (mem_filter.mp hi).1
    have hj := mem_range.mp (mem_filter.mp hj).1
    rcases lt_trichotomy i j with l|l|l
    · exact (key i j l hj e).elim
    · exact l
    · exact (key j i l hi e.symm).elim
  let S := J.image fun j => T^[j] b
  let f := fun x : ℕ => log (1 + 1/(3*(x:ℝ)))
  have f0 (x : ℕ) : 0 ≤ f x := log_nonneg (le_add_of_nonneg_right (by positivity))
  have hc := correction_le (S.erase 1) fun x hx => by
    obtain ⟨h1,hx⟩ := mem_erase.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have ho := (mem_filter.mp hj).2
    obtain ⟨k,hk⟩ := id ho
    exact ⟨ho,by omega⟩
  have hS : ∑ x ∈ S, f x ≤ f 1 + ∑ x ∈ S.erase 1, f x :=
    (sum_le_sum_of_subset_of_nonneg (insert_erase_subset 1 S) fun x _ _ => f0 x).trans_eq
      (sum_insert (notMem_erase 1 S))
  have h1 : f 1 ≤ 1/3 := (log_le_sub_one_of_pos (by positivity)).trans (by norm_num)
  have hn : ((#(S.erase 1) : ℕ):ℝ) ≤ n := by
    exact_mod_cast (card_erase_le.trans card_image_le).trans
      ((card_filter_le _ _).trans (card_range n).le)
  have hl : log ((#(S.erase 1) : ℝ)+1) ≤ log ((n:ℝ)+1) :=
    log_le_log (by positivity) (by linarith only [hn])
  have e := log_iterate pos
  rw [h.1] at e
  have hs : ∑ x ∈ S, f x = ∑ j ∈ J, log (1 + 1/(3*((T^[j] b : ℕ):ℝ))) := sum_image hi
  have hla : 0 ≤ log (a:ℝ) := log_nonneg (by exact_mod_cast ha)
  change log (b:ℝ) = _ - ∑ j ∈ J, _ + _ at e
  linarith only [hc,hS,h1,hl,e,hs,hla]

/-- `ratio_of_slow` for a first visit to `a`. -/
theorem ratio_of_slow_to {a : ℕ} (ha : 0 < a) {c α : ℝ} (hc : 0 < c)
    (hα : α * log 3 < log 2 - 1/c) :
    ∀ᶠ n : ℕ in atTop, ∀ b, First b a n → c * log (b : ℝ) < n → α * n < oddSteps b n := by
  have hδ := sub_pos.mpr hα
  have hl := (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).eventually
    (isLittleO_log_id_atTop.def hδ)
  filter_upwards [hl, eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop.atTop_mul_const
    hδ).eventually (eventually_ge_atTop (1:ℝ))] with n hn h1 h2 b hb hs
  have h1' : (1:ℝ) ≤ n := by exact_mod_cast h1
  have he := log_le_of_first ha hb
  have hs' : log (b : ℝ) < n * (1/c) := by
    rw [mul_one_div, lt_div_iff₀ hc]; linarith only [hs]
  rw [id, norm_of_nonneg (log_nonneg (by linarith only [h1'])),
    norm_of_nonneg (by linarith only [h1'])] at hn
  refine lt_of_mul_lt_mul_right ?_ (log_pos (by norm_num : (1:ℝ) < 3)).le
  nlinarith only [hn,he,hs',h2,mul_le_mul_of_nonneg_left h1' hδ.le]

/-- The coefficient slightly above `1 / (log 2 - α log 3)` used in `ones_ratio_count`;
the argument is copied from there. -/
private theorem exists_coefficient {u : ℝ} (hu : 1 < u) (he : G u = log 3) {α β : ℝ}
    (hα : 1/2 ≤ α) (hαu : α < 1/u) (hβ : β < ratioExponent α) :
    ∃ c, 0 < c ∧ 2/log (4/3) ≤ c ∧ c < u/(u*log 2-log 3) ∧ β < exponent c ∧
      α*log 3 < log 2-1/c := by
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hud := critical_drift hu he
  have hαu' : α * u < 1 := (lt_div_iff₀ hu0).mp hαu
  have hd : 0 < log 2 - α * log 3 := by
    refine pos_of_mul_pos_right (a := u) ?_ hu0.le
    nlinarith only [hud, mul_lt_mul_of_pos_right hαu' h3]
  have h43 : log (4/3) = 2 * log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  let c := 1/(log 2 - α * log 3)
  have hc0 : 0 < c := one_div_pos.mpr hd
  have hci : 1/c = log 2 - α * log 3 := one_div_one_div _
  have hμ : 2/log (4/3) ≤ c := by
    rw [div_le_div_iff₀ (log_pos (by norm_num)) hd, h43]
    nlinarith only [mul_le_mul_of_nonneg_right hα h3.le]
  have hΓ : c < u/(u * log 2 - log 3) := by
    rw [div_lt_div_iff₀ hd (sub_pos.mpr hud)]
    nlinarith only [mul_lt_mul_of_pos_right hαu' h3]
  have hexp : exponent c = ratioExponent α := by
    rw [exponent, hci, sub_sub_cancel, mul_div_cancel_right₀ _ h3.ne', ratioExponent,
      one_div_mul_eq_div]
  have hcont : ContinuousAt exponent c := by
    unfold exponent
    fun_prop (disch := exact hc0.ne')
  have hnear : ∀ᶠ x : ℝ in 𝓝[>] c, β < exponent x :=
    nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds (hexp ▸ hβ)))
  have hhigh : ∀ᶠ x : ℝ in 𝓝[>] c, x < u/(u * log 2 - log 3) :=
    nhdsWithin_le_nhds (gt_mem_nhds hΓ)
  have hlow : ∀ᶠ x : ℝ in 𝓝[>] c, c < x := self_mem_nhdsWithin
  obtain ⟨x,h1,h2,h4⟩ := (hnear.and (hhigh.and hlow)).exists
  exact ⟨x,hc0.trans h4,hμ.trans h4.le,h2,h1,
    by linarith only [hci, one_div_lt_one_div_of_lt hc0 h4]⟩

/-- **Counting by the proportion of odd terms, in every residue class and for every
target prime to three.** The numbers counted in the class of `s` modulo `q` first visit
`a` at the common time `n` and have more than `α n` odd terms before that visit. -/
theorem ones_ratio_count_class {a : ℕ} (ha : ¬ 3 ∣ a) {u : ℝ} (hu : 1 < u)
    (he : G u = log 3) {α β : ℝ} (hα : 1/2 ≤ α) (hαu : α < 1/u) (hβ : β < ratioExponent α) :
    ∀ A : ℝ, 1 < A → ∀ q h : ℕ, 0 < q → 0 < h → ∀ᶠ X : ℝ in atTop, ∀ e : ℕ,
      ∃ n : ℕ, n ≡ e [MOD h] ∧ ∀ s : ℕ, ∃ t : Finset ℕ, X^β ≤ (t.card : ℝ) ∧ ∀ b ∈ t,
        X ≤ (b:ℝ) ∧ (b:ℝ) < A*X ∧ b ≡ s [MOD q] ∧ First b a n ∧
          α * (n:ℝ) < (oddSteps b n : ℝ) := by
  intro A hA q h hq hh
  obtain ⟨c,hc,hμ,hΓ,hβc,hr⟩ := exists_coefficient hu he hα hαu hβ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ratio_of_slow_to (by omega : 0 < a) hc hr)
  filter_upwards [slow_orbit_count_class ha hu he hμ hΓ hβc A hA q h hq hh,
    eventually_gt_atTop 0,
    (tendsto_log_atTop.const_mul_atTop hc).eventually_ge_atTop (N:ℝ)] with X hX hX0 hXN e
  obtain ⟨n,hn,H⟩ := hX e
  refine ⟨n,hn,fun s => ?_⟩
  obtain ⟨t,ht,hb⟩ := H s
  refine ⟨t,ht,fun b hbt => ?_⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := hb b hbt
  refine ⟨h1,h2,h3,h4,hN n ?_ b h4 h5⟩
  have := mul_le_mul_of_nonneg_left (log_le_log hX0 h1) hc.le
  exact_mod_cast (hXN.trans this).trans h5.le

end Extreme.Sharp
