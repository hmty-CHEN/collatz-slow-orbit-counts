import SlowCounts.Exponent

/-!
# The proportion of odd steps

A first visit to `1` after `n` steps, `m` of them odd, starts from `b` with
`log b = n log 2 - m log 3 - R` and `0 ≤ R ≤ log (m+1) / 6`. An orbit slower
than `c log b` therefore has an odd proportion above
`(log 2 - 1/c) / log 3 - o(1)`, and the main theorem turns into a count of the
starting values whose orbits have an odd proportion above a given `α < 1/u`.
-/

namespace Extreme.Sharp
open Real Finset Filter Topology

/-- The number of odd terms among `b, T b, …, T^(n-1) b`. -/
def oddSteps (b n : ℕ) : ℕ := #{j ∈ range n | Odd (T^[j] b)}

/-- `F(α) = 1 - (log 2 - H(α)) / (log 2 - α log 3)`, `H` the natural binary entropy. -/
noncomputable def ratioExponent (α : ℝ) : ℝ :=
  1 - (log 2 - binEntropy α)/(log 2 - α * log 3)

theorem first_pos {b n j : ℕ} (h : First b 1 n) (hj : j ≤ n) : 0 < T^[j] b := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have e := h.1
  rw [← Nat.sub_add_cancel hj, Function.iterate_add_apply, h0,
    Function.iterate_fixed (show T 0 = 0 from rfl)] at e
  exact zero_ne_one e

/-- The terms before the first visit to `1` are pairwise distinct. -/
theorem first_injOn {b n : ℕ} (h : First b 1 n) :
    Set.InjOn (fun j => T^[j] b) (Set.Iio n) := by
  have key : ∀ i j, i < j → j < n → T^[i] b ≠ T^[j] b := fun i j hij hj e => by
    refine h.2 (n-j+i) (by omega) ?_
    rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le]
    exact h.1
  intro i hi j hj e
  rcases lt_trichotomy i j with l|l|l
  · exact (key i j l hj e).elim
  · exact l
  · exact (key j i l hi e.symm).elim

/-- An odd term before the first visit to `1` is at least three. -/
theorem first_three_le {b n j : ℕ} (h : First b 1 n) (hj : j < n) (ho : Odd (T^[j] b)) :
    3 ≤ T^[j] b := by
  have h1 := h.2 j hj
  obtain ⟨k,hk⟩ := ho
  omega

theorem log_T {x : ℕ} (hx : 0 < x) :
    log (T x) = log x - log 2 + if Odd x then log 3 + log (1 + 1/(3*(x:ℝ))) else 0 := by
  have h0 : (0:ℝ) < x := Nat.cast_pos.mpr hx
  by_cases ho : Odd x
  · have e : (T x : ℝ) = x * (3 * (1 + 1/(3*(x:ℝ)))) / 2 := by
      rw [T, if_neg (by rw [Nat.odd_iff.mp ho]; decide),
        Nat.cast_div (by have := Nat.odd_iff.mp ho; omega) two_ne_zero]
      push_cast
      field_simp
    rw [if_pos ho, e, log_div (by positivity) two_ne_zero, log_mul h0.ne' (by positivity),
      log_mul three_ne_zero (by positivity)]
    ring
  · have he := Nat.not_odd_iff_even.mp ho
    rw [if_neg ho, T, if_pos (Nat.even_iff.mp he), Nat.cast_div he.two_dvd two_ne_zero,
      Nat.cast_two, log_div h0.ne' two_ne_zero, add_zero]

/-- The exact logarithm of an orbit whose terms are positive. -/
theorem log_iterate {b n : ℕ} (h : ∀ j ≤ n, 0 < T^[j] b) :
    log (b : ℝ) = n * log 2 - oddSteps b n * log 3
      - ∑ j ∈ range n with Odd (T^[j] b), log (1 + 1/(3*((T^[j] b : ℕ):ℝ)))
      + log ((T^[n] b : ℕ):ℝ) := by
  have e : ∑ j ∈ range n, (log ((T^[j+1] b : ℕ):ℝ) - log ((T^[j] b : ℕ):ℝ)) =
      ∑ j ∈ range n, (-log 2 +
        if Odd (T^[j] b) then log 3 + log (1 + 1/(3*((T^[j] b : ℕ):ℝ))) else 0) :=
    sum_congr rfl fun j hj => by
      rw [Function.iterate_succ_apply', log_T (h j (mem_range.mp hj).le)]
      ring
  rw [sum_range_sub (fun j => log ((T^[j] b : ℕ):ℝ)), sum_add_distrib, ← sum_filter,
    sum_add_distrib] at e
  simp only [sum_const, card_range, nsmul_eq_mul, Function.iterate_zero_apply] at e
  rw [oddSteps]
  linarith only [e]

/-- Distinct odd numbers from three on have a logarithmic total correction. -/
theorem correction_le (s : Finset ℕ) (h : ∀ x ∈ s, Odd x ∧ 3 ≤ x) :
    ∑ x ∈ s, log (1 + 1/(3*(x:ℝ))) ≤ log ((#s : ℝ)+1)/6 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hs := ih fun x hx => h x (mem_insert_of_mem hx)
    have ha' := h a (mem_insert_self a s)
    have hc : #s ≤ #(Ico 1 (a/2)) := by
      refine card_le_card_of_injOn (· / 2) (fun x hx => ?_) (fun x hx y hy e => ?_)
      · have h1 := ha x hx
        have h2 := h x (mem_insert_of_mem hx)
        have h3 := Nat.odd_iff.mp h2.1
        have h4 := Nat.odd_iff.mp ha'.1
        simp only [coe_Ico, Set.mem_Ico]
        omega
      · have h2 := Nat.odd_iff.mp (h x (mem_insert_of_mem hx)).1
        have h3 := Nat.odd_iff.mp (h y (mem_insert_of_mem hy)).1
        dsimp only at e
        omega
    rw [Nat.card_Ico] at hc
    have hm : 2*#s+3 ≤ a := by
      have h4 := Nat.odd_iff.mp ha'.1
      omega
    have hm' : 2*(#s:ℝ)+3 ≤ a := by exact_mod_cast hm
    have hp : (0:ℝ) < (#s:ℝ)+1 := by positivity
    have h5 : log (1 + 1/(3*(a:ℝ))) ≤ 1/(3*(2*(#s:ℝ)+3)) :=
      (log_le_sub_one_of_pos (by positivity)).trans (by
        rw [add_sub_cancel_left]
        exact one_div_le_one_div_of_le (by positivity) (by linarith only [hm']))
    have h6 := le_log_one_add_of_nonneg (one_div_pos.mpr hp).le
    rw [show 1 + 1/((#s:ℝ)+1) = ((#s:ℝ)+1+1)/((#s:ℝ)+1) by field_simp,
      log_div (by positivity) hp.ne',
      show 2*(1/((#s:ℝ)+1))/(1/((#s:ℝ)+1)+2) = 6*(1/(3*(2*(#s:ℝ)+3))) by
        field_simp; ring] at h6
    rw [sum_insert fun hx => (ha a hx).false, card_insert_of_notMem fun hx => (ha a hx).false,
      Nat.cast_succ]
    linarith only [hs,h5,h6]

/-- The orbit identity: with `m` odd steps before the first visit to `1` at time
`n`, `log b = n log 2 - m log 3 - R` and `0 ≤ R ≤ log (m+1) / 6`. -/
theorem first_log_eq {b n : ℕ} (h : First b 1 n) :
    ∃ R : ℝ, 0 ≤ R ∧ R ≤ log ((oddSteps b n : ℝ)+1)/6 ∧
      log (b : ℝ) = n * log 2 - oddSteps b n * log 3 - R := by
  have hi : Set.InjOn (fun j => T^[j] b) ({j ∈ range n | Odd (T^[j] b)} : Finset ℕ) :=
    (first_injOn h).mono fun j hj => mem_range.mp (mem_filter.mp (mem_coe.mp hj)).1
  refine ⟨∑ j ∈ range n with Odd (T^[j] b), log (1 + 1/(3*((T^[j] b : ℕ):ℝ))),
    sum_nonneg fun j _ => log_nonneg (le_add_of_nonneg_right (by positivity)),?_,?_⟩
  · have hc := correction_le (image (fun j => T^[j] b) {j ∈ range n | Odd (T^[j] b)}) (by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hj,ho⟩ := mem_filter.mp hj
      exact ⟨ho,first_three_le h (mem_range.mp hj) ho⟩)
    rwa [sum_image hi, card_image_of_injOn hi] at hc
  · have e := log_iterate fun j hj => first_pos h hj
    rwa [h.1, Nat.cast_one, log_one, add_zero] at e

/-- For `α < (log 2 - 1/c) / log 3`, a long orbit slower than `c log b` has an
odd proportion above `α`. -/
theorem ratio_of_slow {c α : ℝ} (hc : 0 < c) (hα : α * log 3 < log 2 - 1/c) :
    ∀ᶠ n : ℕ in atTop, ∀ b, First b 1 n → c * log (b : ℝ) < n → α * n < oddSteps b n := by
  have hδ := sub_pos.mpr hα
  have hl := (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).eventually
    (isLittleO_log_id_atTop.def hδ)
  filter_upwards [hl, eventually_ge_atTop 1] with n hn h1 b hb hs
  have h1' : (1:ℝ) ≤ n := by exact_mod_cast h1
  obtain ⟨R,-,hR,he⟩ := first_log_eq hb
  have hmn : (oddSteps b n : ℝ) ≤ n := by
    exact_mod_cast (card_filter_le _ _).trans (card_range n).le
  have hlog : log ((oddSteps b n : ℝ)+1) ≤ log ((n:ℝ)+1) :=
    log_le_log (by positivity) (by linarith only [hmn])
  have hs' : log (b : ℝ) < n * (1/c) := by
    rw [mul_one_div, lt_div_iff₀ hc]; linarith only [hs]
  rw [id, norm_of_nonneg (log_nonneg (by linarith only [h1'])),
    norm_of_nonneg (by linarith only [h1'])] at hn
  refine lt_of_mul_lt_mul_right ?_ (log_pos (by norm_num : (1:ℝ) < 3)).le
  nlinarith only [hn,hR,he,hlog,hs',mul_le_mul_of_nonneg_left h1' hδ.le,hδ]

/-- **Counting by the proportion of odd terms.** Let `u > 1` solve `G u = log 3`.
For `1/2 ≤ α < 1/u = 0.60908...` and `β < ratioExponent α`, each interval
`[X, A X)` with `X` large contains at least `X ^ β` odd integers prime to three
whose orbit reaches `1` and has more than a proportion `α` of odd terms before
its first visit to `1`. -/
theorem ones_ratio_count {u : ℝ} (hu : 1 < u) (he : G u = log 3) {α β : ℝ}
    (hα : 1/2 ≤ α) (hαu : α < 1/u) (hβ : β < ratioExponent α) :
    ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ,
      X^β ≤ (t.card : ℝ) ∧ ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A*X ∧
        Odd b ∧ ¬ 3 ∣ b ∧ ∃ n : ℕ, First b 1 n ∧ α * (n : ℝ) < (oddSteps b n : ℝ) := by
  intro A hA
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hud := critical_drift hu he
  have hαu' : α * u < 1 := (lt_div_iff₀ hu0).mp hαu
  have hd : 0 < log 2 - α * log 3 := by
    refine pos_of_mul_pos_right (a := u) ?_ hu0.le
    nlinarith only [hud, mul_lt_mul_of_pos_right hαu' h3]
  -- copied from the proof of `slow_orbit_count`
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
  -- a coefficient slightly above the one that corresponds to `α`
  have hcont : ContinuousAt exponent c := by
    unfold exponent
    fun_prop (disch := exact hc0.ne')
  have hnear : ∀ᶠ x : ℝ in 𝓝[>] c, β < exponent x :=
    nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds (hexp ▸ hβ)))
  have hhigh : ∀ᶠ x : ℝ in 𝓝[>] c, x < u/(u * log 2 - log 3) :=
    nhdsWithin_le_nhds (gt_mem_nhds hΓ)
  have hlow : ∀ᶠ x : ℝ in 𝓝[>] c, c < x := self_mem_nhdsWithin
  obtain ⟨c',hβ',hΓ',hcc⟩ := (hnear.and (hhigh.and hlow)).exists
  have hr : α * log 3 < log 2 - 1/c' := by
    linarith only [hci, one_div_lt_one_div_of_lt hc0 hcc]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ratio_of_slow (hc0.trans hcc) hr)
  filter_upwards [slow_orbit_count hu he (hμ.trans hcc.le) hΓ' hβ' A hA, eventually_gt_atTop 0,
    (tendsto_log_atTop.const_mul_atTop (hc0.trans hcc)).eventually_ge_atTop (N:ℝ)]
    with X ⟨t,ht,hb⟩ hX hXN
  refine ⟨t,ht,fun b hbt => ?_⟩
  obtain ⟨h1,h2,ho,hb3,n,hn,hs⟩ := hb b hbt
  refine ⟨h1,h2,ho,hb3,n,hn,hN n ?_ b hn hs⟩
  have := mul_le_mul_of_nonneg_left (log_le_log hX h1) (hc0.trans hcc).le
  exact_mod_cast (hXN.trans this).trans hs.le

end Extreme.Sharp
