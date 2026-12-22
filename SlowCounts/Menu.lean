import ExtremeStopping.Intervals.Growth
import ExtremeStopping.Tables.Book

/-!
# Menus of nearly entropic size

`G v = v log v - (v-1) log (v-1)` is the exponential growth rate, per letter,
of the number of words of average cost `v`. For every `ℓ < G v` there is one
finite menu of average cost below `v` with more than `exp (ℓ d)` words.
The case `ℓ = log 3` is `Extreme.exists_large_word_set`; the proof is the same.
-/

open Real Filter Finset

namespace Extreme.Sharp

/-- Copied from AxelHu's `Intervals/Growth.lean`, where it is private. -/
private theorem weight_bound {v : ℝ} (hv : 1 < v) {D N : ℕ} (hDN : D ≤ N)
    (hl : (N : ℝ) ≤ v*D) (hu : v*D < (N : ℝ)+1) :
    v ^ N ≤ ((N : ℝ)+1) * ((v-1)^(N-D) * (N.choose D : ℝ)) := by
  have hp : 0 < v - 1 := sub_pos.mpr hv
  have hv0 : 0 < v := lt_trans zero_lt_one hv
  let f := fun j : ℕ => (v-1)^(N-j) * (N.choose j : ℝ)
  have fnn (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have recu (j : ℕ) (hj : j < N) :
      f (j+1) * (((j : ℝ)+1)*(v-1)) = f j * ((N : ℝ) - j) := by
    have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq N j)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj.le] at hc
    dsimp [f]
    rw [show N-j = N-(j+1)+1 by omega, pow_succ]
    calc
      _ = (v-1)^(N-(j+1)) * (v-1) * ((N.choose (j+1) : ℝ) * (j+1)) := by ring
      _ = _ := by rw [hc]; simp only [mul_assoc]
  have left (j : ℕ) (hj : j ≤ D) : f j ≤ f D := by
    induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      refine le_trans ?_ ih
      apply (mul_le_mul_iff_left₀ (show 0 < ((i:ℝ)+1)*(v-1) by positivity)).mp
      rw [recu i (hi.trans_le hDN)]
      apply mul_le_mul_of_nonneg_left _ (fnn _)
      have h : (i:ℝ)+1 ≤ D := by exact_mod_cast hi
      linarith only [hu, mul_le_mul_of_nonneg_left h hv0.le]
  have right (j : ℕ) (hj : D ≤ j) (hjN : j ≤ N) : f j ≤ f D := by
    induction hj with
    | refl => exact le_rfl
    | @step i hi ih =>
      refine le_trans ?_ (ih (by omega))
      apply (mul_le_mul_iff_left₀ (show 0 < ((i:ℝ)+1)*(v-1) by positivity)).mp
      rw [recu i (by omega)]
      apply mul_le_mul_of_nonneg_left _ (fnn _)
      have h : (D:ℝ) ≤ i := by exact_mod_cast hi
      linarith only [hl, hv, mul_le_mul_of_nonneg_left h hv0.le]
  calc
    v ^ N = (1 + (v-1))^N := by rw [add_sub_cancel]
    _ = ∑ j ∈ range (N+1), f j := by rw [add_pow]; simp only [one_pow, one_mul, f]
    _ ≤ ∑ _j ∈ range (N+1), f D := by
      apply sum_le_sum
      intro j hj
      rcases le_total j D with h|h
      · exact left _ h
      · exact right _ h (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem exists_entropic_menu {v ℓ : ℝ} (hv : 1 < v) (hG : ℓ < G v) :
    ∃ s d : ℕ, 2 ≤ d ∧ d ≤ s ∧ (s : ℝ) < v*d ∧
      ℓ*d < log ((s-2).choose (d-2) : ℝ) := by
  have hv0 := lt_trans zero_lt_one hv
  have hv1 : 0 < v-1 := sub_pos.mpr hv
  let η := (G v - ℓ)/2
  have hη : 0 < η := by dsimp [η]; linarith only [hG]
  let E := log v - log (v-1)
  have hE : 0 < E := sub_pos.mpr (log_lt_log hv1 (by linarith))
  obtain ⟨D,hD⟩ := exists_nat_gt (max 0 ((E + log (v+1) + 2*ℓ - log η)/η))
  obtain ⟨hD0,hD'⟩ := max_lt_iff.mp hD
  have hD1 : (1 : ℝ) ≤ D := by
    have : 0 < D := by exact_mod_cast hD0
    exact_mod_cast this
  have hbig := (div_lt_iff₀ hη).mp hD'
  let N := ⌊v*D⌋₊
  have hl : (N : ℝ) ≤ v*D := Nat.floor_le (by positivity)
  have hu : v*D < (N : ℝ)+1 := Nat.lt_floor_add_one _
  have hDN : D ≤ N := Nat.le_floor (le_mul_of_one_le_left hD0.le hv.le)
  have hch : (0 : ℝ) < N.choose D := by exact_mod_cast Nat.choose_pos hDN
  have hb := log_le_log (by positivity) (weight_bound hv hDN hl hu)
  rw [log_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) hch.ne', log_pow, Nat.cast_sub hDN] at hb
  have hr : (D : ℝ)*G v ≤ N*log v - ((N : ℝ)-D)*log (v-1) + E := by
    have hmul := mul_le_mul_of_nonneg_right hu.le hE.le
    dsimp [G,E] at hmul ⊢
    linarith only [hmul]
  have hn : log ((N : ℝ)+1) ≤ log (v+1) + log D := by
    rw [← log_mul (by positivity) hD0.ne']
    apply log_le_log (by positivity)
    linarith only [hl, hD1]
  have hd := log_le_sub_one_of_pos (mul_pos hD0 hη)
  rw [log_mul hD0.ne' hη.ne'] at hd
  have hdG : (D : ℝ) * G v = D*ℓ + 2*(D*η) := by dsimp [η]; ring
  refine ⟨N+2,D+2, by omega, by omega, ?_, ?_⟩
  · push_cast
    linarith only [hl, hv]
  · rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    push_cast
    linarith only [hr, hb, hn, hd, hdG, hbig]

end Extreme.Sharp
