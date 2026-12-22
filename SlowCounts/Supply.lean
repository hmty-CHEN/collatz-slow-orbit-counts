import ExtremeStopping.Intervals.Supply
import SlowCounts.Branch

/-!
# Supply of starts at an exact time, without losing the exponential rate
-/

namespace Extreme.Sharp
open Real Filter

private theorem buffer_le {p m B r : ℕ} (hm : 1 ≤ m) (hp : p ≤ m) (hr : r < B) :
    1+3*(p*3^B+3^(r+2)) ≤ (1+3*(3^B+3^(B+2)))*m := by
  have h1 := Nat.mul_le_mul_right (3^B) hp
  have h2 := Nat.pow_le_pow_right (by decide : 0<3) (show r+2 ≤ B+2 by omega)
  have h3 := Nat.mul_le_mul_left (3^(B+2)) hm
  nlinarith only [h1,h2,h3,hm]

private theorem eventually_buffer {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (B : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ p r : ℕ, p ≤ m → r < B →
      1+3*(p*3^B+3^(r+2)) < 2^⌊ε*m⌋₊ ∧
      (1+3*((p:ℝ)*3^B+3^(r+2))) ≤ η*2^⌊ε*m⌋₊ := by
  let C : ℕ := 1+3*(3^B+3^(B+2))
  let D := min η 1
  have hD : 0 < D := lt_min hη zero_lt_one
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hl' := eventually_linear_exp (mul_pos hε hl)
    (by dsimp [C]; positivity : 0 < (C:ℝ)*2 / D)
  filter_upwards [hl', eventually_ge_atTop 1] with m h0 hm
  intro p r hp hr
  let s := ⌊ε*m⌋₊
  have ht : ((C:ℝ)*2 / D)*m < (2:ℝ)^(s+1) := by
    refine h0.trans_le ?_
    rw [← exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul, exp_le_exp, log_exp]
    rw [Nat.cast_add, Nat.cast_one]
    have he : ε*m < (s:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [mul_le_mul_of_nonneg_right he.le hl.le]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hD,pow_succ] at ht
  have hbuf : 1+3*((p:ℝ)*3^B+3^(r+2)) ≤ (C:ℝ)*m := by
    exact_mod_cast buffer_le hm hp hr
  have hfin : 1+3*((p:ℝ)*3^B+3^(r+2)) < D*2^s := by linarith only [ht,hbuf]
  constructor
  · have h := hfin.trans_le
      (mul_le_mul_of_nonneg_right (min_le_right η 1) (by positivity : (0:ℝ) ≤ 2^s))
    rw [one_mul] at h
    exact_mod_cast h
  · exact hfin.le.trans (mul_le_mul_of_nonneg_right (min_le_left η 1) (by positivity))

/-- Starts `b` with exactly `m` odd steps, first hitting time `n` and size
`2 ^ n / 3 ^ m` up to the factor `1 - η`, at least `exp (r m)` of them. -/
def Supplies (v r : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
    |(n : ℝ) - v*m| ≤ ε*m →
    ∃ s : Finset ℕ, exp (r*m) ≤ (s.card : ℝ) ∧
      ∀ b ∈ s, 0 < b ∧ Odd b ∧ ¬ 3 ∣ b ∧ First b 1 n ∧
        (1 - η)*(2 : ℝ)^n ≤ (b : ℝ)*3^m ∧ (b : ℝ)*3^m ≤ (2 : ℝ)^n

theorem Wide.supplies {K B H : ℕ} {v r ρ : ℝ} (h : Wide K B H) (hB : 0 < B)
    (hd : 3^B ≤ 2^H) (hv : (H:ℝ) < v * B) (hr : 0 < r) (hrρ : r < ρ)
    (hK : exp (ρ*B) ≤ K) : Supplies v r := by
  let ε := (v-(H:ℝ)/B)/4
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hε : 0 < ε := div_pos (sub_pos.mpr ((div_lt_iff₀ hB').mpr hv)) (by norm_num)
  have hρ := hr.trans hrρ
  refine ⟨ε,hε,?_⟩
  intro η hη
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hε
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hrρ)
  filter_upwards [eventually_buffer hε hη B, eventually_ge_atTop (2*B+6),
    ht.eventually (eventually_ge_atTop (6*(B:ℝ)+19)),
    hg.eventually (eventually_ge_atTop (ρ*((B:ℝ)+3)))] with m hbuf hm hl hrate
  intro n hn
  have hn := (abs_le.mp hn).1
  let p := (m-3)/B
  let r' := (m-3)%B
  let s := ⌊ε*m⌋₊
  have hrem : r' < B := Nat.mod_lt _ hB
  have de : m = p*B+(r'+3) := by
    have t := Nat.mod_add_div (m-3) B
    rw [mul_comm] at t
    unfold p r'
    omega
  have hp₀ : p * B ≤ m := by omega
  have hp : p ≤ m := (Nat.le_mul_of_pos_right _ hB).trans hp₀
  have hp₂ : m ≤ p*B+(B+3) := by omega
  change 6*(B:ℝ)+19 ≤ m*ε at hl
  change ρ*((B:ℝ)+3) ≤ m*(ρ-r) at hrate
  have hs : 4 ≤ s := Nat.le_floor (by push_cast; nlinarith only [hl, Nat.cast_nonneg (α:=ℝ) B])
  have htime : p*H+s+6+(6*r'+13) ≤ n := by
    have he : 4*ε = v - (H:ℝ)/B := by dsimp [ε]; ring
    have hf : (s:ℝ) ≤ ε*m := Nat.floor_le (by positivity)
    have hp' : (p:ℝ) * H ≤ (H:ℝ)/B*(m:ℝ) := by
      have hm' : (p:ℝ) * B ≤ m := by exact_mod_cast hp₀
      rw [div_mul_eq_mul_div, le_div_iff₀ hB']
      linarith only [mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α:=ℝ) H)]
    have hrem' : (r' : ℝ) ≤ B := by exact_mod_cast hrem.le
    have ha : (p:ℝ)*H+s+6+(6*r'+13) ≤ n := by
      linarith only [hl, hf, hp', hrem', hn, congrArg (fun t => t*(m:ℝ)) he,
         mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) m)]
    exact_mod_cast ha
  obtain ⟨hb,hηb⟩ := hbuf p r' hp hrem
  obtain ⟨F,hF,ha⟩ := h.integer_supply hd p r' s n hs htime hb
  refine ⟨F,?_,?_⟩
  · rw [hF, Nat.cast_pow]
    calc
      exp (r*m) ≤ exp (p*(ρ*B)) := by
        apply exp_le_exp.mpr
        have hp' : (m:ℝ) ≤ (p:ℝ)*B+(B+3) := by exact_mod_cast hp₂
        linarith only [mul_le_mul_of_nonneg_left hp' hρ.le, hrate]
      _ = exp (ρ*B)^p := exp_nat_mul _ _
      _ ≤ (K:ℝ)^p := pow_le_pow_left₀ (exp_pos _).le hK p
  · intro b hx
    obtain ⟨hu,hf,hhi,hlo⟩ := ha b hx
    rw [← de] at hhi hlo
    refine ⟨hu.pos,hu.odd,hu.unit,hf,?_,?_⟩
    · have hreal : (2:ℝ)^s*2^n ≤ 2^s*(3^m*(b:ℝ)) + 2^n*(1+3*((p:ℝ)*3^B+3^(r'+2))) := by
        exact_mod_cast hlo
      apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2^s)).mp
      change 1 + 3*((p:ℝ)*3^B+3^(r'+2)) ≤ η * 2^s at hηb
      linarith only [hreal, mul_le_mul_of_nonneg_left hηb (by positivity : (0:ℝ)≤2^n)]
    · rw [mul_comm]; exact_mod_cast hhi

/-- One sufficiently long block turns a reserve of rate `r₁` at speed `w` into
branching of every smaller rate `ρ`, at a common clock of slope below `v`. -/
theorem wide_of_reserve {v w ρ r₁ : ℝ} (hw : 0 < w) (hvw : w < v)
    (hvd : log 3 < v * log 2) (hρ : 0 < ρ) (hr : ρ < r₁)
    (h : ∀ᶠ l : ℕ in atTop, ∀ x : ℕ, ∃ F : Finset Word, exp (r₁*l) ≤ (F.card:ℝ) ∧
      ∀ w' ∈ F, w'.length = l ∧ (clk w':ℝ) ≤ w*l ∧ Legal w' x) :
    ∃ K B H : ℕ, Wide K B H ∧ 0 < B ∧ 3^B ≤ 2^H ∧ (H:ℝ) < v * B ∧ exp (ρ*B) ≤ K := by
  have hlog := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨q,hq,hqv⟩ :=
    exists_between (max_lt hvw ((div_lt_iff₀ hlog).mpr hvd))
  obtain ⟨hwq,hd⟩ := max_lt_iff.mp hq
  have hq0 := hw.trans hwq
  have hqd := (div_lt_iff₀ hlog).mp hd
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  have hc : 0 < 4*(3*q+1)*exp (2*ρ) := by positivity
  obtain ⟨l,hL,hl,hk,hsl,hsd⟩ := (h.and ((eventually_ge_atTop (1:ℕ)).and
    ((eventually_linear_exp (sub_pos.mpr hr) hc).and
      (((t.atTop_mul_const (sub_pos.mpr hwq)).eventually (eventually_ge_atTop 15)).and
       ((t.atTop_mul_const (sub_pos.mpr hqd)).eventually
         (eventually_ge_atTop (log 2))))))).exists
  change 15 ≤ (l:ℝ)*(q-w) at hsl
  change log 2 ≤ (l:ℝ)*(q*log 2 - log 3) at hsd
  let B := l+2
  let H := ⌊q*B⌋₊
  let K := ⌈exp (ρ*B)⌉₊
  have hBl : (B:ℝ) = l+2 := by simp [B]
  have hlo : q*B < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have hhi : (H:ℝ) ≤ q*B := Nat.floor_le (by positivity)
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hB : 0 < B := by dsimp [B]; omega
  have hK : (K:ℝ) ≤ 2*exp (ρ*B) := by
    have h1 : (1:ℝ) ≤ exp (ρ*B) := one_le_exp (by positivity)
    have h2 := Nat.ceil_lt_add_one (exp_pos (ρ*B)).le
    change (K:ℝ) < _ at h2
    linarith only [h1,h2]
  refine ⟨K,B,H,wide_of_words ?_,hB,?_,
    hhi.trans_lt (mul_lt_mul_of_pos_right hqv (by positivity)),Nat.le_ceil _⟩
  · intro x
    obtain ⟨F,hF,hP⟩ := hL x
    refine ⟨F,?_,?_⟩
    · have hH : (H:ℝ)+1 ≤ (3*q+1)*l := by
        rw [hBl] at hhi
        linarith only [hhi,hl',mul_le_mul_of_nonneg_left hl' hq0.le]
      have h1 : (2:ℝ)*((H:ℝ)+1)*K ≤ F.card := by
        calc
          _ ≤ 2*((3*q+1)*l)*(2*exp (ρ*B)) := by gcongr
          _ = 4*(3*q+1)*exp (2*ρ)*l*exp (ρ*l) := by
            rw [hBl,show ρ*((l:ℝ)+2) = 2*ρ+ρ*l by ring,exp_add]; ring
          _ ≤ exp ((r₁-ρ)*l)*exp (ρ*l) := mul_le_mul_of_nonneg_right hk.le (exp_pos _).le
          _ = exp (r₁*l) := by rw [← exp_add]; congr 1; ring
          _ ≤ _ := hF
      exact_mod_cast h1
    intro w' hw'
    obtain ⟨hlw,hc',ha⟩ := hP w' hw'
    refine ⟨hlw,?_,ha⟩
    rw [hBl] at hlo
    have hh : (clk w':ℝ)+14 ≤ H := by linarith only [hc',hsl,hlo,hq0]
    exact_mod_cast hh
  · have hh : (3:ℝ)^B ≤ 2^H := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_pow,hBl]
      rw [hBl] at hlo
      linarith only [hsd,hqd,mul_lt_mul_of_pos_right hlo hlog]
    exact_mod_cast hh

end Extreme.Sharp
