import SlowCounts.Exponent
import ExtremeStopping.Classes.Clocks

/-!
# Supply of starts for an arbitrary target prime to three

The inverse construction is anchored at `u = (2 ^ q a - 1) / 3` instead of
`(2 ^ q - 1) / 3`. Early visits to `a` are excluded by choosing `u` outside the
forward orbit of `a`. This is possible for every `a` prime to three, whether or
not `a` lies on a cycle.
-/

namespace Extreme.Sharp
open Real Filter

/-- `b` first visits `a` at time `n`, and `b` is not in the forward orbit of `a`. -/
def Enters (b a n : ℕ) : Prop := First b a n ∧ ∀ j, T^[j] a ≠ b

theorem Enters.extend {x y a k n : ℕ} (h : Enters y a n) (he : T^[k] x = y) :
    Enters x a (n+k) := by
  refine ⟨⟨by rw [Function.iterate_add_apply,he,h.1.1],fun j hj e => ?_⟩,fun j e => ?_⟩
  · rcases le_total j k with hk|hk
    · apply h.2 (k-j)
      rw [← e,← Function.iterate_add_apply,Nat.sub_add_cancel hk,he]
    · apply h.1.2 (j-k) (by omega)
      rw [← he,← Function.iterate_add_apply,Nat.sub_add_cancel hk,e]
  · apply h.2 (k+j)
    rw [Function.iterate_add_apply,e,he]

/-- A target divisible by three is reached only from its doublings, so the
assumption `¬ 3 ∣ a` in the counting theorems cannot be dropped. -/
theorem eq_two_pow_mul_of_iterate {a : ℕ} (ha : 3 ∣ a) {n b : ℕ} (h : T^[n] b = a) :
    b = 2^n*a := by
  induction n generalizing b with
  | zero => simpa using h
  | succ n ih =>
    have e := ih h
    have h3 : 3 ∣ T b := e ▸ ha.mul_left _
    unfold T at h3 e
    rw [pow_succ',mul_assoc]
    split_ifs at h3 e <;> omega

private theorem run_two (a i k : ℕ) : T^[i] (2^(i+k)*a) = 2^k*a := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : T (2^(i+1+k)*a) = 2^(i+k)*a := by
      rw [show i+1+k = i+k+1 by omega,pow_succ',mul_assoc,T,if_pos (by omega),
        Nat.mul_div_cancel_left _ two_pos]
    rw [Function.iterate_succ_apply,e,ih]

/-- Some `2 ^ k a` is not in the forward orbit of `a`: if `2 a` is, then `a` is
periodic and its orbit is finite. -/
theorem exists_double_notMem {a : ℕ} (ha : 0 < a) : ∃ k, ∀ j, T^[j] a ≠ 2^k*a := by
  by_cases h : ∃ j, T^[j] a = 2*a
  · obtain ⟨j,hj⟩ := h
    have hp : Function.IsPeriodicPt T (j+1) a := by
      change T^[j+1] a = a
      rw [Function.iterate_succ_apply',hj,T,if_pos (by omega),Nat.mul_div_cancel_left _ two_pos]
    obtain ⟨M,hM⟩ := ((Finset.range (j+1)).image fun i => T^[i] a).exists_nat_subset_range
    refine ⟨M,fun i e => ?_⟩
    have h1 := Finset.mem_range.mp (hM (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.mod_lt i (Nat.succ_pos j)))))
    rw [hp.iterate_mod_apply,e] at h1
    have := Nat.lt_two_pow_self (n := M)
    nlinarith only [h1,this,ha]
  · push Not at h
    exact ⟨1,by simpa using h⟩

/-- The analogue of AxelHu's `start_high` for a target `a` prime to three. -/
theorem start_high_to {a : ℕ} (ha : ¬ 3 ∣ a) : ∃ s₀, ∀ s ≥ s₀,
    ∃ q u : ℕ, s < q ∧ q ≤ s+6 ∧ UnitOdd u ∧ 2^q*a = 3*u+1 ∧ Enters u a q := by
  have ha0 : 0 < a := by omega
  obtain ⟨k,hk⟩ := exists_double_notMem ha0
  refine ⟨k,fun s hs => ?_⟩
  have h9 : ∃ i, 0 < i ∧ i ≤ 6 ∧ (2^(s+i)*a % 9 = 4 ∨ 2^(s+i)*a % 9 = 7) := by
    have h3 : ¬ 3 ∣ 2^s*a := fun h =>
      ha ((Nat.Coprime.pow_right s (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h)
    have e (i : ℕ) : 2^(s+i)*a = 2^i*(2^s*a) := by rw [pow_add]; ring
    simp only [e]
    generalize 2^s*a = z at h3
    have hz : z%9=1 ∨ z%9=2 ∨ z%9=4 ∨ z%9=5 ∨ z%9=7 ∨ z%9=8 := by omega
    rcases hz with h|h|h|h|h|h
    · exact ⟨2,by omega,by omega,by omega⟩
    · exact ⟨1,by omega,by omega,by omega⟩
    · exact ⟨6,by omega,by omega,by omega⟩
    · exact ⟨3,by omega,by omega,by omega⟩
    · exact ⟨6,by omega,by omega,by omega⟩
    · exact ⟨1,by omega,by omega,by omega⟩
  obtain ⟨i,hi,hi6,hc⟩ := h9
  let q := s+i
  change 2^q*a % 9 = 4 ∨ 2^q*a % 9 = 7 at hc
  obtain ⟨p,hp⟩ : ∃ p, q = p+1 := ⟨q-1,by omega⟩
  have hpk : k ≤ p := by omega
  let u := 2^q*a/3
  have hu : 2^q*a = 3*u+1 := by omega
  have h2 : 2^q*a = 2*(2^p*a) := by rw [hp,pow_succ',mul_assoc]
  have hodd : u % 2 = 1 := by omega
  have hT : T u = 2^p*a := by rw [T,if_neg (by omega)]; omega
  have hout : ∀ j, T^[j] a ≠ u := fun j e => hk (p-k+(j+1)) (by
    rw [Function.iterate_add_apply,Function.iterate_succ_apply',e,hT]
    simpa only [Nat.sub_add_cancel hpk] using run_two a (p-k) k)
  refine ⟨q,u,by omega,by omega,⟨Nat.odd_iff.mpr hodd,by omega⟩,hu,⟨?_,?_⟩,hout⟩
  · rw [hp,Function.iterate_succ_apply,hT]
    simpa using run_two a p 0
  · intro j hj e
    cases j with
    | zero => exact hout 0 e.symm
    | succ j =>
      have h := run_two a j (p-j)
      rw [Nat.add_sub_of_le (by omega)] at h
      rw [Function.iterate_succ_apply,hT,h] at e
      have : 1 < 2^(p-j) := Nat.one_lt_two_pow (by omega)
      nlinarith only [e,this,ha0]

/-- `Wide.integer_supply` for a target `a` prime to three. -/
theorem Wide.integer_supply_to {K B H : ℕ} (h : Wide K B H) (hd : 3^B ≤ 2^H)
    {a : ℕ} (ha : ¬ 3 ∣ a) : ∃ s₀, ∀ p r s n : ℕ, s₀ ≤ s →
    p*H+s+6+(6*r+13) ≤ n → 1+3*(p*3^B+3^(r+2)) < 2^s →
    ∃ F : Finset ℕ, F.card = K^p ∧ ∀ b ∈ F, UnitOdd b ∧ Enters b a n ∧
      3^(p*B+(r+3))*b ≤ 2^n*a ∧
      2^s*(2^n*a) ≤ 2^s*(3^(p*B+(r+3))*b) + 2^n*a*(1+3*(p*3^B+3^(r+2))) := by
  obtain ⟨s₀,hs₀⟩ := start_high_to ha
  refine ⟨s₀,fun p r s n hs ht hbuf => ?_⟩
  obtain ⟨q,u,hq,hq',hu,he,hf⟩ := hs₀ s hs
  have ha0 : 1 ≤ a := by omega
  have hp : 2^s ≤ 2^q := Nat.pow_le_pow_right two_pos hq.le
  have hb : p*3^B+3^(r+2) < u := by
    have := hp.trans (Nat.le_mul_of_pos_right _ ha0)
    omega
  let t := n-(q+p*H)
  obtain ⟨F,hF,hg⟩ := h.fill hd hu (t := t) (by unfold t; omega) hb
  refine ⟨F,hF,fun b hx => ?_⟩
  have h1 := hg _ hx
  have hn : n = q+(p*H+t) := by unfold t; omega
  let L := p*3^B+3^(r+2)
  let U := 3^(p*B+(r+2))*b
  let V := 2^(p*H+t)
  have hm : 3^(p*B+(r+3))*b = 3*U := by
    rw [show p*B+(r+3) = p*B+(r+2)+1 by omega,pow_succ' 3,mul_assoc]
  have hN : 2^n*a = V*(3*u+1) := by rw [hn,pow_add 2 q,← he]; ring
  rw [hm,hN]
  refine ⟨h1.live,hn ▸ hf.extend h1.run,?_,?_⟩
  · have hhi : U ≤ V*u := h1.upper
    nlinarith only [hhi]
  · have hl : V*u ≤ U+V*L := h1.lower
    have hp' : 2^s*V ≤ V*(3*u+1) := by
      rw [← he,mul_comm V]
      exact Nat.mul_le_mul_right _ (hp.trans (Nat.le_mul_of_pos_right _ ha0))
    change _ ≤ _ + _*(1+3*L)
    nlinarith only [Nat.mul_le_mul_left (2^s*3) hl,Nat.mul_le_mul_right (1+3*L) hp']

/-- `Supplies` for a target `a`: at least `exp (r m)` starts `b` with first visit
to `a` at time `n` and size `2 ^ n a / 3 ^ m` up to the factor `1 - η`. -/
def SuppliesTo (a : ℕ) (v r : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
    |(n : ℝ) - v*m| ≤ ε*m →
    ∃ s : Finset ℕ, exp (r*m) ≤ (s.card : ℝ) ∧
      ∀ b ∈ s, ¬ 3 ∣ b ∧ Enters b a n ∧
        (1 - η)*((2 : ℝ)^n*a) ≤ (b : ℝ)*3^m ∧ (b : ℝ)*3^m ≤ (2 : ℝ)^n*a

open private eventually_buffer from SlowCounts.Supply

/-- The proof is that of `Wide.supplies`. -/
theorem Wide.supplies_to {K B H : ℕ} {v r ρ : ℝ} (h : Wide K B H) (hB : 0 < B)
    (hd : 3^B ≤ 2^H) (hv : (H:ℝ) < v * B) (hr : 0 < r) (hrρ : r < ρ)
    (hK : exp (ρ*B) ≤ K) {a : ℕ} (ha : ¬ 3 ∣ a) : SuppliesTo a v r := by
  obtain ⟨s₀,hsup⟩ := h.integer_supply_to hd ha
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
    ht.eventually (eventually_ge_atTop (s₀:ℝ)),
    hg.eventually (eventually_ge_atTop (ρ*((B:ℝ)+3)))] with m hbuf hm hl hl₀ hrate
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
  change (s₀:ℝ) ≤ m*ε at hl₀
  change ρ*((B:ℝ)+3) ≤ m*(ρ-r) at hrate
  have hs : s₀ ≤ s := Nat.le_floor (by rwa [mul_comm])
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
  obtain ⟨F,hF,hx⟩ := hsup p r' s n hs htime hb
  refine ⟨F,?_,fun b hb => ?_⟩
  · rw [hF, Nat.cast_pow]
    calc
      exp (r*m) ≤ exp (p*(ρ*B)) := by
        apply exp_le_exp.mpr
        have hp' : (m:ℝ) ≤ (p:ℝ)*B+(B+3) := by exact_mod_cast hp₂
        linarith only [mul_le_mul_of_nonneg_left hp' hρ.le, hrate]
      _ = exp (ρ*B)^p := exp_nat_mul _ _
      _ ≤ (K:ℝ)^p := pow_le_pow_left₀ (exp_pos _).le hK p
  · obtain ⟨hu,hf,hhi,hlo⟩ := hx b hb
    rw [← de] at hhi hlo
    refine ⟨hu.unit,hf,?_,?_⟩
    · have hreal : (2:ℝ)^s*(2^n*a) ≤
          2^s*(3^m*(b:ℝ)) + 2^n*a*(1+3*((p:ℝ)*3^B+3^(r'+2))) := by exact_mod_cast hlo
      apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2^s)).mp
      change 1 + 3*((p:ℝ)*3^B+3^(r'+2)) ≤ η * 2^s at hηb
      linarith only [hreal, mul_le_mul_of_nonneg_left hηb (by positivity : (0:ℝ)≤2^n*a)]
    · rw [mul_comm]; exact_mod_cast hhi

end Extreme.Sharp
