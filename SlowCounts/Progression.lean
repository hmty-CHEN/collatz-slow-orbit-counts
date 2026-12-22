import SlowCounts.Target

/-!
# Slow orbits in arithmetic progressions, with an arbitrary target

AxelHu's `Classes.entrance` reaches every residue class modulo `q` from every
number prime to three, in a time that depends on `q` only. Applied to the
full-rate supply it costs a bounded factor in size, hence nothing in the exponent.
-/

namespace Extreme.Sharp
open Real Filter Finset Topology

/-- Clocks near the ray `n = v m` in the size window of `X / a`. The real
number `D` is a reserve for a bounded entrance path. -/
private def InWindow (v r ε c α A D X : ℝ) (a m n : ℕ) : Prop :=
  D ≤ m ∧ D ≤ n ∧ |(n:ℝ)-v*m| + D ≤ ε*m ∧ α*log X + D ≤ r*m ∧
    c*(log A + log X) < n ∧
    log X + log A/4 < n*log 2 - m*log 3 + log a ∧
    n*log 2 - m*log 3 + log a ≤ log X + log A/2

private theorem eventually_inWindow {v r ε c α A : ℝ} (hv : 0 < v) (hvd : log 3 < v*log 2)
    (hr : 0 < r) (hε : 0 < ε) (hc : c < v/(v*log 2-log 3))
    (hα : α*(v*log 2-log 3) < r) (hA : 1 < A) (a : ℕ) {h : ℕ} (hh : 0 < h) (D : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ e : ℕ, ∃ m n : ℕ, n ≡ e [MOD h] ∧ InWindow v r ε c α A D X a m n := by
  let g := v*log 2 - log 3
  have hg : 0 < g := sub_pos.mpr hvd
  obtain ⟨L,hL,hs⟩ := Classes.clock_lattice (log_pos hA) hh
  have hgap : 0 < v - c*g := sub_pos.mpr ((lt_div_iff₀ hg).mp hc)
  let t := fun X : ℝ => (log X - log a)/g
  have ht : Tendsto t atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_log_atTop).atTop_div_const hg
  have big {k : ℝ} (hk : 0 < k) (C : ℝ) : ∀ᶠ X in atTop, C ≤ t X*k :=
    (ht.atTop_mul_const hk).eventually (eventually_ge_atTop C)
  filter_upwards [big one_pos (L+|D|), big hv (L+|D|), big hε ((1+v)*L+ε*L+D),
    big (sub_pos.mpr hα) (r*L+D+α*log a), big hgap (L+c*(log A+log a)+1)]
    with X h1 h2 h3 h4 h5
  intro e
  have hX : g*t X = log X - log a := mul_div_cancel₀ _ hg.ne'
  obtain ⟨m,n,hm,hn,he,hlo,hhi⟩ := hs (t X) (v*t X) e
  rw [show v*t X*log 2-t X*log 3 = g*t X by ring,hX] at hlo hhi
  rw [abs_le] at hm hn
  have hD := le_abs_self D
  have hD0 := abs_nonneg D
  have hm0 : 0 ≤ (m:ℝ) := by linarith only [h1,hm.1,hD0]
  have hn0 : 0 ≤ (n:ℝ) := by linarith only [h2,hn.1,hD0]
  lift m to ℕ using by exact_mod_cast hm0
  lift n to ℕ using by exact_mod_cast hn0
  rw [Int.cast_natCast] at hm hn hlo hhi
  rw [Int.cast_natCast] at hlo hhi
  refine ⟨m,n,Int.natCast_modEq_iff.mp he,by linarith only [h1,hm.1,hD],
    by linarith only [h2,hn.1,hD],?_,?_,?_,by linarith only [hlo],by linarith only [hhi]⟩
  · have h6 : |(n:ℝ)-v*m| ≤ (1+v)*L := by
      rw [abs_le]
      constructor
      · linarith only [hn.1,mul_le_mul_of_nonneg_left hm.2 hv.le]
      · linarith only [hn.2,mul_le_mul_of_nonneg_left hm.1 hv.le]
    linarith only [h3,h6,mul_le_mul_of_nonneg_left hm.1 hε.le]
  · have h7 : α*(g*t X) = α*(log X - log a) := by rw [hX]
    linarith only [h4,h7,mul_le_mul_of_nonneg_left hm.1 hr.le]
  · have h8 : c*(g*t X) = c*(log X - log a) := by rw [hX]
    linarith only [h5,h8,hn.1]

/-- `Classes.place` for a target `a`. -/
private theorem place_to {x y a m n k d : ℕ} {A X : ℝ} (hA : 1 < A) (hX : 0 < X)
    (hm : d ≤ m) (hn : k ≤ n) (ha : 0 < a)
    (hx : 0 < x) (hu : 3^d*x ≤ 2^k*y) (hl : 2^k*y ≤ 3^d*x+3^d*2^k)
    (hy : exp (-(log A/8)) * (2^(n-k)*a) ≤ (y:ℝ)*3^(m-d))
    (hy' : (y:ℝ)*3^(m-d) ≤ 2^(n-k)*a)
    (h1 : log X+log A/4 < n*log 2-m*log 3+log a)
    (h2 : n*log 2-m*log 3+log a ≤ log X+log A/2)
    (h3 : (2:ℝ)^k ≤ X*(exp (log A/8)-1)) :
    X ≤ x ∧ (x:ℝ) < A*X := by
  have hx' : 0 < (x:ℝ) := by positivity
  have ha' : 0 < (a:ℝ) := by positivity
  have hp : 0 < A := by linarith only [hA]
  have hh : (3:ℝ)^d*x ≤ 2^k*y := by exact_mod_cast hu
  have hh' : (2:ℝ)^k*y ≤ 3^d*x+3^d*2^k := by exact_mod_cast hl
  have lo : exp (-(log A/8)) * (2^n*a) ≤ ((x:ℝ)+2^k)*3^m := by
    rw [← Nat.sub_add_cancel hn,← Nat.sub_add_cancel hm,pow_add,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hy (by positivity : (0:ℝ) ≤ 2^k),
      mul_le_mul_of_nonneg_right hh' (by positivity : (0:ℝ) ≤ 3^(m-d))]
  have up : (x:ℝ)*3^m ≤ 2^n*a := by
    rw [← Nat.sub_add_cancel hn,← Nat.sub_add_cancel hm,pow_add,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hy' (by positivity : (0:ℝ) ≤ 2^k),
      mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 3^(m-d))]
  have lo' := log_le_log (by positivity) lo
  have up' := log_le_log (by positivity) up
  rw [log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) ha'.ne',log_pow,
    log_mul (by positivity) (by positivity),log_pow] at lo'
  rw [log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) ha'.ne',log_pow] at up'
  constructor
  · have hs : X*exp (log A/8) ≤ x+(2:ℝ)^k := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_exp]
      linarith only [lo',h1]
    linarith only [hs,h3]
  · apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul hp.ne' hX.ne']
    linarith only [up',h2,log_pos hA]

/-- At least `X ^ α` numbers `b ≡ s (mod q)` in `[X, A X)` first visit `a` at the
exact time `n`. -/
def HitsTo (a : ℕ) (α A X : ℝ) (q s n : ℕ) : Prop :=
  ∃ t : Finset ℕ, X^α ≤ (t.card : ℝ) ∧ ∀ b ∈ t,
    X ≤ (b:ℝ) ∧ (b:ℝ) < A*X ∧ b ≡ s [MOD q] ∧ First b a n

/-- Adapted from AxelHu's `Classes.transfer_one`. -/
private theorem SuppliesTo.class {a : ℕ} (ha : 0 < a) {v r : ℝ} (hv : 0 < v)
    (hs : SuppliesTo a v r) : ∃ ε : ℝ, 0 < ε ∧ ∀ (c α : ℝ) {A : ℝ}, 1 < A →
      ∀ {q : ℕ}, 0 < q → ∀ s : ℕ, ∀ᶠ D : ℝ in atTop, ∀ᶠ X : ℝ in atTop, ∀ m n : ℕ,
        InWindow v r ε c α A D X a m n → HitsTo a α A X q s n := by
  obtain ⟨ε,hε,hs⟩ := hs
  refine ⟨ε,hε,fun c α A hA q hq s => ?_⟩
  obtain ⟨k,hk⟩ := Classes.entrance hq
  obtain ⟨d,hd⟩ := hk s
  have hA' := log_pos hA
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (hs (1-exp (-(log A/8))) (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [hA']))))
  filter_upwards [eventually_ge_atTop ((M:ℝ)+d), eventually_ge_atTop (k:ℝ),
    eventually_ge_atTop (k+v*d+ε*d), eventually_ge_atTop (r*d)] with D h1 h2 h3 h4
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_id.atTop_mul_const (sub_pos.mpr (one_lt_exp_iff.mpr
      (by positivity : 0 < log A/8)))).eventually (eventually_ge_atTop ((2:ℝ)^k))] with X hX hbuf
  rintro m n ⟨g1,g2,g3,g4,-,g5,g6⟩
  have hm' : M+d ≤ m := by exact_mod_cast h1.trans g1
  have hk' : k ≤ n := by exact_mod_cast h2.trans g2
  have hdm : d ≤ m := by omega
  obtain ⟨F,hF,hb⟩ := hM (m-d) (by omega) (n-k) (by
    rw [Nat.cast_sub hdm,Nat.cast_sub hk']
    have e : (n:ℝ)-k-v*(m-d) = ((n:ℝ)-v*m)+(v*d-k) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h5 : |v*(d:ℝ)-k| ≤ v*d+k := by
      rw [abs_le]
      constructor <;> linarith only [mul_nonneg hv.le (Nat.cast_nonneg (α:=ℝ) d),
        Nat.cast_nonneg (α:=ℝ) k]
    linarith only [g3,h3,h5])
  have prep : ∀ b : F, ∃ x : ℕ, T^[k] x = b.val ∧
      X ≤ (x:ℝ) ∧ (x:ℝ) < A*X ∧ x ≡ s [MOD q] ∧ First x a n := by
    intro b
    obtain ⟨h3,hf,hl,hu⟩ := hb b.val b.property
    obtain ⟨x,hx,hxs,he,hh,hh'⟩ := hd b.val h3
    rw [sub_sub_cancel] at hl
    obtain ⟨lx,ux⟩ := place_to hA hX hdm hk' ha hx hh hh' hl hu g5 g6 hbuf
    exact ⟨x,he,lx,ux,hxs,Nat.sub_add_cancel hk' ▸ (hf.extend he).1⟩
  choose f hf using prep
  have hi : Function.Injective f := fun x y e =>
    Subtype.ext ((hf x).1.symm.trans ((congrArg (T^[k]) e).trans (hf y).1))
  refine ⟨univ.image f,?_,fun x hx => ?_⟩
  · rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe,rpow_def_of_pos hX]
    refine le_trans (exp_le_exp.mpr ?_) hF
    rw [Nat.cast_sub hdm]
    linarith only [g4,h4]
  · obtain ⟨b,-,rfl⟩ := mem_image.mp hx
    exact (hf b).2

/-- A supply of rate `r` at slope `v` gives every exponent below
`r / (v log 2 - log 3)`, at one time common to all residue classes. -/
theorem SuppliesTo.every_class {a : ℕ} (ha : 0 < a) {v r c α : ℝ} (hv : 0 < v)
    (hvd : log 3 < v*log 2) (hs : SuppliesTo a v r) (hr : 0 < r)
    (hc : c < v/(v*log 2-log 3)) (hα : α*(v*log 2-log 3) < r) :
    ∀ A : ℝ, 1 < A → ∀ q h : ℕ, 0 < q → 0 < h → ∀ᶠ X : ℝ in atTop, ∀ e : ℕ,
      ∃ n : ℕ, n ≡ e [MOD h] ∧ c*(log A + log X) < n ∧ ∀ s, HitsTo a α A X q s n := by
  intro A hA q h hq hh
  obtain ⟨ε,hε,H⟩ := hs.class ha hv
  obtain ⟨D,hD⟩ := (eventually_all.mpr fun i : Fin q => H c α hA hq i.val).exists
  filter_upwards [eventually_all.mpr hD,
    eventually_inWindow hv hvd hr hε hc hα hA a hh D] with X hX hg e
  obtain ⟨m,n,he,hg⟩ := hg e
  refine ⟨n,he,hg.2.2.2.2.1,fun s => ?_⟩
  obtain ⟨t,ht,hb⟩ := hX ⟨s%q,Nat.mod_lt _ hq⟩ m n hg
  exact ⟨t,ht,fun b hbt => ⟨(hb b hbt).1,(hb b hbt).2.1,
    (hb b hbt).2.2.1.trans (Nat.mod_modEq _ _),(hb b hbt).2.2.2⟩⟩

/-- The supply behind an exponent below `exponent c`. The choice of the gap is that
in the proofs of `count_of_gap` and `slow_orbit_count`. -/
theorem exists_supply {a : ℕ} (ha : ¬ 3 ∣ a) {u : ℝ} (hu : 1 < u) (he : G u = log 3)
    {c α : ℝ} (hμ : 2/log (4/3) ≤ c) (hΓ : c < u/(u*log 2-log 3)) (hα : α < exponent c) :
    0 < c ∧ ∃ v r : ℝ, 0 < v ∧ log 3 < v*log 2 ∧ SuppliesTo a v r ∧ 0 < r ∧
      c < v/(v*log 2-log 3) ∧ α*(v*log 2-log 3) < r := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have h23 : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
  have h43 : log (4/3) = 2*log 2-log 3 := by
    rw [log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  have hg : 0 < log (4/3) := log_pos (by norm_num)
  have hc0 : 0 < c := (div_pos two_pos hg).trans_le hμ
  have hμ' : 2 ≤ c*(2*log 2-log 3) := h43 ▸ (div_le_iff₀ hg).mp hμ
  have hk : 0 < c*log 2-1 := by linarith only [hμ', mul_pos hc0 h3]
  have hΓ' : c*(u*log 2-log 3) < u := (lt_div_iff₀ (sub_pos.mpr (critical_drift hu he))).mp hΓ
  let w := c*log 3/(c*log 2-1)
  have hw : w*(c*log 2-1) = c*log 3 := div_mul_cancel₀ _ hk.ne'
  have hw2 : w ≤ 2 := (div_le_iff₀ hk).mpr (by linarith only [hμ'])
  have huw : u < w := (lt_div_iff₀ hk).mpr (by linarith only [hΓ'])
  have hw1 : 1 < w := hu.trans huw
  have hw0 : 0 < w := zero_lt_one.trans hw1
  have hinv : (log 2-1/c)/log 3 = 1/w := by
    rw [div_eq_div_iff h3.ne' hw0.ne']
    field_simp
    linarith only [hw]
  have hcw : c*(w*log 2-log 3) = w := by linarith only [hw]
  have hexp : c*(G w-log 3-α*(w*log 2-log 3)) = w*(exponent c-α) := by
    rw [exponent, hinv, G_eq_entropy hw1]
    linear_combination (-α+1)*hcw
  have hpos : 0 < G w-log 3-α*(w*log 2-log 3) :=
    (mul_pos_iff_of_pos_left hc0).mp (hexp ▸ mul_pos hw0 (sub_pos.mpr hα))
  have hcont : Continuous (fun x : ℝ => G x-log 3-α*(x*log 2-log 3)) :=
    (continuous_G.sub continuous_const).sub
      (continuous_const.mul ((continuous_id'.mul continuous_const).sub continuous_const))
  have hnear : ∀ᶠ x : ℝ in 𝓝[<] w, 0 < G x-log 3-α*(x*log 2-log 3) :=
    nhdsWithin_le_nhds (hcont.continuousAt.eventually (lt_mem_nhds hpos))
  have hlow : ∀ᶠ x : ℝ in 𝓝[<] w, u < x := nhdsWithin_le_nhds (lt_mem_nhds huw)
  have hup : ∀ᶠ x : ℝ in 𝓝[<] w, x < w := self_mem_nhdsWithin
  obtain ⟨v,hvα,hvu,hvw⟩ := (hnear.and (hlow.and hup)).exists
  have hv := hu.trans hvu
  have hv0 := zero_lt_one.trans hv
  have hG : log 3 < G v := he ▸ strictMonoOn_G hu hv hvu
  have hvd : log 3 < v*log 2 := hG.trans_le (G_le hv)
  -- a rate below `G v - log 3`, realized at a slightly smaller gap
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt (sub_pos.mpr hG)
    (show α*(v*log 2-log 3) < G v-log 3 by linarith only [hvα]))
  obtain ⟨hr0,hrα⟩ := max_lt_iff.mp hr
  obtain ⟨ρ,hrρ,hρ⟩ := exists_between hr'
  obtain ⟨r₁,hρr,hr₁⟩ := exists_between hρ
  have hnear : ∀ᶠ x : ℝ in 𝓝[<] v, r₁+log 3 < G x :=
    nhdsWithin_le_nhds (continuous_G.continuousAt.eventually
      (lt_mem_nhds (by linarith only [hr₁])))
  have hlow : ∀ᶠ x : ℝ in 𝓝[<] v, 1 < x := nhdsWithin_le_nhds (lt_mem_nhds hv)
  have hup : ∀ᶠ x : ℝ in 𝓝[<] v, x < v := self_mem_nhdsWithin
  obtain ⟨x,hxG,hx1,hxv⟩ := (hnear.and (hlow.and hup)).exists
  have hr₁2 : r₁ < log 2 := by
    have hm := strictMonoOn_G.monotoneOn (Set.mem_Ioi.mpr hv)
      (Set.mem_Ioi.mpr (by norm_num : (1:ℝ) < 2)) (hvw.le.trans hw2)
    rw [G_two] at hm
    linarith only [hm,hr₁,h23]
  obtain ⟨K,B,H,hW,hB,hd,hH,hK⟩ := wide_of_reserve (zero_lt_one.trans hx1) hxv hvd
    (hr0.trans hrρ) hρr (uniform_reserve hx1 (hr0.trans (hrρ.trans hρr)) hr₁2 hxG)
  refine ⟨hc0,v,r,hv0,hvd,hW.supplies_to hB hd hH hr0 hrρ hK ha,hr0,?_,hrα⟩
  rw [lt_div_iff₀ (sub_pos.mpr hvd)]
  linarith only [hw, mul_lt_mul_of_pos_right hvw hk]

/-- **Slow orbits in every residue class, for every target prime to three.** Let
`u > 1` solve `G u = log 3`, `2 / log (4/3) ≤ c < u / (u log 2 - log 3)` and
`α < exponent c`. For `X` large there is a time `n`, in any prescribed residue class
modulo `h`, such that every residue class modulo `q` contains at least `X ^ α`
numbers `b` of `[X, A X)` that first visit `a` at time `n > c log b`. -/
theorem slow_orbit_count_class {a : ℕ} (ha : ¬ 3 ∣ a) {u : ℝ} (hu : 1 < u) (he : G u = log 3)
    {c α : ℝ} (hμ : 2/log (4/3) ≤ c) (hΓ : c < u/(u*log 2-log 3)) (hα : α < exponent c) :
    ∀ A : ℝ, 1 < A → ∀ q h : ℕ, 0 < q → 0 < h → ∀ᶠ X : ℝ in atTop, ∀ e : ℕ,
      ∃ n : ℕ, n ≡ e [MOD h] ∧ ∀ s : ℕ, ∃ t : Finset ℕ, X^α ≤ (t.card : ℝ) ∧ ∀ b ∈ t,
        X ≤ (b:ℝ) ∧ (b:ℝ) < A*X ∧ b ≡ s [MOD q] ∧ First b a n ∧ c*log (b:ℝ) < n := by
  intro A hA q h hq hh
  obtain ⟨hc,v,r,hv,hvd,hs,hr,hcv,hαr⟩ := exists_supply ha hu he hμ hΓ hα
  filter_upwards [hs.every_class (by omega) hv hvd hr hcv hαr A hA q h hq hh,
    eventually_gt_atTop (0:ℝ)] with X hX hX0 e
  obtain ⟨n,hn,hcn,H⟩ := hX e
  refine ⟨n,hn,fun s => ?_⟩
  obtain ⟨t,ht,hb⟩ := H s
  refine ⟨t,ht,fun b hbt => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := hb b hbt
  refine ⟨h1,h2,h3,h4,(mul_le_mul_of_nonneg_left ?_ hc.le).trans_lt hcn⟩
  rw [← log_mul (by positivity) hX0.ne']
  exact log_le_log (hX0.trans_le h1) h2.le

/-- `slow_orbit_count` for an arbitrary target prime to three and for starts in a
residue class that contains a number prime to six. The theorem
`slow_orbit_count` is the case `a = q = 1`. -/
theorem slow_orbit_count_unit_class {a : ℕ} (ha : ¬ 3 ∣ a) {u : ℝ} (hu : 1 < u)
    (he : G u = log 3) {c α : ℝ} (hμ : 2/log (4/3) ≤ c) (hΓ : c < u/(u*log 2-log 3))
    (hα : α < exponent c) {q s : ℕ} (hq : 0 < q)
    (hs : ∃ b₀, b₀ ≡ s [MOD q] ∧ Nat.Coprime b₀ 6) :
    ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ,
      X^α ≤ (t.card : ℝ) ∧ ∀ b ∈ t, X ≤ (b:ℝ) ∧ (b:ℝ) < A*X ∧ b ≡ s [MOD q] ∧
        Odd b ∧ ¬ 3 ∣ b ∧ ∃ n : ℕ, First b a n ∧ c*log (b:ℝ) < n := by
  intro A hA
  obtain ⟨b₀,hb₀,h6⟩ := hs
  filter_upwards [slow_orbit_count_class ha hu he hμ hΓ hα A hA (q*6) 1 (by omega) one_pos]
    with X hX
  obtain ⟨n,-,H⟩ := hX 0
  obtain ⟨t,ht,hb⟩ := H b₀
  refine ⟨t,ht,fun b hbt => ?_⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := hb b hbt
  have hc6 : Nat.Coprime b 6 := (h3.of_mul_left q).gcd_eq.trans h6
  exact ⟨h1,h2,(h3.of_mul_right 6).trans hb₀,
    Nat.coprime_two_right.mp (hc6.coprime_dvd_right (by decide)),
    Nat.prime_three.coprime_iff_not_dvd.mp (hc6.coprime_dvd_right (by decide : 3 ∣ 6)).symm,
    n,h4,h5⟩

end Extreme.Sharp
