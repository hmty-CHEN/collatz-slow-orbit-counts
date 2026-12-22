import ExtremeStopping.Quota.Typical
import SlowCounts.Quota.Mean

/-!
# The typical price of an entropy-rate quota

Adapted from AxelHu's `ExtremeStopping/Quota/Typical.lean` (MIT license).
There the quota has rate at most half of `log (M / 3 ^ d)` per menu. The only
use of that margin is to pay the fallback price when the repaired fibre
misses the quota, and *any* positive margin `κ` pays it after enlarging the
penalty multiplier `H`. Hence every rate `r` with `r d < log (M / 3 ^ d)` works.
-/

namespace Extreme.Sharp
open CollatzEntropyBlock Real Finset Filter Extreme.Book
open scoped Classical
noncomputable section

/-- The average price of the quota is at most `w n` at arbitrarily large `n`. -/
def Typical (C : ℕ) (r w : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N,
    (∑ x : Block n, meanPrice C r n x.val) ≤ Fintype.card (Block n) * (w*n)

variable {d M L C : ℕ} {r κ : ℝ}

theorem quota_choice (hr : Good r) {g : ℝ} (hκ : 0 < κ) (hg : r*d + 2*κ ≤ g) :
    ∃ N : ℕ, ∀ b ≥ N, log (quota r (d*b)) ≤ (g-κ)*b := by
  obtain ⟨N,hN⟩ := exists_nat_gt (log 2/κ)
  refine ⟨N,?_⟩
  intro b hb
  have h2 : log 2 ≤ κ*b := by
    rw [mul_comm κ]
    exact (div_le_iff₀ hκ).mp (hN.le.trans (by exact_mod_cast hb))
  refine (quota_log hr (d*b)).2.trans ?_
  rw [Nat.cast_mul]
  linarith only [h2, mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) b)]

theorem menu_cap (hd : 0 < d) (hC : 11 ≤ C) (hmax : L ≤ C) (hB : Good r)
    (t : Book d M L) (b x : ℕ) (h : quota r (d*b) ≤ (legalLot t b x).card) :
    meanPrice C r (d*b) x ≤ time t b := by
  have hword (w : Word) (hw : w ∈ legalLot t b x) :
      Cheap C (d*b) x w ∧ clk w = time t b := by
    obtain ⟨hf,hx⟩ := mem_meet.mp hw
    obtain ⟨hl,hs⟩ := homogeneous t b w hf
    exact ⟨⟨hl,hs.le.trans ((time_max t b).trans
      (Nat.mul_le_mul hmax (Nat.le_mul_of_pos_left _ hd))),hx⟩,hs⟩
  have hh := meanPrice_best hC hB (fun w hw => (hword w hw).1) h
  have e : (∑ w ∈ legalLot t b x, (clk w:ℝ)) =
      ∑ _w ∈ legalLot t b x, (time t b:ℝ) :=
    sum_congr rfl fun w hw => by rw [(hword w hw).2]
  rw [e,sum_const,nsmul_eq_mul] at hh
  have hpos := (quota_pos r (d*b)).trans_le h
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hpos :
    (0:ℝ) < (legalLot t b x).card)).mp hh

theorem underquota {b x : ℕ} (t : Book d M L) (hM : 0 < M)
    (hquota : log (quota r (d*b)) ≤ (log (factor d M)-κ)*b)
    (small : (legalLot t b x).card < quota r (d*b)) (hp : 0 < density t b x) :
    log (density t b x) ≤ -(κ*b) := by
  have h0 := factor_pos d hM
  have h1 : 0 < count t b x := (div_pos_iff_of_pos_right (pow_pos h0 b)).mp hp
  have hs : count t b x ≤ quota r (d*b) := by unfold count; exact_mod_cast small.le
  have hl := (log_le_log h1 hs).trans hquota
  rw [density,log_div h1.ne' (pow_pos h0 b).ne',log_pow]
  linarith only [hl]

theorem expense (hd : 0 < d) (hM : 0 < M) (hC : 11 ≤ C) (hmax : L ≤ C)
    (hB : Good r) (t : Book d M L) (b x : ℕ)
    (hquota : log (quota r (d*b)) ≤ (log (factor d M)-κ)*b)
    {z q : ℝ} (hz : 0 ≤ z) (hq : 0 ≤ q) (hpay : (C:ℝ)*d ≤ q*κ)
    (hp : 0 < density t b x) (hcap : density t b x ≤ exp z) :
    meanPrice C r (d*b) x ≤ penalty t q b x + q*z := by
  by_cases h : quota r (d*b) ≤ (legalLot t b x).card
  · refine (menu_cap hd hC hmax hB t b x h).trans ?_
    have hl := (log_le_iff_le_exp hp).mpr hcap
    unfold penalty
    linarith only [mul_le_mul_of_nonneg_left hl hq]
  · have hl := underquota t hM hquota (lt_of_not_ge h) hp
    refine (meanPrice_le hC hB (d*b) x).trans ?_
    rw [Nat.cast_mul,penalty]
    linarith only [mul_le_mul_of_nonneg_left hl hq, mul_nonneg hq hz,
      Nat.cast_nonneg (α:=ℝ) (time t b),
      mul_le_mul_of_nonneg_right hpay (Nat.cast_nonneg (α:=ℝ) b)]

theorem typical_with {s H : ℕ} (hd : 0 < d) (hM : 3^d < M)
    (hC : 11 ≤ C) (hmax : L ≤ C) (hB : Good r)
    {N₁ : ℕ} (hquota : ∀ b ≥ N₁, log (quota r (d*b)) ≤ (log (factor d M)-κ)*b)
    (hκ : 0 < κ) (hH : 0 < H) (hpay : (C:ℝ)*d ≤ H*κ)
    (A : Batch d M L) (op : Repairs A s H)
    {w : ℝ} (hw : (s:ℝ) < w*d) : Typical C r w := by
  have hM₀ : 0 < M := lt_trans (by positivity) hM
  let gap := (w*d-s)/2
  have hgap : 0 < gap := div_pos (sub_pos.mpr hw) (by norm_num)
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  let τ := gap / H
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨q,hq,repair⟩ := deterministic_repair (Block d) hτ
  have hq₀ := zero_lt_one.trans_le hq
  let e := gap / (H*q)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨N₂,hcap⟩ := flat hd hM.le L he
  have hpay' : (C:ℝ)*d ≤ (H*q)*κ := hpay.trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hHr.le hq) hκ.le)
  intro N
  let b := N + N₁ + N₂
  have hnb : N ≤ b := by unfold b; omega
  have hb₁ : N₁ ≤ b := by unfold b; omega
  have hb₂ : N₂ ≤ b := by unfold b; omega
  refine ⟨d*b,hnb.trans (Nat.le_mul_of_pos_left _ hd),?_⟩
  obtain ⟨T,hpos,hsum⟩ := accrue hM₀ op hq₀.le repair b
  refine (sum_le_sum (s:=univ) (fun x _ => expense hd hM₀ hC hmax hB (T x) b x.val
    (hquota b hb₁) (by positivity : 0 ≤ e*b) (by positivity : 0 ≤ H*q) hpay'
    (hpos x) (hcap b hb₂ _ _))).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
  have eq₁ : H*τ = gap := mul_div_cancel₀ _ hHr.ne'
  have eq₂ : (H*q)*(e*b) = gap*b := by
    rw [← mul_assoc,show H*q*e=gap from mul_div_cancel₀ _ (mul_pos hHr hq₀).ne']
  rw [eq₁] at hsum
  rw [eq₂]
  dsimp [gap] at hsum ⊢
  linarith only [hsum]

/-- For every rate below the full entropy surplus of the menu, one cap works
for every target average strictly larger than the base clock per trit. -/
theorem typical_menu {s : ℕ} (hd : 2 ≤ d) (hs : d ≤ s)
    (hM : 3^d < (s-2).choose (d-2)) (hr : Good r)
    (hrate : r*d < log (factor d ((s-2).choose (d-2)))) :
    ∃ C : ℕ, 11 ≤ C ∧ ∀ w : ℝ, (s:ℝ)<w*d → Typical C r w := by
  let M := (s-2).choose (d-2)
  let C := 11+(s+2*3^d)
  have hC : 11 ≤ C := by unfold C; omega
  have hmax : s+2*3^d ≤ C := by unfold C; omega
  let κ := (log (factor d M) - r*d)/2
  have hκ : 0 < κ := div_pos (sub_pos.mpr hrate) (by norm_num)
  obtain ⟨N,hq⟩ := quota_choice (d:=d) (g:=log (factor d M)) hr hκ
    (by dsimp [κ]; linarith only)
  obtain ⟨u,hu⟩ := exists_nat_gt ((C:ℝ)*d/κ)
  let H := u + 2*3^d
  have hH : 0 < H := by dsimp [H]; positivity
  have hpay : (C:ℝ)*d ≤ H*κ := by
    apply (div_le_iff₀ hκ).mp
    exact hu.le.trans (by exact_mod_cast (show u ≤ H by unfold H; omega))
  obtain ⟨A,op⟩ := repairs_of_menu hd hs (show 2*3^d ≤ H by unfold H; omega)
  exact ⟨C,hC,fun _ hw => typical_with (by omega) hM hC hmax hr hq hκ hH hpay A op hw⟩

end
end Extreme.Sharp
