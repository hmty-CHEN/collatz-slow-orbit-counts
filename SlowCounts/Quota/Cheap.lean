import ExtremeStopping.Quota.Cheap
import SlowCounts.Quota.Rate

/-!
Adapted from AxelHu's `ExtremeStopping/Quota/Cheap.lean` (MIT license),
with the quota `2 ^ ⌈n / B⌉` replaced by a quota of arbitrary real rate `B`.
-/

namespace Extreme.Sharp
open Finset
open scoped Classical
noncomputable section

theorem cheapLot_quota {C : ℕ} {B : ℝ} (hC : 11 ≤ C) (hB : Good B) (n x : ℕ) :
    quota B n ≤ (cheapLot C n x).card :=
  (quota_le_pow hB n).trans (cheapLot_card hC n x)

private def trimChoice (A : Lot) (q : ℕ) : Lot :=
  if h : 0 < q ∧ q ≤ A.card then
    (best_mean A (fun w => (clk w : ℝ)) h.1 h.2).choose
  else ∅

def bestLot (C : ℕ) (B : ℝ) (n x : ℕ) : Lot := trimChoice (cheapLot C n x) (quota B n)

private theorem bestLot_spec {C : ℕ} {B : ℝ} (hC : 11 ≤ C) (hB : Good B) (n x : ℕ) :
    bestLot C B n x ⊆ cheapLot C n x ∧ (bestLot C B n x).card = quota B n ∧
    ∀ F : Lot, F ⊆ cheapLot C n x → quota B n ≤ F.card →
      (F.card : ℝ) * (∑ w ∈ bestLot C B n x, (clk w : ℝ)) ≤
        quota B n * (∑ w ∈ F, (clk w : ℝ)) := by
  have h := cheapLot_quota hC hB n x
  unfold bestLot trimChoice
  rw [dif_pos (And.intro (quota_pos B n) h)]
  exact (best_mean (cheapLot C n x) (fun w => (clk w : ℝ)) (quota_pos B n) h).choose_spec

theorem bestLot_card {C : ℕ} {B : ℝ} (hC : 11 ≤ C) (hB : Good B) (n x : ℕ) :
    (bestLot C B n x).card = quota B n :=
  (bestLot_spec hC hB n x).2.1

theorem bestLot_cheap {C n x : ℕ} {B : ℝ} {w : Word} (hC : 11 ≤ C) (hB : Good B)
    (hw : w ∈ bestLot C B n x) : Cheap C n x w :=
  mem_cheapLot.mp ((bestLot_spec hC hB n x).1 hw)

theorem bestLot_congr {n x y : ℕ} (h : x ≡ y [MOD 3^n]) (C : ℕ) (B : ℝ) :
    bestLot C B n x = bestLot C B n y := by
  rw [bestLot,bestLot,cheapLot_congr h]

def meanPrice (C : ℕ) (B : ℝ) (n x : ℕ) : ℝ :=
  (∑ w ∈ bestLot C B n x, (clk w : ℝ)) / (quota B n : ℝ)

theorem meanPrice_nonneg (C : ℕ) (B : ℝ) (n x : ℕ) : 0 ≤ meanPrice C B n x :=
  div_nonneg (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (quota_pos_real B n).le

theorem meanPrice_mul (C : ℕ) (B : ℝ) (n x : ℕ) :
    meanPrice C B n x * (quota B n : ℝ) = ∑ w ∈ bestLot C B n x, (clk w : ℝ) :=
  div_mul_cancel₀ _ (quota_pos_real B n).ne'

theorem quota_mul_meanPrice (C : ℕ) (B : ℝ) (n x : ℕ) :
    (quota B n : ℝ) * meanPrice C B n x = ∑ w ∈ bestLot C B n x, (clk w : ℝ) := by
  rw [mul_comm, meanPrice_mul]

theorem meanPrice_le {C : ℕ} {B : ℝ} (hC : 11 ≤ C) (hB : Good B) (n x : ℕ) :
    meanPrice C B n x ≤ (C : ℝ)*n := by
  apply (mul_le_mul_iff_right₀ (quota_pos_real B n)).mp
  rw [quota_mul_meanPrice]
  calc
    _ ≤ ∑ _w ∈ bestLot C B n x, (C : ℝ)*n := by
      apply sum_le_sum
      intro w hw
      exact_mod_cast (bestLot_cheap hC hB hw).2.1
    _ = _ := by rw [sum_const,nsmul_eq_mul,bestLot_card hC hB]

theorem meanPrice_best {C n x : ℕ} {B : ℝ} {F : Lot} (hC : 11 ≤ C) (hB : Good B)
    (hF : ∀ w ∈ F, Cheap C n x w) (hq : quota B n ≤ F.card) :
    (F.card : ℝ) * meanPrice C B n x ≤ ∑ w ∈ F, (clk w : ℝ) := by
  apply (mul_le_mul_iff_right₀ (quota_pos_real B n)).mp
  rw [mul_left_comm,quota_mul_meanPrice]
  exact (bestLot_spec hC hB n x).2.2 F (fun w hw => mem_cheapLot.mpr (hF w hw)) hq

theorem meanPrice_congr {n x y : ℕ} (h : x ≡ y [MOD 3^n]) (C : ℕ) (B : ℝ) :
    meanPrice C B n x = meanPrice C B n y := by
  rw [meanPrice,meanPrice,bestLot_congr h]

end
end Extreme.Sharp
