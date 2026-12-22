import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A submultiplicative quota at every real rate

`quota r n = ⌈exp (r n)⌉`. For `0 < r ≤ log 2` it is submultiplicative and
never exceeds `2 ^ n`, the number of words available at every target.
AxelHu's development uses `2 ^ ⌈n / B⌉`, whose rates `log 2 / B` are discrete;
a free real rate is what allows the entropy-optimal count.
-/
namespace Extreme.Sharp
open Real

/-- The admissible range of exponential rates. -/
def Good (r : ℝ) : Prop := 0 < r ∧ r ≤ log 2

noncomputable def quota (r : ℝ) (n : ℕ) : ℕ := ⌈exp (r * n)⌉₊

theorem quota_pos (r : ℝ) (n : ℕ) : 0 < quota r n := Nat.ceil_pos.mpr (exp_pos _)

theorem quota_pos_real (r : ℝ) (n : ℕ) : (0 : ℝ) < quota r n := by
  exact_mod_cast quota_pos r n

theorem le_quota (r : ℝ) (n : ℕ) : exp (r * n) ≤ quota r n := Nat.le_ceil _

theorem quota_add {r : ℝ} (_ : Good r) (l n : ℕ) :
    quota r (l + n) ≤ quota r l * quota r n := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add, mul_add, exp_add, Nat.cast_mul]
  exact mul_le_mul (le_quota r l) (le_quota r n) (exp_pos _).le (Nat.cast_nonneg _)

theorem quota_le_pow {r : ℝ} (h : Good r) (n : ℕ) : quota r n ≤ 2 ^ n := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_ofNat, ← exp_log (by positivity : (0 : ℝ) < 2 ^ n), log_pow, mul_comm]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _))

theorem quota_log {r : ℝ} (h : Good r) (n : ℕ) :
    r * n ≤ log (quota r n) ∧ log (quota r n) ≤ r * n + log 2 := by
  have hq := quota_pos_real r n
  refine ⟨(le_log_iff_exp_le hq).mpr (le_quota r n), ?_⟩
  have h1 : (1 : ℝ) ≤ exp (r * n) :=
    one_le_exp (mul_nonneg h.1.le (Nat.cast_nonneg _))
  have hc := Nat.ceil_lt_add_one (exp_pos (r * n)).le
  change (quota r n : ℝ) < _ at hc
  rw [← log_exp (r * n), ← log_mul (exp_pos _).ne' (by norm_num)]
  exact log_le_log hq (by linarith)

end Extreme.Sharp
