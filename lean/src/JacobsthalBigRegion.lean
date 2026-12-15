import JacobsthalLargeCost
import JacobsthalBlockError

open Real Filter

namespace Jacobsthal.Page

theorem big_region {speed constant pace : ℝ} (speedPos : 0 < speed) (pos : 0 < constant)
    (pacePos : 0 < pace) : ∀ᶠ width : ℕ in atTop, ∀ size : ℝ, bigCut width ≤ size →
      exp 1 ≤ size ∧ limitAt width ≤ exp (pace * √(log size)) ∧
      4 * exp (log width ^ (0.16 : ℝ)) * (constant * remainder speed size) ≤
        size * exp (-2 * log width ^ (0.06 : ℝ)) ∧
      √size ≤ size * exp (-2 * log width ^ (0.06 : ℝ)) := by
  filter_upwards [log_budget_limit.eventually_ge_atTop 1,
    power_reach (1 / pace) (by norm_num : (0.4 : ℝ) < 0.45),
    power_reach (4 / speed) (by norm_num : (0.16 : ℝ) < 0.45),
    power_reach (log (4 * constant)) (by norm_num : (0 : ℝ) < 0.16),
    power_reach 4 (by norm_num : (0.06 : ℝ) < 0.9)]
    with width large region saving fixed square size above
  rw [rpow_zero, mul_one] at fixed
  rw [div_mul_eq_mul_div, div_le_iff₀ pacePos] at region
  rw [div_mul_eq_mul_div, div_le_iff₀ speedPos] at saving
  have positive := zero_lt_one.trans_le large
  have high : exp 1 ≤ size :=
    (exp_le_exp.mpr (one_le_rpow large (by norm_num : (0 : ℝ) ≤ 0.9))).trans above
  have sizePos := (exp_pos _).trans_le high
  have bound : log width ^ (0.9 : ℝ) ≤ log size := (le_log_iff_exp_le sizePos).mpr above
  have root : log width ^ (0.45 : ℝ) ≤ √(log size) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt ((rpow_nonneg positive.le _).trans bound), sq, ← rpow_add positive,
      show (0.45 : ℝ) + 0.45 = 0.9 by norm_num]
    exact bound
  have fit : log width ^ (0.4 : ℝ) ≤ pace * √(log size) := by
    linarith only [region, mul_le_mul_of_nonneg_left root pacePos.le]
  have room : 4 * log width ^ (0.16 : ℝ) ≤ speed * √(log size) := by
    linarith only [saving, mul_le_mul_of_nonneg_left root speedPos.le]
  refine ⟨high, ?_, ?_, ?_⟩
  · have base := one_le_rpow large (by norm_num : (0 : ℝ) ≤ 0.4)
    exact max_le (by linarith only [base, fit, add_one_le_exp (pace * √(log size))])
      (exp_le_exp.mpr fit)
  · have small := rpow_le_rpow_of_exponent_le large (by norm_num : (0.06 : ℝ) ≤ 0.16)
    calc
      _ = size * exp (log (4 * constant) + log width ^ (0.16 : ℝ) +
          -speed * √(log size)) := by
        rw [exp_add, exp_add, exp_log (by positivity : 0 < 4 * constant), remainder]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith only [fixed, small, room])) sizePos.le
  · have targetPos := mul_pos sizePos (exp_pos (-2 * log width ^ (0.06 : ℝ)))
    rw [← log_le_log_iff (sqrt_pos_of_pos sizePos) targetPos, log_sqrt sizePos.le,
      log_mul sizePos.ne' (exp_pos _).ne', log_exp]
    linarith only [square, bound]

end Jacobsthal.Page
