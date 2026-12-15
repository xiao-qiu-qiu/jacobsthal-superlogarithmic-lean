import JacobsthalDenseFee
import JacobsthalSeparation

open Real Filter

namespace Jacobsthal.Page

noncomputable def roughFee (width low : ℕ) : ℝ :=
  3 * (1 + 2 * log width) / low + (1 / 2 : ℝ) ^ cutOrder width * exp 4 +
    22 * exp 2 * exp (-0.2 * log width ^ (0.06 : ℝ))

private theorem rough_fee_small {width : ℕ} {data : EndData} {height : ℝ}
    (shape : data.Parameters width) (large : 1 ≤ log width) (high : 22 ≤ height)
    (slow : log width ≤ exp height) (saving : 60 * height ≤ log width ^ (0.06 : ℝ)) :
    roughFee width data.low ≤ 3 * exp (-10 * height) := by
  have fixed : 22 ≤ exp height := by linarith only [high, add_one_le_exp height]
  have enough := saving.trans (rpow_le_rpow_of_exponent_le large
    (by norm_num : (0.06 : ℝ) ≤ 0.1))
  have floor : exp (log width ^ (0.1 : ℝ)) < (data.low : ℝ) + 1 := by
    rw [shape.low_eq]
    exact Nat.lt_floor_add_one _
  have lowPos : 0 < (data.low : ℝ) := by
    linarith only [high, enough, floor, add_one_le_exp (log width ^ (0.1 : ℝ))]
  have lower : exp (log width ^ (0.1 : ℝ)) ≤ 2 * (data.low : ℝ) := by
    linarith only [high, enough, floor, add_one_le_exp (log width ^ (0.1 : ℝ))]
  have first : 3 * (1 + 2 * log width) / data.low ≤ exp (-10 * height) := by
    rw [div_le_iff₀ lowPos]
    calc
      _ ≤ exp height * exp height / 2 := by
        linarith only [slow, fixed, mul_le_mul_of_nonneg_right fixed (exp_pos height).le]
      _ ≤ exp (-10 * height) * exp (log width ^ (0.1 : ℝ)) / 2 := by
        rw [← exp_add, ← exp_add]
        exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [high, enough]))
          (by norm_num)
      _ ≤ _ := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_assoc, mul_comm (data.low : ℝ) 2]
        exact mul_le_mul_of_nonneg_left lower (exp_pos _).le
  have second : (1 / 2 : ℝ) ^ cutOrder width * exp 4 ≤ exp (-10 * height) := by
    have rounded : log width ^ (0.06 : ℝ) < (cutOrder width : ℝ) + 1 := Nat.lt_floor_add_one _
    have factor := mul_le_mul_of_nonneg_left
      (show (0.5 : ℝ) ≤ log 2 by linarith only [log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) (cutOrder width))
    rw [show (1 : ℝ) / 2 = exp (-log 2) by rw [exp_neg, exp_log (by norm_num), one_div],
      ← exp_nat_mul, ← exp_add, exp_le_exp, mul_neg]
    linarith only [high, saving, rounded, factor]
  have third : 22 * exp 2 * exp (-0.2 * log width ^ (0.06 : ℝ)) ≤ exp (-10 * height) := by
    calc
      _ ≤ exp height * exp 2 * exp (-0.2 * log width ^ (0.06 : ℝ)) := by gcongr
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, exp_le_exp]
        linarith only [high, saving]
  unfold roughFee
  linarith only [first, second, third]

theorem total_budget : ∀ᶠ width : ℕ in atTop, ∀ data : EndData, data.Parameters width →
    2 * cap width * (1 + log width) * roughFee width data.low ≤
      exp (-3 * log width ^ (0.04 : ℝ)) * width := by
  have tiny := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.04)).tendsto_div_nhds_zero
  filter_upwards [log_budget_limit.eventually_ge_atTop 1,
    power_reach 22 (by norm_num : (0 : ℝ) < 0.04),
    power_reach 60 (by norm_num : (0.04 : ℝ) < 0.06),
    log_budget_limit.eventually (tiny.eventually_le_const zero_lt_one)]
    with width large high saving small data shape
  rw [rpow_zero, mul_one] at high
  let height := log width ^ (0.04 : ℝ)
  have positive := zero_lt_one.trans_le large
  have slow : log width ≤ exp height :=
    (log_le_iff_le_exp positive).mp ((div_le_one (rpow_pos_of_pos positive _)).mp small)
  have price := rough_fee_small shape large high slow saving
  have logs : 1 + log width ≤ 2 * exp height := by linarith only [large, slow]
  have fixed : 12 ≤ exp height := by
    have tall : 22 ≤ height := high
    linarith only [tall, add_one_le_exp height]
  have capNonneg : 0 ≤ cap width := by unfold cap; positivity
  calc
    _ ≤ 2 * cap width * (2 * exp height) * (3 * exp (-10 * height)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left logs (by positivity))
        price (by unfold roughFee; positivity) (by positivity)
    _ = 12 * exp (4 * height + height + -10 * height) * width := by
      rw [exp_add, exp_add, cap]
      dsimp only [height]
      ring
    _ ≤ exp height * exp (4 * height + height + -10 * height) * width := by gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg width)
      rw [← exp_add, exp_le_exp]
      dsimp only [height]
      linarith only [high]

end Jacobsthal.Page
