import JacobsthalResize
import JacobsthalPrimeWindow

open Real Filter

namespace Jacobsthal.Page

theorem power_reach (factor : ℝ) {lower upper : ℝ} (gap : lower < upper) :
    ∀ᶠ width : ℕ in atTop, factor * log width ^ lower ≤ log width ^ upper := by
  have grows : Tendsto (fun width : ℕ => log width ^ (upper - lower)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr gap)).comp log_budget_limit
  filter_upwards [log_budget_limit.eventually_gt_atTop 0, grows.eventually_ge_atTop factor]
    with width positive enough
  refine (mul_le_mul_of_nonneg_right enough (rpow_nonneg positive.le lower)).trans_eq ?_
  rw [← rpow_add positive, sub_add_cancel]

theorem Family.separation (family : Family) : ∀ᶠ width : ℕ in atTop,
    ∀ data : EndData, data.Parameters width → (family.key width).1 ∣ 2 * data.denominator →
      ((family.key width).1 : ℝ) ≤ exp (2 * log width ^ (0.04 : ℝ)) ∧
      exp (-2 * log width ^ (0.04 : ℝ)) ≤ 1 - family.beta width := by
  obtain ⟨gap, positive, bound⟩ := universal_gap
  filter_upwards [log_budget_limit.eventually_ge_atTop 1,
    power_reach (-log gap) (by norm_num : (0 : ℝ) < 0.04)] with width large enough data shape divides
  rw [rpow_zero, mul_one] at enough
  let height := log width ^ (0.04 : ℝ)
  have high : 1 ≤ height := one_le_rpow large (by norm_num)
  have present := Nat.pos_of_dvd_of_pos divides (Nat.mul_pos (by norm_num) shape.denominator_pos)
  have small : ((family.key width).1 : ℝ) ≤ exp (2 * height) := by
    rw [two_mul, exp_add]
    have size : ((family.key width).1 : ℝ) ≤ 2 * (data.denominator : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (by norm_num) shape.denominator_pos) divides
    exact size.trans (mul_le_mul (by linarith only [high, add_one_le_exp height])
      shape.height (Nat.cast_nonneg _) (exp_pos _).le)
  have root : √((family.key width).1 : ℝ) ≤ exp height := by
    rw [sqrt_le_iff, sq, ← exp_add, ← two_mul]
    exact ⟨(exp_pos _).le, small⟩
  refine ⟨small, le_trans ?_ (bound (family.picked width) present)⟩
  rw [le_div_iff₀ (sqrt_pos_of_pos (Nat.cast_pos.mpr present))]
  refine (mul_le_mul_of_nonneg_left root (exp_pos _).le).trans ?_
  rw [← exp_add, ← le_log_iff_exp_le positive]
  change -2 * height + height ≤ log gap
  linarith only [show -log gap ≤ height from enough]

theorem low_region {speed : ℝ} (positive : 0 < speed) : ∀ᶠ width : ℕ in atTop,
    ∀ data : EndData, data.Parameters width → exp 2 ≤ (data.low : ℝ) ∧
      ∀ size : ℝ, (data.low : ℝ) < size →
        5 * log width ^ (0.04 : ℝ) ≤ speed * √(log size) := by
  filter_upwards [power_reach (exp 2) (by norm_num : (0 : ℝ) < 0.1),
    power_reach (10 / speed) (by norm_num : (0.04 : ℝ) < 0.05),
    log_budget_limit.eventually_gt_atTop 0] with width large enough high data shape
  rw [rpow_zero, mul_one] at large
  have floor : exp (log width ^ (0.1 : ℝ)) < (data.low : ℝ) + 1 := by
    rw [shape.low_eq]
    exact Nat.lt_floor_add_one _
  have low : exp 2 ≤ (data.low : ℝ) := by
    linarith only [large, floor, add_one_le_exp (log width ^ (0.1 : ℝ))]
  refine ⟨low, ?_⟩
  intro size above
  have big : 2 ≤ size := by linarith only [low, above, add_one_le_exp 2]
  have pos : 0 < size := by linarith only [big]
  have twice : log width ^ (0.1 : ℝ) ≤ 2 * log size := by
    rw [two_mul, ← log_mul pos.ne' pos.ne', le_log_iff_exp_le (by positivity)]
    nlinarith only [floor, above, big]
  have root : log width ^ (0.05 : ℝ) ≤ 2 * √(log size) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (log_nonneg (by linarith only [big])), sq, ← rpow_add high,
      show (0.05 : ℝ) + 0.05 = 0.1 by norm_num]
    linarith only [twice, log_nonneg (by linarith only [big] : 1 ≤ size)]
  rw [div_mul_eq_mul_div, div_le_iff₀ positive] at enough
  linarith only [enough, mul_le_mul_of_nonneg_left root positive.le]

end Jacobsthal.Page
