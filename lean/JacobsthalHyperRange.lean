import JacobsthalPageBound

open Real Filter

namespace Jacobsthal.Rectangle

noncomputable def scale (width : ℕ) := exp (log width ^ (0.26 : ℝ) / 16)

structure Reach (width : ℕ) : Prop where
  high : 100 ≤ log width
  large : 100 ≤ scale width
  logs : 1 + 2 * log width ≤ scale width
  small : scale width ^ 64 ≤ exp (0.01 * log width)
  upper : Page.cap width ≤ (width : ℝ) * scale width
  modulus : exp (log width ^ (0.2 : ℝ)) ≤ scale width
  lower : scale width ^ 64 ≤ exp (log width ^ (0.30 : ℝ))

private theorem smaller_power (factor : ℝ) {lower upper : ℝ} (gap : lower < upper) :
    ∀ᶠ width : ℕ in atTop, factor * log width ^ lower ≤ log width ^ upper := by
  have grows : Tendsto (fun width : ℕ => log width ^ (upper - lower)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr gap)).comp log_budget_limit
  filter_upwards [log_budget_limit.eventually_gt_atTop 0, grows.eventually_ge_atTop factor]
    with width positive enough
  refine (mul_le_mul_of_nonneg_right enough (rpow_nonneg positive.le lower)).trans_eq ?_
  rw [← rpow_add positive, sub_add_cancel]

private theorem scale_logs : ∀ᶠ width : ℕ in atTop, 1 + 2 * log width ≤ scale width := by
  have tiny := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.26)).tendsto_div_nhds_zero
  filter_upwards [log_budget_limit.eventually_ge_atTop 3,
    log_budget_limit.eventually (tiny.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 32))]
    with width high slow
  have positive : 0 < log width := by linarith only [high]
  have bound : log (log width) ≤ 1 / 32 * log width ^ (0.26 : ℝ) :=
    (div_le_iff₀ (rpow_pos_of_pos positive _)).mp slow
  have fixed := log_le_log (by norm_num : (0 : ℝ) < 3) high
  calc
    _ ≤ 3 * log width := by linarith only [high]
    _ = exp (log 3 + log (log width)) := by
      rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 3), exp_log positive]
    _ ≤ scale width := exp_le_exp.mpr (by linarith only [fixed, bound])

theorem reach : ∀ᶠ width : ℕ in atTop, Reach width := by
  filter_upwards [log_budget_limit.eventually_ge_atTop 100, scale_logs,
    smaller_power 400 (by norm_num : (0.26 : ℝ) < 1),
    smaller_power 64 (by norm_num : (0.04 : ℝ) < 0.26),
    smaller_power 16 (by norm_num : (0.2 : ℝ) < 0.26),
    smaller_power 4 (by norm_num : (0.26 : ℝ) < 0.30)]
    with width high logs small upper modulus lower
  rw [rpow_one] at small
  have power : scale width ^ 64 = exp (4 * log width ^ (0.26 : ℝ)) := by
    rw [scale, ← exp_nat_mul]
    congr 1
    norm_num
    ring
  refine ⟨high, by linarith only [high, logs], logs, ?_, ?_, ?_, ?_⟩
  · rw [power, exp_le_exp]
    linarith only [small]
  · unfold Page.cap scale
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [upper]))
      (Nat.cast_nonneg width)
  · rw [scale, exp_le_exp]
    linarith only [modulus]
  · rw [power, exp_le_exp]
    exact lower

end Jacobsthal.Rectangle
