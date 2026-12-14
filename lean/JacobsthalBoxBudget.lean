import JacobsthalStripStep

open Real

namespace Jacobsthal.Rectangle

variable {width prime amount limit : ℕ} {size : ℝ}

private theorem line_price (large : 100 ≤ size) (positive : 0 < prime)
    (high : 0 < (width : ℝ)) (small : size ^ 64 ≤ exp (0.01 * log width))
    (upper : (prime : ℝ) ≤ exp (0.56 * log width))
    (logs : 1 + log prime ≤ size) (short : (limit : ℝ) ≤ exp (0.56 * log width)) :
    2 * ((limit : ℝ) + prime) * cost prime * size ^ 24 ≤ width := by
  have one : 1 ≤ size := by linarith only [large]
  have rate : 0 < (prime : ℝ) := Nat.cast_pos.mpr positive
  have power : (prime : ℝ) ^ (3 / 4 : ℝ) ≤ exp (0.42 * log width) := by
    have price := (log_le_iff_le_exp rate).mpr upper
    rw [rpow_def_of_pos rate, exp_le_exp]
    linarith only [price]
  have smaller : 0 ≤ 1 + log prime := add_nonneg zero_le_one (log_natCast_nonneg _)
  have costBound : cost prime ≤ 8 * exp (0.42 * log width) * size ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left power (by norm_num))
      (pow_le_pow_left₀ smaller logs 2) (sq_nonneg _) (by positivity)
  have scaleBound : 32 * size ^ 26 ≤ exp (0.01 * log width) := by
    calc
      _ ≤ size * size ^ 26 := mul_le_mul_of_nonneg_right (by linarith only [large]) (by positivity)
      _ = size ^ 27 := by ring
      _ ≤ size ^ 64 := pow_le_pow_right₀ one (by norm_num)
      _ ≤ _ := small
  have both := add_le_add short upper
  calc
    _ ≤ 2 * (exp (0.56 * log width) + exp (0.56 * log width)) *
        (8 * exp (0.42 * log width) * size ^ 2) * size ^ 24 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left both (by norm_num))
        costBound (cost_nonneg _) (by positivity)) (by positivity)
    _ = exp (0.56 * log width) * exp (0.42 * log width) * (32 * size ^ 26) := by ring
    _ ≤ exp (0.56 * log width) * exp (0.42 * log width) * exp (0.01 * log width) :=
      mul_le_mul_of_nonneg_left scaleBound (by positivity)
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, ← le_log_iff_exp_le high]
      linarith only [log_natCast_nonneg width]

private theorem product_price (large : 100 ≤ size) (positive : 0 < prime)
    (lower : size ^ 64 ≤ prime) (bounded : (amount : ℝ) ≤ width * size) :
    2 * (2 * (amount : ℝ) / prime) * size ^ 24 ≤ width := by
  have one : 1 ≤ size := by linarith only [large]
  have budget : 4 * size ^ 25 ≤ (prime : ℝ) := by
    calc
      _ ≤ size * size ^ 25 := mul_le_mul_of_nonneg_right (by linarith only [large]) (by positivity)
      _ = size ^ 26 := by ring
      _ ≤ size ^ 64 := pow_le_pow_right₀ one (by norm_num)
      _ ≤ _ := lower
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr positive)]
  linarith only [mul_le_mul_of_nonneg_right bounded (by positivity : 0 ≤ size ^ 24),
    mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg width)]

theorem box_budget (large : 100 ≤ size) (positive : 0 < prime)
    (high : 0 < (width : ℝ)) (small : size ^ 64 ≤ exp (0.01 * log width))
    (upper : (prime : ℝ) ≤ exp (0.56 * log width))
    (logs : 1 + log prime ≤ size) (short : (limit : ℝ) ≤ exp (0.56 * log width))
    (lower : size ^ 64 ≤ prime) (bounded : (amount : ℝ) ≤ width * size) :
    (prime : ℝ) * boxCost prime amount limit * size ^ 24 ≤ width := by
  have first := line_price large positive high small upper logs short
  have second := product_price large positive lower bounded
  have nonzero := (Nat.cast_pos (α := ℝ) |>.mpr positive).ne'
  rw [boxCost, mul_add (prime : ℝ), ← mul_assoc (prime : ℝ), mul_add, mul_div_cancel₀ _ nonzero,
    mul_one, mul_div_cancel₀ _ nonzero]
  linarith only [first, second]

end Jacobsthal.Rectangle
