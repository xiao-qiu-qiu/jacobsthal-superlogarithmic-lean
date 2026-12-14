import JacobsthalHyperClass

namespace Jacobsthal.Rectangle

theorem hyper_budget {width prime amount limit mesh step : ℕ} {size : ℝ}
    (large : 100 ≤ size) (positive : 0 < prime) (modulus : (step : ℝ) ≤ size)
    (logs : 1 + Real.log (Nat.sqrt amount) ≤ size) (range : (amount : ℝ) ≤ width * size)
    (root : (limit : ℝ) * size ^ 24 ≤ width) (lower : size ^ 12 ≤ mesh)
    (upper : (mesh : ℝ) + 1 ≤ 2 * size ^ 12)
    (box : (prime : ℝ) * boxCost prime amount limit * size ^ 24 ≤ width) :
    (prime : ℝ) * ((step : ℝ) ^ 2 * hyperCost prime amount limit mesh) * size ^ 7 ≤ width := by
  have one : 1 ≤ size := by linarith only [large]
  have sizePos := zero_lt_one.trans_le one
  have primePos : 0 < (prime : ℝ) := Nat.cast_pos.mpr positive
  have meshPos := (pow_pos sizePos 12).trans_le lower
  have boxNonneg := boxCost_nonneg prime amount limit
  have stripNonneg := stripCost_nonneg prime amount limit mesh
  have boxes (power : ℕ) (small : power ≤ 24) :
      (prime : ℝ) * boxCost prime amount limit * size ^ power ≤ width :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one small) (by positivity)).trans box
  have grid : (prime : ℝ) * (((mesh : ℝ) + 1) * boxCost prime amount limit) * size ^ 11 ≤
      2 * width := by
    calc
      _ = (prime : ℝ) * boxCost prime amount limit * size ^ 11 * ((mesh : ℝ) + 1) := by ring
      _ ≤ (prime : ℝ) * boxCost prime amount limit * size ^ 11 * (2 * size ^ 12) :=
        mul_le_mul_of_nonneg_left upper (by positivity)
      _ = 2 * ((prime : ℝ) * boxCost prime amount limit * size ^ 23) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (boxes 23 (by norm_num)) (by norm_num)
  have gap : (amount : ℝ) / mesh * size ^ 11 ≤ width := by
    rw [div_mul_eq_mul_div, div_le_iff₀ meshPos]
    calc
      _ ≤ (width : ℝ) * size * size ^ 11 := mul_le_mul_of_nonneg_right range (by positivity)
      _ = (width : ℝ) * size ^ 12 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg width)
  have strip : (prime : ℝ) * stripCost prime amount limit mesh * size ^ 11 ≤ 3 * width := by
    rw [stripCost, mul_add, mul_div_cancel₀ _ primePos.ne', add_mul]
    linarith only [grid, gap]
  have main : (prime : ℝ) * (stripCost prime amount limit mesh *
      (1 + Real.log (Nat.sqrt amount))) * size ^ 10 ≤ 3 * width := by
    calc
      _ ≤ (prime : ℝ) * (stripCost prime amount limit mesh * size) * size ^ 10 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left logs stripNonneg) primePos.le) (by positivity)
      _ = (prime : ℝ) * stripCost prime amount limit mesh * size ^ 11 := by ring
      _ ≤ _ := strip
  have edge : (limit : ℝ) * size ^ 10 ≤ width :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by norm_num : 10 ≤ 24))
      (Nat.cast_nonneg limit)).trans root
  have total : (prime : ℝ) * hyperCost prime amount limit mesh * size ^ 10 ≤ 9 * width := by
    rw [hyperCost, mul_add, mul_left_comm (prime : ℝ) 2, mul_add (prime : ℝ),
      mul_div_cancel₀ _ primePos.ne']
    linarith only [main, edge, boxes 10 (by norm_num)]
  have nonneg : 0 ≤ hyperCost prime amount limit mesh := by
    have logNonneg := Real.log_natCast_nonneg (Nat.sqrt amount)
    unfold hyperCost
    positivity
  apply (mul_le_mul_iff_left₀ sizePos).mp
  calc
    _ = (prime : ℝ) * hyperCost prime amount limit mesh * ((step : ℝ) ^ 2 * size ^ 8) := by ring
    _ ≤ (prime : ℝ) * hyperCost prime amount limit mesh * (size ^ 2 * size ^ 8) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg step) modulus 2) (by positivity)) (by positivity)
    _ = (prime : ℝ) * hyperCost prime amount limit mesh * size ^ 10 := by ring
    _ ≤ 9 * width := total
    _ ≤ (width : ℝ) * size := by
      rw [mul_comm (9 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [large]) (Nat.cast_nonneg width)

end Jacobsthal.Rectangle
