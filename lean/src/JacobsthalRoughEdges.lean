import JacobsthalSpan

open Finset Real

noncomputable section

namespace Jacobsthal.Page

def roughLower (data : EndData) (width : ℕ) (side : Bool) (value : ℕ) : ℕ :=
  ⌊max (exp (90 / 100 * log width)) (data.plateLeft width side value - shift side value)⌋₊

def roughUpper (data : EndData) (width : ℕ) (side : Bool) (value : ℕ) : ℕ :=
  ⌊max (exp (90 / 100 * log width)) (data.plateRight width side value - shift side value)⌋₊

variable {data : EndData} {width value tail : ℕ} {side : Bool}

theorem rough_edge_iff (positive : 0 < data.denominator) (valPos : 0 < value) :
    tail ∈ Ioc (roughLower data width side value) (roughUpper data width side value) ↔
      exp (90 / 100 * log width) < (tail : ℝ) ∧ inPlate data width side value tail := by
  have reduce (lower upper bottom entry : ℝ) :
      max bottom lower < entry ∧ entry ≤ max bottom upper ↔
        bottom < entry ∧ lower < entry ∧ entry ≤ upper := by
    rw [max_lt_iff, le_max_iff]
    grind
  have nonneg (edge : ℝ) : 0 ≤ max (exp (90 / 100 * log width)) edge :=
    (exp_pos _).le.trans (le_max_left _ _)
  rw [mem_Ioc, roughLower, roughUpper, Nat.floor_lt (nonneg _), Nat.le_floor_iff (nonneg _),
    reduce, and_congr_right_iff]
  intro _
  cases side with
  | false => simp [shift, inPlate]
  | true =>
    have realPos : 0 < (value : ℝ) := Nat.cast_pos.mpr valPos
    rw [plate_iff positive valPos]
    simp only [EndData.plateLeft, EndData.plateRight, shift, oriented, ↓reduceIte,
      ← sub_div, div_lt_iff₀ realPos, le_div_iff₀ realPos]
    have lower : -(data.numerator : ℝ) - 1 < (tail : ℝ) * value ↔
        -data.numerator - 1 < (tail : ℤ) * value := by norm_cast
    have upper : (tail : ℝ) * value ≤ (data.denominator : ℝ) * width - data.numerator - 1 ↔
        (tail : ℤ) * value ≤ (data.denominator : ℤ) * width - data.numerator - 1 := by norm_cast
    rw [lower, upper, mul_comm (tail : ℤ)]
    omega

private theorem rough_plate_cap (large : 1 ≤ log width) (shape : data.Parameters width)
    (side : Bool) (valPos : 0 < value) :
    data.plateRight width side value ≤ cap width / value := by
  let level := log width ^ (0.04 : ℝ)
  have high : 1 ≤ level := one_le_rpow large (by norm_num)
  have scale : (data.denominator : ℝ) * width ≤ (width : ℝ) * exp level :=
    (mul_le_mul_of_nonneg_right shape.height (Nat.cast_nonneg width)).trans_eq (mul_comm _ _)
  have first : (data.denominator : ℝ) * width ≤ (width : ℝ) * exp (level + level) :=
    scale.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [high]))
      (Nat.cast_nonneg width))
  have second : |(data.numerator : ℝ)| ≤ (width : ℝ) * exp (level + level) := by
    rw [exp_add, ← mul_assoc]
    exact shape.intercept.trans (mul_le_mul_of_nonneg_right scale (exp_pos _).le)
  have total : (data.denominator : ℝ) * width + |(data.numerator : ℝ)| ≤ cap width := by
    have twice : 2 ≤ exp (level + level) := by
      linarith only [high, add_one_le_exp (level + level)]
    calc
      _ ≤ (width : ℝ) * exp (level + level) + width * exp (level + level) := add_le_add first second
      _ = (width : ℝ) * (2 * exp (level + level)) := by ring
      _ ≤ (width : ℝ) * (exp (level + level) * exp (level + level)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right twice (exp_pos _).le)
          (Nat.cast_nonneg width)
      _ = (width : ℝ) * exp (4 * level) := by
        rw [← exp_add, show level + level + (level + level) = 4 * level by ring]
  have realPos : 0 < (value : ℝ) := Nat.cast_pos.mpr valPos
  cases side with
  | false =>
    change (data.numerator : ℝ) / value ≤ cap width / value
    have nonneg : 0 ≤ (data.denominator : ℝ) * width := by positivity
    exact div_le_div_of_nonneg_right
      ((le_abs_self _).trans ((le_add_of_nonneg_left nonneg).trans total)) realPos.le
  | true =>
    change ((data.denominator : ℝ) * width - data.numerator) / value ≤ cap width / value
    rw [sub_eq_add_neg]
    exact div_le_div_of_nonneg_right ((add_le_add le_rfl (neg_le_abs _)).trans total) realPos.le

theorem rough_tail_cap (large : 1 ≤ log width) (shape : data.Parameters width)
    (valPos : 0 < value) (plate : inPlate data width side value tail) :
    (tail : ℝ) ≤ cap width / value := by
  refine le_trans ?_ (rough_plate_cap large shape side valPos)
  unfold inPlate at plate
  split at plate
  · exact plate.2.le
  · exact plate.2

theorem rough_bounds (large : 1 ≤ log width) (shape : data.Parameters width) (side : Bool)
    (valPos : 0 < value) :
    roughLower data width side value ≤ roughUpper data width side value ∧
      (roughUpper data width side value : ℝ) ≤ cap width := by
  constructor
  · unfold roughLower roughUpper
    refine Nat.floor_mono (max_le_max le_rfl (sub_le_sub ?_ le_rfl))
    cases side <;> simp only [EndData.plateLeft, EndData.plateRight, Bool.false_eq_true, ↓reduceIte]
    all_goals
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith [show 0 ≤ (data.denominator : ℝ) * width by positivity]
  have widthPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg width)).mp
    (zero_lt_one.trans_le large))
  have bottom : exp (90 / 100 * log width) ≤ cap width := by
    refine le_trans ((exp_le_exp.mpr (show 90 / 100 * log width ≤ log width by
      linarith only [large])).trans_eq (exp_log widthPos)) ?_
    unfold cap
    exact le_mul_of_one_le_right widthPos.le (one_le_exp_iff.mpr
      (mul_nonneg (by norm_num) (rpow_nonneg (log_natCast_nonneg width) _)))
  have one : 1 ≤ (value : ℝ) := by exact_mod_cast (show 1 ≤ value from valPos)
  have bound := (rough_plate_cap large shape side valPos).trans
    (div_le_self (by unfold cap; positivity) one)
  unfold roughUpper
  refine (Nat.floor_le ((exp_pos _).le.trans (le_max_left _ _))).trans (max_le bottom ?_)
  exact (sub_le_self _ (shift_bounds side valPos).1).trans bound

end Jacobsthal.Page
