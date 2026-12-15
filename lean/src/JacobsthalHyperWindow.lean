import JacobsthalHyperRange

open Real

namespace Jacobsthal.Rectangle

variable {width prime amount : ℕ}

theorem Reach.positive (window : Reach width) : 0 < (width : ℝ) :=
  zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg width)).mp (by linarith only [window.high]))

theorem Reach.modulus_bounds (window : Reach width) (above : EndData.switchPoint width < prime)
    (below : prime ≤ ⌈exp (55 / 100 * log width)⌉₊) :
    scale width ^ 64 ≤ (prime : ℝ) ∧ (prime : ℝ) ≤ exp (0.56 * log width) := by
  refine ⟨window.lower.trans (Nat.floor_lt (exp_pos _).le |>.mp above).le, ?_⟩
  have unit := one_le_exp (by linarith only [window.high] : 0 ≤ 55 / 100 * log width)
  have extra : 2 ≤ exp (0.01 * log width) := by
    linarith only [window.high, add_one_le_exp (0.01 * log width)]
  calc
    _ ≤ (⌈exp (55 / 100 * log width)⌉₊ : ℝ) := Nat.cast_le.mpr below
    _ ≤ exp (55 / 100 * log width) + 1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
    _ ≤ exp (55 / 100 * log width) * 2 := by linarith only [unit]
    _ ≤ exp (55 / 100 * log width) * exp (0.01 * log width) :=
      mul_le_mul_of_nonneg_left extra (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem Reach.log_bound (window : Reach width) {number : ℕ}
    (bounded : (number : ℝ) ≤ exp (0.56 * log width)) :
    1 + log number ≤ scale width := by
  rcases Nat.eq_zero_or_pos number with zero | positive
  · rw [zero, Nat.cast_zero, log_zero]
    linarith only [window.large]
  have limit := (log_le_iff_le_exp (Nat.cast_pos.mpr positive)).mpr bounded
  linarith only [window.high, window.logs, limit]

theorem Reach.root_bounds (window : Reach width) (bounded : (amount : ℝ) ≤ Page.cap width) :
    (Nat.sqrt amount : ℝ) ≤ exp (0.56 * log width) ∧
      (Nat.sqrt amount : ℝ) * scale width ^ 24 ≤ width := by
  have one : 1 ≤ scale width := by linarith only [window.large]
  have power (degree : ℕ) (small : degree ≤ 64) : scale width ^ degree ≤ exp (0.01 * log width) :=
    (pow_le_pow_right₀ one small).trans window.small
  have bound : (Nat.sqrt amount : ℝ) ≤ exp (0.56 * log width) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    calc
      _ ≤ (amount : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le amount
      _ ≤ width * scale width := bounded.trans window.upper
      _ ≤ (width : ℝ) * exp (0.01 * log width) :=
        mul_le_mul_of_nonneg_left (by simpa only [pow_one] using power 1 (by norm_num))
          (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [sq, ← exp_add, ← exp_log window.positive, log_exp, ← exp_add, exp_le_exp]
        linarith only [window.high]
  refine ⟨bound, (mul_le_mul bound (power 24 (by norm_num)) (by positivity) (exp_pos _).le).trans ?_⟩
  rw [← exp_add, ← le_log_iff_exp_le window.positive]
  linarith only [window.high]

theorem Reach.mesh_bounds (window : Reach width) :
    let mesh := ⌈scale width ^ 12⌉₊
    0 < mesh ∧ scale width ^ 12 ≤ mesh ∧ (mesh : ℝ) + 1 ≤ 2 * scale width ^ 12 := by
  intro mesh
  have positive : 0 < scale width := by linarith only [window.large]
  have two : 2 ≤ scale width ^ 12 := by
    have one : 1 ≤ scale width := by linarith only [window.large]
    exact (show 2 ≤ scale width by linarith only [window.large]).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ one (by norm_num : 1 ≤ 12))
  refine ⟨Nat.ceil_pos.mpr (by positivity), Nat.le_ceil _, ?_⟩
  have upper : (mesh : ℝ) < scale width ^ 12 + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [upper, two]

end Jacobsthal.Rectangle
