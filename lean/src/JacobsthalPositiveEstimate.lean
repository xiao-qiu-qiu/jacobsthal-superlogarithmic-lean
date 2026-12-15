import JacobsthalPositiveBands
import JacobsthalSeparation
import JacobsthalSlope

open Filter Real Finset H2ANT.PrimeDistribution

namespace Jacobsthal.Page

theorem slope_loss {beta bottom top : ℝ} (positive : 0 < beta) (small : beta ≤ 1)
    (one : 1 ≤ bottom) (ordered : bottom ≤ top) :
    (top - bottom) - (exceptionalTerm beta top - exceptionalTerm beta bottom) ≤
      (top - bottom) * ((1 - beta) * log top) := by
  obtain ⟨middle, inside, slope⟩ := exceptional_slope positive one ordered
  rw [slope, ← mul_one_sub]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ordered)
  have compare := mul_le_mul_of_nonneg_left
    (log_le_log (zero_lt_one.trans_le (one.trans inside.1)) inside.2) (sub_nonneg.mpr small)
  linarith only [compare, add_one_le_exp (-(1 - beta) * log middle)]

private theorem positive_main {beta size : ℝ} (positive : 0 < beta) (small : beta ≤ 1)
    (one : 1 ≤ size) :
    size - 1 - exceptionalTerm beta size ≤ (1 - beta) * size * log size := by
  have loss := slope_loss positive small le_rfl one
  rw [show exceptionalTerm beta 1 = 0 by simp [exceptionalTerm], sub_zero] at loss
  refine loss.trans ?_
  rw [mul_assoc (1 - beta), mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sub_le_self size zero_le_one) (log_nonneg one))
    (sub_nonneg.mpr small)

private theorem positive_error {speed constant height size rate : ℝ} {modulus : ℕ}
    (pos : 0 < constant) (large : 1 ≤ log size) (positive : 0 < size)
    (short : (modulus : ℝ) ≤ exp (2 * height)) (fixed : log constant ≤ height)
    (small : 6 * height ≤ speed * √(log size)) (lower : exp (-3 * height) ≤ rate) :
    (modulus.totient : ℝ) * (constant * remainder speed size) ≤ rate * size * log size := by
  have upper := (Nat.cast_le (α := ℝ) |>.mpr (Nat.totient_le modulus)).trans short
  have heat : 0 ≤ remainder speed size := by unfold remainder; positivity
  refine (mul_le_mul_of_nonneg_right upper (mul_nonneg pos.le heat)).trans ?_
  calc
    _ = exp (2 * height + log constant + -speed * √(log size)) * size := by
      rw [exp_add, exp_add, exp_log pos, remainder]
      ring
    _ ≤ rate * size := mul_le_mul_of_nonneg_right
      ((exp_le_exp.mpr (by linarith only [fixed, small])).trans lower) positive.le
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg ((exp_pos _).le.trans lower) positive.le) large

namespace Family

variable (family : Family)

theorem positive_theta : ∀ᶠ width : ℕ in atTop,
    ∀ data : EndData, data.Parameters width → (family.key width).1 ∣ 2 * data.denominator →
      exp 2 ≤ (data.low : ℝ) ∧ ∀ size : ℝ, (data.low : ℝ) < size →
        plusTheta (family.key width) size ≤ 2 * (1 - family.beta width) * size * log size := by
  obtain ⟨speed, constant, speedPos, pos, estimate⟩ := family.local_theta
  filter_upwards [family.separation, low_region family.speed_pos, low_region speedPos,
    log_budget_limit.eventually_ge_atTop 1,
    power_reach (log constant) (by norm_num : (0 : ℝ) < 0.04)]
    with width separation first second large fixed data shape divides
  rw [rpow_zero, mul_one] at fixed
  have present := Nat.pos_of_dvd_of_pos divides (Nat.mul_pos (by norm_num) shape.denominator_pos)
  obtain ⟨inst, _, original, _, _, _, half, small, _⟩ := family.marked_of_positive present
  obtain ⟨fits, lower⟩ := separation data shape divides
  obtain ⟨low, region⟩ := first data shape
  refine ⟨low, ?_⟩
  intro size above
  have high := (exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)).trans (low.trans above.le)
  have positive := (exp_pos _).trans_le high
  have logs := (le_log_iff_exp_le positive).mpr high
  have one : 1 ≤ size := by linarith only [high, add_one_le_exp 1]
  have height := one_le_rpow large (by norm_num : (0 : ℝ) ≤ 0.04)
  have short := region size above
  have error := positive_error pos logs positive fits fixed ((second data shape).2 size above) lower
  have volume := Nat.cast_pos (α := ℝ) |>.mpr (Nat.totient_pos.mpr present)
  have rate := sub_pos.mpr small
  let cost := 2 * (1 - family.beta width) * size * log size
  refine (plusTheta_le (size := size) (key := family.key width) present
    (cost := cost / (family.key width).1.totient)
    (by unfold cost; positivity) ?_).trans_eq (mul_div_cancel₀ _ volume.ne')
  intro number _ coprime sign
  have result := (abs_le.mp (estimate present fits (by linarith only [height]) high
    (by linarith only [height, short]) original fits coprime one le_rfl)).2
  rw [mainTerm, symbol, ite_eq_left (dvd_refl _), sign, Complex.one_re, one_mul] at result
  rw [le_div_iff₀ volume]
  have main := positive_main (by linarith only [half] : 0 < family.beta width) small.le one
  have total := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp result) volume.le
  rw [add_mul, div_mul_cancel₀ _ volume.ne'] at total
  unfold cost
  linarith only [main, error, total]

theorem positive_harmonic : ∀ᶠ width : ℕ in atTop,
    ∀ data : EndData, data.Parameters width → (family.key width).1 ∣ 2 * data.denominator →
      ∀ amount : ℕ, (∑ prime ∈ splitPrimes (family.key width) data.low amount, (prime : ℝ)⁻¹) ≤
        12 * (1 - family.beta width) * (1 + log amount) := by
  filter_upwards [family.positive_theta] with width bound data shape divides amount
  obtain ⟨low, estimate⟩ := bound data shape divides
  exact split_harmonic _ _ _ low (sub_nonneg.mpr (family.beta_lt width).le) estimate

end Family

end Jacobsthal.Page
