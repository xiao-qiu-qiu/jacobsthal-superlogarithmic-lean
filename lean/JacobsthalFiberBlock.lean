import JacobsthalFiberError
import JacobsthalFiberBound

open Filter Real Finset

namespace Jacobsthal.Page

private theorem count_cost {width value prime : ℕ} {count rate mass budget total model : ℝ}
    (positive : 0 < log width) (primePos : 0 < prime) (nonnegative : 0 ≤ count)
    (compare : (prime : ℝ) ≤ 2 * prime.totient)
    (transfer : (prime.totient : ℝ) * (log width * count) ≤
      2 * total + width * flatError width)
    (error : |total - model| ≤ width * flatError width + (width : ℝ) / value * tailError width)
    (upper : model ≤ 2 * width * (rate * log width) * mass)
    (scale : 0 ≤ rate * log width) (majorant : mass ≤ budget)
    (price : charge width value ≤ budget * (rate * log width)) :
    count ≤ 12 * (rate * width) / prime * budget := by
  have scaled := mul_le_mul_of_nonneg_right compare (mul_nonneg positive.le nonnegative)
  have first := mul_le_mul_of_nonneg_left majorant (mul_nonneg (Nat.cast_nonneg width) scale)
  have second := mul_le_mul_of_nonneg_left price (Nat.cast_nonneg width)
  have small := (abs_le.mp error).2
  rw [div_eq_mul_inv (width : ℝ) (value : ℝ)] at small
  unfold charge at second
  have flat := mul_nonneg (Nat.cast_nonneg width) (show 0 ≤ flatError width from (exp_pos _).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr primePos : (0 : ℝ) < _)]
  apply (mul_le_mul_iff_right₀ positive).mp
  linarith only [scaled, transfer, small, upper, first, second, flat]

theorem Family.fiber_block (family : Family) : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value prime : ℕ),
      data.Parameters width → value ∈ (law data width residue).samples →
      FiberPrime data residue prime → prime ≤ EndData.switchPoint width →
      let profile := family.profile data width residue
      0 < profile.conductor → profile.conductor ∣ 2 * data.denominator →
      profile.coefficient side value = 1 →
      ((forbiddenFiber (data.block width residue side value) residue prime).card : ℝ) ≤
        12 * (profile.rate * width) / prime *
          profile.law.allowance (log width ^ (0.2 : ℝ)) value := by
  filter_upwards [windows, family.fiber_error, floor_fiber_cost, family.buffer_bound,
    drift_limit.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    fee_limit.eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with width window error floor available narrow cheap
  intro data residue side value prime shape member test small profile present divides chosen
  have params : data.LayerParams width residue (law data width residue) :=
    family.params residue shape (by linarith only [window.large])
  have positive : 0 < log width := by linarith only [window.large]
  have scale : 0 < profile.rate * log width :=
    mul_pos (sub_pos.mpr (family.beta_lt width)) positive
  have enough := available data residue shape present divides
  have majorant := mass_allowance profile.law width value
  have price := (charge_bound data width residue value scale enough).trans
    (mul_le_of_le_one_left ((profile.law.mass_nonneg value).trans majorant) cheap)
  have compare : (prime : ℝ) ≤ 2 * prime.totient := by
    rw [Nat.totient_prime test.isPrime]
    exact_mod_cast (show prime ≤ 2 * (prime - 1) by have := test.odd; omega)
  refine count_cost positive test.isPrime.pos (Nat.cast_nonneg _) compare ?_
    (error data residue side value prime shape member test small divides)
    (family.full_upper window shape narrow (Nat.pos_of_ne_zero (mem_filter.mp member).2.1) chosen)
    scale.le majorant ((div_le_iff₀ scale).mp price)
  have count := fiber_unweight (side := side) (prime := prime) window params
    (window.low_le shape) member
  have bound := mul_le_mul_of_nonneg_left count (Nat.cast_nonneg prime.totient)
  rw [mul_add, mul_left_comm _ (2 : ℝ)] at bound
  exact bound.trans (add_le_add le_rfl (floor prime small))

end Jacobsthal.Page
