import JacobsthalHyperWindow
import JacobsthalBoxBudget
import JacobsthalHyperBudget

open Real Filter Finset

namespace Jacobsthal.Rectangle

variable {width prime residue step amount : ℕ} {key : Page.Source} [Fact prime.Prime]

theorem Reach.gap (window : Reach width) (entry : ℕ)
    (above : EndData.switchPoint width < prime)
    (below : prime ≤ ⌈exp (55 / 100 * log width)⌉₊)
    (target : ¬prime ∣ residue) (pos : 0 < step)
    (small : (step : ℝ) ≤ exp (log width ^ (0.2 : ℝ))) (divides : key.1 ∣ step)
    (bounded : (amount : ℝ) ≤ Page.cap width) :
    (prime : ℝ) * |weightedGap key prime residue step entry amount| * scale width ^ 7 ≤ width := by
  obtain ⟨lower, upper⟩ := window.modulus_bounds above below
  obtain ⟨short, root⟩ := window.root_bounds bounded
  obtain ⟨fine, left, right⟩ := window.mesh_bounds
  have modulus := small.trans window.modulus
  have prior : step ≤ EndData.switchPoint width := by
    unfold EndData.switchPoint
    exact Nat.le_floor (small.trans (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le
      (by linarith only [window.high]) (by norm_num))))
  have stride := Nat.not_dvd_of_pos_of_lt pos (prior.trans_lt above)
  have positive := (Fact.out : prime.Prime).pos
  have rangeBound := bounded.trans window.upper
  have box := box_budget window.large positive window.positive window.small upper
    (window.log_bound upper) short lower rangeBound
  have bound := hyper_budget window.large positive modulus (window.log_bound short)
    rangeBound root left right box
  have raw := gap_bound entry amount target stride divides fine (le_refl _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg prime))
    (pow_nonneg (show 0 ≤ scale width by linarith only [window.large]) 7)).trans bound

theorem gap_interval (key : Page.Source) (prime residue step entry : ℕ) {lower upper : ℕ}
    (order : lower ≤ upper) :
    (∑ number ∈ axis lower upper step entry, Page.divisorWeight key number *
      delta prime residue number) = weightedGap key prime residue step entry upper -
        weightedGap key prime residue step entry lower := by
  rw [eq_sub_iff_add_eq, add_comm]
  unfold weightedGap axis
  simp only [sum_filter]
  exact sum_Ioc_consecutive _ (Nat.zero_le lower) order

theorem Reach.interval (window : Reach width) (entry : ℕ)
    (above : EndData.switchPoint width < prime)
    (below : prime ≤ ⌈exp (55 / 100 * log width)⌉₊)
    (target : ¬prime ∣ residue) (pos : 0 < step)
    (small : (step : ℝ) ≤ exp (log width ^ (0.2 : ℝ))) (divides : key.1 ∣ step)
    {lower upper : ℕ} (order : lower ≤ upper) (bounded : (upper : ℝ) ≤ Page.cap width) :
    |∑ number ∈ axis lower upper step entry, Page.divisorWeight key number *
      delta prime residue number| ≤ (width : ℝ) / prime *
        exp (-(3 / 8) * log width ^ (0.26 : ℝ)) := by
  have price := window.gap entry above below target pos small divides bounded
  have first := window.gap entry above below target pos small divides
    ((Nat.cast_le.mpr order).trans bounded)
  have positive : 0 < (prime : ℝ) := Nat.cast_pos.mpr (Fact.out : prime.Prime).pos
  have scalePos : 0 < scale width := by linarith only [window.large]
  have factor : exp (-(3 / 8) * log width ^ (0.26 : ℝ)) = (scale width ^ 6)⁻¹ := by
    rw [scale, ← exp_nat_mul, ← exp_neg]
    congr 1
    norm_num
    ring
  rw [gap_interval key prime residue step entry order, factor, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos scalePos _), le_div_iff₀ positive]
  apply (mul_le_mul_iff_left₀ scalePos).mp
  have both := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_sub (weightedGap key prime residue step entry upper)
      (weightedGap key prime residue step entry lower)) positive.le) (pow_pos scalePos 7).le
  have enough := mul_le_mul_of_nonneg_left
    (by linarith only [window.large] : 2 ≤ scale width) (Nat.cast_nonneg width)
  linarith only [both, price, first, enough]

end Jacobsthal.Rectangle
