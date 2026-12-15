import JacobsthalLargeInterval
import JacobsthalTwistSieve

open Finset Real

namespace Jacobsthal.Page

theorem large_unweight (points : Finset ℕ) {size main error : ℝ}
    (sizePos : 0 < size) (positive : ∀ number ∈ points, 0 < number)
    (large : 1 ≤ log size) (root : √size ≤ error)
    (bound : (∑ number ∈ points, log number) ≤ 2 * main * log size + 5 * error) :
    (points.card : ℝ) ≤ 4 * main + 11 * error := by
  let small := points.filter fun number : ℕ => (number : ℝ) ≤ √size
  let big := points.filter fun number : ℕ => ¬(number : ℝ) ≤ √size
  have split : small.card + big.card = points.card := card_filter_add_card_filter_not ..
  have smallBound : (small.card : ℝ) ≤ error := by
    have inside : small ⊆ Ioc 0 ⌊√size⌋₊ := by
      intro number member
      obtain ⟨listed, low⟩ := mem_filter.mp member
      exact mem_Ioc.mpr ⟨positive number listed, Nat.le_floor low⟩
    have count := card_le_card inside
    rw [Nat.card_Ioc, Nat.sub_zero] at count
    exact ((Nat.le_floor_iff (sqrt_nonneg size)).mp count).trans root
  have weighted : (big.card : ℝ) * (log size / 2) ≤ 2 * main * log size + 5 * error := by
    calc
      _ = ∑ _number ∈ big, log size / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ number ∈ big, log number := by
        refine sum_le_sum fun number member => ?_
        rw [← log_sqrt sizePos.le]
        exact log_le_log (sqrt_pos_of_pos sizePos) (lt_of_not_ge (mem_filter.mp member).2).le
      _ ≤ ∑ number ∈ points, log number :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun number _ _ =>
          log_natCast_nonneg number
      _ ≤ _ := bound
  have bigBound : (big.card : ℝ) ≤ 4 * main + 10 * error := by
    apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le large)).mp
    linarith only [weighted, mul_le_mul_of_nonneg_left large ((sqrt_nonneg size).trans root)]
  rw [← split, Nat.cast_add]
  linarith only [smallBound, bigBound]

end Jacobsthal.Page
