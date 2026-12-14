import JacobsthalBlockError

open Finset Real
open scoped Classical

namespace Jacobsthal.Page

theorem fiber_unweight {data : EndData} {width value prime : ℕ} {residue : ℕ → ℕ} {side : Bool}
    (window : Window width) (params : data.LayerParams width residue (law data width residue))
    (low : data.low ≤ data.large) (member : value ∈ (law data width residue).samples) :
    let points := forbiddenFiber (data.block width residue side value) residue prime
    log width * (points.card : ℝ) ≤ 2 * (∑ point ∈ points, logWeight width (tailAt data value point)) +
      log width * (floorPoint width + 1) := by
  intro points
  let early (point : ℕ) := (tailAt data value point : ℝ) ≤ floorPoint width
  have inside : points ⊆ unsieved data width side value := by
    unfold points forbiddenFiber
    rw [block_eq side params low member]
    exact (filter_subset _ _).trans (filter_subset _ _)
  have short : ((points.filter early).card : ℝ) ≤ floorPoint width + 1 := by
    have count : (points.filter early).card ≤ (range (⌊floorPoint width⌋₊ + 1)).card := by
      refine card_le_card_of_injOn (tailAt data value) ?_ ?_
      · intro point listed
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp listed).2))
      · intro first firstMem second secondMem same
        exact tail_injective params member side (inside (mem_filter.mp firstMem).1)
          (inside (mem_filter.mp secondMem).1) same
    rw [card_range] at count
    refine ((Nat.cast_le (α := ℝ)).mpr count).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by unfold floorPoint; positivity)) le_rfl
  have estimate (point : ℕ) (_listed : point ∈ points) :
      log width ≤ 2 * logWeight width (tailAt data value point) +
        if early point then log width else 0 := by
    unfold early logWeight
    by_cases above : floorPoint width < (tailAt data value point : ℝ)
    · rw [ite_eq_left above, ite_eq_right above.not_ge, add_zero]
      have lower := log_le_log (exp_pos _) (window.low.trans above.le)
      rw [log_exp] at lower
      linarith only [lower, log_natCast_nonneg width]
    · rw [ite_eq_right above, ite_eq_left (le_of_not_gt above), mul_zero, zero_add]
  have constant : log width * (points.card : ℝ) = ∑ _point ∈ points, log width := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  refine constant.trans_le ((sum_le_sum estimate).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_comm ((points.filter early).card : ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left short (log_natCast_nonneg width))

end Jacobsthal.Page
