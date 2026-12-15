import JacobsthalAxisBox
import JacobsthalShortAxis

open Finset Real

namespace Jacobsthal.Rectangle

theorem row_compare (prime residue step second entry : ℕ) {lower upper : ℕ}
    (order : lower ≤ upper) :
    rowSum prime residue step second entry lower - rowSum prime residue step second entry upper ≤
      ((upper : ℝ) - lower) / prime := by
  have nested : axis 0 lower step second ⊆ axis 0 upper step second := by
    intro number listed
    obtain ⟨positive, small, hit⟩ := mem_axis.mp listed
    exact mem_axis.mpr ⟨positive, small.trans order, hit⟩
  have diff : axis 0 upper step second \ axis 0 lower step second = axis lower upper step second := by
    ext number
    simp only [mem_sdiff, mem_axis]
    constructor
    · rintro ⟨⟨positive, bound, hit⟩, excluded⟩
      exact ⟨lt_of_not_ge fun small => excluded ⟨positive, small, hit⟩, bound, hit⟩
    · rintro ⟨above, bound, hit⟩
      exact ⟨⟨(Nat.zero_le lower).trans_lt above, bound, hit⟩, fun bad => above.not_ge bad.2.1⟩
  rw [rowSum, rowSum, ← neg_sub, ← sum_sdiff_eq_sub nested, diff, ← sum_neg_distrib]
  calc
    _ ≤ ∑ _number ∈ axis lower upper step second, 1 / (prime : ℝ) := by
      refine sum_le_sum fun number _ => ?_
      unfold delta
      split <;> linarith
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, ← Nat.cast_sub order]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (axis_card_le ..)) (Nat.cast_nonneg _)

theorem row_sandwich (prime residue step first second amount : ℕ) {base top : ℕ}
    (lower : base < top) {budget : ℝ}
    (boxes : ∀ height ≤ amount / (base + 1),
      |∑ entry ∈ axis base top step first, rowSum prime residue step second entry height| ≤ budget) :
    |∑ entry ∈ axis base top step first, rowSum prime residue step second entry (amount / entry)| ≤
      budget + ((top : ℝ) - base) *
        (((amount / (base + 1) : ℕ) : ℝ) - ((amount / top : ℕ) : ℝ)) / prime := by
  let low := amount / top
  let high := amount / (base + 1)
  let points := axis base top step first
  let terms (entry height : ℕ) := rowSum prime residue step second entry height
  have small : low ≤ high := Nat.div_le_div_left lower (Nat.succ_pos base)
  have compare (left right : ℕ → ℕ) (bounds : ∀ entry ∈ points,
      low ≤ left entry ∧ left entry ≤ right entry ∧ right entry ≤ high) :
      (∑ entry ∈ points, terms entry (left entry)) - (∑ entry ∈ points, terms entry (right entry)) ≤
        ((top : ℝ) - base) * ((high : ℝ) - low) / prime := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _entry ∈ points, ((high : ℝ) - low) / prime := by
        refine sum_le_sum fun entry listed => ?_
        obtain ⟨firstBound, middle, lastBound⟩ := bounds entry listed
        exact (row_compare prime residue step second entry middle).trans
          (div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr lastBound)
            (Nat.cast_le.mpr firstBound)) (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, ← Nat.cast_sub lower.le]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (axis_card_le ..)) (sub_nonneg.mpr (Nat.cast_le.mpr small)))
          (Nat.cast_nonneg _)
  have reach (entry : ℕ) (listed : entry ∈ points) :
      low ≤ amount / entry ∧ amount / entry ≤ high := by
    obtain ⟨above, below, _⟩ := mem_axis.mp listed
    exact ⟨Nat.div_le_div_left below (Nat.zero_le base |>.trans_lt above),
      Nat.div_le_div_left above (Nat.succ_pos base)⟩
  have firstSide := compare (fun _ => low) (fun entry => amount / entry)
    (fun entry listed => ⟨le_rfl, reach entry listed⟩)
  have lastSide := compare (fun entry => amount / entry) (fun _ => high)
    (fun entry listed => ⟨(reach entry listed).1, (reach entry listed).2, le_rfl⟩)
  have firstBox := (abs_le.mp (boxes low small)).1
  have lastBox := (abs_le.mp (boxes high le_rfl)).2
  unfold terms points low high at firstSide lastSide
  unfold low at firstBox
  unfold high at lastBox
  exact abs_le.mpr ⟨by linarith only [firstSide, firstBox], by linarith only [lastSide, lastBox]⟩

end Jacobsthal.Rectangle
