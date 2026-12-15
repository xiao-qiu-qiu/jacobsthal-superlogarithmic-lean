import JacobsthalAxis

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Rectangle

def delta (prime residue number : ℕ) : ℝ :=
  (if number ≡ residue [MOD prime] then 1 else 0) - 1 / (prime : ℝ)

def rowSum (prime residue step second entry bound : ℕ) :=
  ∑ other ∈ axis 0 bound step second, delta prime residue (entry * other)

theorem delta_sum (prime residue first second step width height : ℕ) :
    (∑ left ∈ range width, ∑ right ∈ range height,
      delta prime residue ((first + left * step) * (second + right * step))) =
    ((matchingPairs prime first second step residue width height).card : ℝ) -
      (width : ℝ) * height / prime := by
  rw [← sum_product']
  unfold delta matchingPairs
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_product, card_range, card_range, Nat.cast_mul, mul_one, ← mul_div_assoc, mul_one]

theorem axis_delta (lower upper step first second height prime residue : ℕ) (positive : 0 < step) :
    ∃ start last : ℕ,
      (∀ index < (axis lower upper step first).card,
        0 < start + index * step ∧ start + index * step ≤ upper) ∧
      (∑ entry ∈ axis lower upper step first, rowSum prime residue step second entry height) =
        ((matchingPairs prime start last step residue (axis lower upper step first).card
          (axis 0 height step second).card).card : ℝ) -
          ((axis lower upper step first).card : ℝ) * (axis 0 height step second).card / prime := by
  obtain ⟨start, left⟩ := axis_image lower upper first positive
  obtain ⟨last, right⟩ := axis_image 0 height second positive
  refine ⟨start, last, ?_, ?_⟩
  · intro index included
    have listed := mem_image_of_mem (fun entry => start + entry * step) (mem_range.mpr included)
    rw [← left, mem_axis] at listed
    exact ⟨(Nat.zero_le _).trans_lt listed.1, listed.2.1⟩
  have injective (origin length : ℕ) :
      Set.InjOn (fun entry => origin + entry * step) (range length) := by
    intro one _ two _ equal
    exact Nat.eq_of_mul_eq_mul_right positive (Nat.add_left_cancel equal)
  rw [← delta_sum]
  conv_lhs => rw [left, sum_image (injective _ _)]
  refine sum_congr rfl fun entry _ => ?_
  conv_lhs => rw [rowSum, right, sum_image (injective _ _)]

variable {prime residue step : ℕ} [Fact prime.Prime]

theorem axis_box (lower upper first second height : ℕ) (target : ¬prime ∣ residue)
    (stride : ¬prime ∣ step) :
    |∑ entry ∈ axis lower upper step first, rowSum prime residue step second entry height| ≤
      ((upper : ℝ) / prime + 1) * cost prime + ((upper : ℝ) / prime) * ((height : ℝ) / prime) := by
  have positive : 0 < step := Nat.pos_of_ne_zero fun zero => stride (by simp [zero])
  obtain ⟨start, last, inside, equal⟩ :=
    axis_delta lower upper step first second height prime residue positive
  have left := (axis_card_le lower upper step first).trans (Nat.sub_le upper lower)
  have right := (axis_card_le 0 height step second).trans (Nat.sub_le height 0)
  rw [equal]
  refine (integer_rectangle last (axis 0 height step second).card target stride inside).trans ?_
  have pos : 0 ≤ cost prime := by unfold cost; positivity
  exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr left) (Nat.cast_nonneg _)) le_rfl) pos)
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr right) (Nat.cast_nonneg _)) (by positivity))

end Jacobsthal.Rectangle
