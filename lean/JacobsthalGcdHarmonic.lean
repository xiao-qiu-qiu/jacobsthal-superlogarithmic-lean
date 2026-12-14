import JacobsthalStripBudget

open Finset Real

namespace Jacobsthal.Rectangle

theorem gcd_harmonic (amount : ℕ) {step : ℕ} (positive : 0 < step) :
    (∑ left ∈ Ioc 0 (Nat.sqrt amount), (Nat.gcd left step : ℝ) / left) ≤
      (step.divisors.card : ℝ) * (1 + Real.log amount) := by
  let encode (left : ℕ) := (Nat.gcd left step, left / Nat.gcd left step)
  have recover (left : ℕ) : (encode left).1 * (encode left).2 = left :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left left step)
  calc
    _ ≤ ∑ pair ∈ step.divisors ×ˢ Ioc 0 amount, (pair.2 : ℝ)⁻¹ := by
      refine sum_le_sum_of_injOn encode ?_ ?_ ?_ (fun _ _ _ => by positivity)
      · intro first _ second _ equal
        rw [← recover first, equal, recover]
      · intro pair listed
        obtain ⟨left, present, rfl⟩ := mem_image.mp listed
        obtain ⟨above, below⟩ := mem_Ioc.mp present
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right left step, positive.ne'⟩,
          mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd above (Nat.gcd_dvd_left left step))
            (Nat.gcd_pos_of_pos_left step above),
            (Nat.div_le_self left _).trans (below.trans (Nat.sqrt_le_self amount))⟩⟩
      · intro left _
        dsimp only [encode]
        have nonzero : (Nat.gcd left step : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right left positive)).ne'
        rw [Nat.cast_div (Nat.gcd_dvd_left left step) nonzero, inv_div]
    _ = (step.divisors.card : ℝ) * segment 0 amount := by
      rw [sum_product]
      change (∑ _factor ∈ step.divisors, segment 0 amount) = _
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (segment_le amount) (Nat.cast_nonneg _)

end Jacobsthal.Rectangle
