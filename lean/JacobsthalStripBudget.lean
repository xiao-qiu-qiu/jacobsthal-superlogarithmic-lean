import JacobsthalShortAxis
import H2ANT.AnalyticTools.Summation.Abel

open Finset H2ANT.AnalyticTools.Summation

namespace Jacobsthal.Rectangle

noncomputable def segment (base top : ℕ) : ℝ :=
  ∑ entry ∈ Ioc base top, (entry : ℝ)⁻¹

theorem segment_le (top : ℕ) : segment 0 top ≤ 1 + Real.log top := by
  rcases Nat.eq_zero_or_pos top with equal | positive
  · simp [equal, segment]
  have interval : Ioc 0 top = Icc 1 top := by
    ext entry
    rw [mem_Ioc, mem_Icc]
    omega
  have high : 1 ≤ (top : ℝ) := by exact_mod_cast (show 1 ≤ top from positive)
  rw [segment, interval]
  simpa only [Nat.floor_natCast] using sum_inv_le_one_add_log high

theorem segment_width {base top : ℕ} (lower : base < top) :
    (top : ℝ) - base ≤ segment base top * top := by
  rw [segment, sum_mul]
  calc
    _ = ∑ _entry ∈ Ioc base top, (1 : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.cast_sub lower.le]
    _ ≤ _ := by
      refine sum_le_sum fun entry member => ?_
      obtain ⟨above, below⟩ := mem_Ioc.mp member
      have positive : 0 < (entry : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le base).trans_lt above)
      rw [mul_comm, ← div_eq_mul_inv, one_le_div positive]
      exact Nat.cast_le.mpr below

theorem segment_charge {top mesh : ℕ} (pos : 0 < top) (fine : 0 < mesh) :
    1 ≤ ((mesh : ℝ) + 1) * segment (cutBack top mesh) top := by
  obtain ⟨lower, _, bound⟩ := cutBack_bounds pos fine
  have charge := bound.trans (mul_le_mul_of_nonneg_left (segment_width lower) (by positivity))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr pos : 0 < (top : ℝ))
  rw [one_mul, mul_assoc]
  exact charge

theorem segment_add {base top : ℕ} (lower : base ≤ top) :
    segment 0 base + segment base top = segment 0 top :=
  sum_Ioc_consecutive (fun entry => (entry : ℝ)⁻¹) (Nat.zero_le base) lower

end Jacobsthal.Rectangle
