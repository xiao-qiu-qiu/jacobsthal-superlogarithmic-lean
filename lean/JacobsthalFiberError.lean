import JacobsthalFiberLocal

open Finset Filter Real
open scoped Classical

namespace Jacobsthal.Page

theorem Family.fiber_error (family : Family) : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value prime : ℕ),
      data.Parameters width → value ∈ (law data width residue).samples →
      FiberPrime data residue prime → prime ≤ EndData.switchPoint width →
      (family.key width).1 ∣ 2 * data.denominator →
      |fiberTotal data width residue side value prime - family.full data width residue side value| ≤
        (width : ℝ) * flatError width + (width : ℝ) / value * tailError width := by
  filter_upwards [windows, family.fiber_low_error, family.high_order_error]
    with width window low high
  intro data residue side value prime shape member test small divides
  have params : data.LayerParams width residue (law data width residue) :=
    family.params residue shape (by linarith only [window.large])
  by_cases zero : (law data width residue).mass value = 0
  · rw [fiberTotal, forbiddenFiber, zero_mass_block params member zero, filter_empty,
      sum_empty, mul_zero, full, zero, zero_mul, zero_div, zero_mul, sub_zero, abs_zero]
    unfold tailError flatError
    positivity
  have nonnegative (tail : ℕ) : 0 ≤ fiberLog data width residue side value prime tail :=
    ite_nonneg (mul_nonneg (Nat.cast_nonneg _) (logWeight_nonneg width tail)) le_rfl
  have trunc := weighted_block side params (window.low_le shape) member
    (fiberLog data width residue side value prime) nonnegative window.order
  rw [test.total_eq side params (window.low_le shape) member] at trunc
  have bound := truncated_error (active data width residue value) (cutOrder width)
    (fiberActual data width residue side value prime) (family.piece data width residue side value)
    (fiberTotal data width residue side value prime) trunc
  rw [family.full_sum side shape.denominator_pos shape.reduced member zero] at bound
  exact bound.trans (add_le_add (low data residue side value prime shape member test small divides)
    (high data residue side value shape member))

end Jacobsthal.Page
