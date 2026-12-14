import JacobsthalAxis

open Finset

namespace Jacobsthal.Rectangle

theorem row_class (amount entry : ℕ) {step left : ℕ} (positive : 0 < step) (pos : 0 < left) :
    (((Ioc 0 (amount / left)).filter fun right => left * right ≡ entry [MOD step]).card : ℝ) ≤
      (amount : ℝ) / step * ((Nat.gcd left step : ℝ) / left) + 1 := by
  let period := step / Nat.gcd step left
  let count := amount / left / period
  let points := (Ioc 0 (amount / left)).filter fun right => left * right ≡ entry [MOD step]
  have size : points.card ≤ count + 1 := by
    refine (card_le_card_of_injOn (t := range (count + 1)) (fun right => right / period)
      ?_ ?_).trans (card_range _).le
    · intro right listed
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Ioc.mp (mem_filter.mp listed).1).2))
    · intro first firstMem second secondMem quotient
      have same : first % period = second % period :=
        Nat.ModEq.cancel_left_div_gcd positive
          ((mem_filter.mp firstMem).2.trans (mem_filter.mp secondMem).2.symm)
      exact (Nat.mod_add_div first period).symm.trans
        ((congrArg₂ (· + ·) same (congrArg (period * ·) quotient)).trans
          (Nat.mod_add_div second period))
  have exactStep : period * Nat.gcd step left = step :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left step left)
  have bounded : count * period * left ≤ amount :=
    (Nat.mul_le_mul_right left (Nat.div_mul_le_self (amount / left) period)).trans
      (Nat.div_mul_le_self amount left)
  have scaled : count * (step * left) ≤ amount * Nat.gcd left step := by
    calc
      _ = count * (period * Nat.gcd step left * left) := by rw [exactStep]
      _ = count * period * left * Nat.gcd step left := by ring
      _ ≤ amount * Nat.gcd step left := Nat.mul_le_mul_right _ bounded
      _ = _ := by rw [Nat.gcd_comm step left]
  have divisorPos : 0 < (step : ℝ) * left :=
    mul_pos (Nat.cast_pos.mpr positive) (Nat.cast_pos.mpr pos)
  refine (Nat.cast_le (α := ℝ) |>.mpr size).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  refine add_le_add ?_ le_rfl
  rw [div_mul_div_comm, le_div_iff₀ divisorPos]
  exact_mod_cast scaled

end Jacobsthal.Rectangle
