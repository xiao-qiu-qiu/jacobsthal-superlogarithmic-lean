import JacobsthalAxis
import JacobsthalDivisorSwap
import JacobsthalGcdClass
import JacobsthalGcdHarmonic
import H2ANT.AnalyticTools.Summation.Abel

open Finset

namespace Jacobsthal.Rectangle

private theorem short_divisors {number amount : ℕ} (below : number ≤ amount) :
    (number.divisors.card : ℝ) ≤ 2 * ∑ left ∈ number.divisors,
      if left ≤ Nat.sqrt amount then (1 : ℝ) else 0 := by
  let test (left : ℕ) : ℝ := if left ≤ Nat.sqrt amount then 1 else 0
  have pair (left : ℕ) (member : left ∈ number.divisors) :
      1 ≤ test left + test (number / left) := by
    by_cases first : left ≤ Nat.sqrt amount
    · simp only [test, ite_eq_left first]
      exact le_add_of_nonneg_right (ite_nonneg zero_le_one le_rfl)
    have second : number / left ≤ Nat.sqrt amount := by
      by_contra outside
      have large := (Nat.lt_succ_sqrt amount).trans_le
        (Nat.mul_le_mul (lt_of_not_ge first) (lt_of_not_ge outside))
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp member).1] at large
      exact large.not_ge below
    simp [test, first, second]
  calc
    _ = ∑ _left ∈ number.divisors, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ left ∈ number.divisors, (test left + test (number / left)) := sum_le_sum pair
    _ = 2 * ∑ left ∈ number.divisors, test left := by
      rw [sum_add_distrib, Nat.sum_div_divisors number test, two_mul]

theorem divisor_short (amount entry step : ℕ) :
    (∑ number ∈ axis 0 amount step entry, (number.divisors.card : ℝ)) ≤
      2 * ∑ left ∈ Ioc 0 (Nat.sqrt amount),
        (((Ioc 0 (amount / left)).filter fun right => left * right ≡ entry [MOD step]).card : ℝ) := by
  have bound (number : ℕ) (member : number ∈ axis 0 amount step entry) :=
    short_divisors (mem_axis.mp member).2.1
  refine (sum_le_sum bound).trans ?_
  rw [← mul_sum]
  apply le_of_eq
  congr 1
  let weight (left number : ℕ) : ℝ :=
    if left ≤ Nat.sqrt amount then (if number ≡ entry [MOD step] then 1 else 0) else 0
  calc
    _ = ∑ number ∈ Ioc 0 amount, ∑ left ∈ number.divisors, weight left number := by
      rw [axis, sum_filter]
      refine sum_congr rfl fun number _ => ?_
      by_cases hit : number ≡ entry [MOD step] <;> simp [weight, hit]
    _ = ∑ left ∈ Ioc 0 amount, ∑ right ∈ Ioc 0 (amount / left), weight left (left * right) :=
      divisor_swap amount weight
    _ = _ := by
      have short : Ioc 0 (Nat.sqrt amount) =
          (Ioc 0 amount).filter fun left => left ≤ Nat.sqrt amount := by
        ext left
        rw [mem_filter, mem_Ioc, mem_Ioc]
        exact ⟨fun listed => ⟨⟨listed.1, listed.2.trans (Nat.sqrt_le_self _)⟩, listed.2⟩,
          fun listed => ⟨listed.1.1, listed.2⟩⟩
      rw [short, sum_filter]
      refine sum_congr rfl fun left _ => ?_
      by_cases inside : left ≤ Nat.sqrt amount
      · simp only [weight, ite_eq_left inside, sum_boole]
      · simp [weight, inside]

theorem divisor_class (amount entry : ℕ) {step : ℕ} (positive : 0 < step) :
    (∑ number ∈ axis 0 amount step entry, (number.divisors.card : ℝ)) ≤
      2 * ((amount : ℝ) / step * (step.divisors.card : ℝ) * (1 + Real.log amount) +
        (Nat.sqrt amount : ℝ)) := by
  refine (divisor_short amount entry step).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have rowBound (left : ℕ) (listed : left ∈ Ioc 0 (Nat.sqrt amount)) :=
    row_class amount entry positive (mem_Ioc.mp listed).1
  refine (sum_le_sum rowBound).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.sub_zero,
    mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (gcd_harmonic amount positive) (by positivity)) le_rfl

end Jacobsthal.Rectangle
