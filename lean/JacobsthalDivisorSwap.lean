import Mathlib

open Finset

namespace Jacobsthal.Rectangle

theorem divisor_swap (amount : ℕ) (weight : ℕ → ℕ → ℝ) :
    (∑ number ∈ Ioc 0 amount, ∑ divisor ∈ number.divisors, weight divisor number) =
      ∑ left ∈ Ioc 0 amount, ∑ right ∈ Ioc 0 (amount / left), weight left (left * right) := by
  trans ∑ number ∈ Ioc 0 amount, ∑ divisor ∈ Ioc 0 amount,
    if divisor ∣ number then weight divisor number else 0
  · refine sum_congr rfl fun number member => ?_
    obtain ⟨positive, bounded⟩ := mem_Ioc.mp member
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext divisor
    rw [mem_filter, mem_Ioc, Nat.mem_divisors]
    constructor
    · exact fun divides => ⟨⟨Nat.pos_of_dvd_of_pos divides.1 positive,
        (Nat.le_of_dvd positive divides.1).trans bounded⟩, divides.1⟩
    · exact fun listed => ⟨listed.2, positive.ne'⟩
  rw [sum_comm]
  refine sum_congr rfl fun left member => ?_
  have positive := (mem_Ioc.mp member).1
  rw [← sum_filter]
  symm
  refine sum_nbij' (fun right => left * right) (fun number => number / left) ?_ ?_ ?_ ?_ ?_
  · intro right listed
    obtain ⟨above, below⟩ := mem_Ioc.mp listed
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos positive above,
      (Nat.mul_le_mul_left left below).trans (Nat.mul_div_le amount left)⟩,
      dvd_mul_right left right⟩
  · intro number listed
    obtain ⟨inside, divides⟩ := mem_filter.mp listed
    obtain ⟨above, below⟩ := mem_Ioc.mp inside
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd above divides) positive,
      Nat.div_le_div_right below⟩
  · exact fun right _ => Nat.mul_div_cancel_left right positive
  · exact fun _ listed => Nat.mul_div_cancel' (mem_filter.mp listed).2
  · exact fun _ _ => rfl

end Jacobsthal.Rectangle
