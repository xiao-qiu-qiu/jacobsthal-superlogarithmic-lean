import JacobsthalHyperSplit

open Finset

namespace Jacobsthal.Rectangle

private theorem axis_classes (amount step : ℕ) (pos : 0 < step) (term : ℕ → ℝ) :
    (∑ entry ∈ Ioc 0 amount, term entry) =
      ∑ first ∈ range step, ∑ entry ∈ axis 0 amount step first, term entry := by
  have lands : ∀ entry ∈ Ioc 0 amount, entry % step ∈ range step :=
    fun entry _ => mem_range.mpr (Nat.mod_lt entry pos)
  rw [← sum_fiberwise_of_maps_to (g := fun entry => entry % step) lands term]
  refine sum_congr rfl fun first listed => sum_congr ?_ fun _ _ => rfl
  ext entry
  rw [mem_filter, mem_Ioc, mem_axis, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp listed), and_assoc]

theorem partition_hyper (prime residue step amount : ℕ) (pos : 0 < step)
    (weight : ℕ → ℕ → ℝ) (stable : ∀ left right first second : ℕ,
      left ≡ first [MOD step] → right ≡ second [MOD step] →
        weight left right = weight first second) :
    (∑ left ∈ Ioc 0 amount, ∑ right ∈ Ioc 0 (amount / left),
      weight left right * delta prime residue (left * right)) =
      ∑ first ∈ range step, ∑ second ∈ range step,
        weight first second * hyper prime residue step first second amount := by
  rw [axis_classes amount step pos]
  refine sum_congr rfl fun first _ => ?_
  calc
    _ = ∑ left ∈ axis 0 amount step first, ∑ second ∈ range step,
        ∑ right ∈ axis 0 (amount / left) step second,
          weight left right * delta prime residue (left * right) :=
      sum_congr rfl fun left _ => axis_classes (amount / left) step pos _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun second _ => ?_
      rw [hyper, partialHyper, mul_sum]
      refine sum_congr rfl fun left leftMem => ?_
      rw [rowSum, mul_sum]
      refine sum_congr rfl fun right rightMem => ?_
      rw [stable left right first second (mem_axis.mp leftMem).2.2 (mem_axis.mp rightMem).2.2]

end Jacobsthal.Rectangle
