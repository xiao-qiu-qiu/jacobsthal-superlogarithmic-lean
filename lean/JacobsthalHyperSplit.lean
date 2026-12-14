import JacobsthalAxisBox

open Finset

namespace Jacobsthal.Rectangle

noncomputable def partialHyper (prime residue step first second amount top : ℕ) : ℝ :=
  ∑ entry ∈ axis 0 top step first, rowSum prime residue step second entry (amount / entry)

noncomputable def hyper (prime residue step first second amount : ℕ) : ℝ :=
  partialHyper prime residue step first second amount amount

private theorem axis_prefix (step residue : ℕ) {top amount : ℕ} (bound : top ≤ amount) :
    axis 0 top step residue = (axis 0 amount step residue).filter fun entry => entry ≤ top := by
  ext entry
  rw [mem_filter, mem_axis, mem_axis]
  exact ⟨fun hit => ⟨⟨hit.1, hit.2.1.trans bound, hit.2.2⟩, hit.2.1⟩,
    fun hit => ⟨hit.1.1, hit.2, hit.1.2.2⟩⟩

private theorem partial_layout (prime residue step first second : ℕ) {amount top : ℕ}
    (bound : top ≤ amount) :
    partialHyper prime residue step first second amount top =
      ∑ left ∈ axis 0 amount step first, ∑ right ∈ axis 0 amount step second,
        if left ≤ top ∧ left * right ≤ amount then delta prime residue (left * right) else 0 := by
  rw [partialHyper, axis_prefix step first bound, sum_filter]
  refine sum_congr rfl fun left listed => ?_
  by_cases inside : left ≤ top
  · have positive := (mem_axis.mp listed).1
    rw [ite_eq_left inside, rowSum, axis_prefix step second (Nat.div_le_self amount left), sum_filter]
    refine sum_congr rfl fun right _ => ?_
    simp only [Nat.le_div_iff_mul_le positive, Nat.mul_comm right left, and_iff_right inside]
  · simp [inside]

private theorem square_layout (prime residue step first second : ℕ) {amount top : ℕ}
    (bound : top ≤ amount) :
    (∑ entry ∈ axis 0 top step first, rowSum prime residue step second entry top) =
      ∑ left ∈ axis 0 amount step first, ∑ right ∈ axis 0 amount step second,
        if left ≤ top ∧ right ≤ top then delta prime residue (left * right) else 0 := by
  rw [axis_prefix step first bound, sum_filter]
  refine sum_congr rfl fun left _ => ?_
  by_cases inside : left ≤ top
  · rw [ite_eq_left inside, rowSum, axis_prefix step second bound, sum_filter]
    simp only [and_iff_right inside]
  · simp [inside]

theorem hyper_split (prime residue step first second amount : ℕ) :
    let root := Nat.sqrt amount
    hyper prime residue step first second amount =
      partialHyper prime residue step first second amount root +
      partialHyper prime residue step second first amount root -
      ∑ entry ∈ axis 0 root step first, rowSum prime residue step second entry root := by
  intro root
  have bound : root ≤ amount := Nat.sqrt_le_self amount
  rw [hyper, partial_layout prime residue step first second (le_refl amount),
    partial_layout prime residue step first second bound,
    partial_layout prime residue step second first bound,
    square_layout prime residue step first second bound]
  conv_rhs =>
    lhs
    rhs
    rw [sum_comm]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun left listed => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun right _ => ?_
  simp only [Nat.mul_comm right left, and_iff_right (mem_axis.mp listed).2.1]
  by_cases firstShort : left ≤ root <;> by_cases secondShort : right ≤ root
  · have inside := (Nat.mul_le_mul firstShort secondShort).trans (Nat.sqrt_le amount)
    simp [firstShort, secondShort, inside]
  · simp [firstShort, secondShort]
  · simp [firstShort, secondShort]
  · have outside : amount < left * right :=
      (Nat.lt_succ_sqrt amount).trans_le (Nat.mul_le_mul (lt_of_not_ge firstShort)
        (lt_of_not_ge secondShort))
    simp [firstShort, secondShort, outside.not_ge]

end Jacobsthal.Rectangle
