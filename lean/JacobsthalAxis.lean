import JacobsthalRectangle

open Finset

namespace Jacobsthal.Rectangle

def axis (lower upper step residue : ℕ) : Finset ℕ :=
  (Ioc lower upper).filter fun point => point ≡ residue [MOD step]

theorem mem_axis {lower upper step residue point : ℕ} :
    point ∈ axis lower upper step residue ↔
      lower < point ∧ point ≤ upper ∧ point ≡ residue [MOD step] := by
  rw [axis, mem_filter, mem_Ioc, and_assoc]

theorem axis_image (lower upper residue : ℕ) {step : ℕ} (pos : 0 < step) :
    ∃ first : ℕ, axis lower upper step residue =
      (range (axis lower upper step residue).card).image (fun index => first + index * step) := by
  let points := axis lower upper step residue
  rcases points.eq_empty_or_nonempty with empty | present
  · refine ⟨0, ?_⟩
    change points = (range points.card).image (fun index => 0 + index * step)
    simp [empty]
  let first := points.min' present
  let count := (upper - first) / step + 1
  let term := fun index : ℕ => first + index * step
  obtain ⟨above, below, congruent⟩ := mem_axis.mp (points.min'_mem present)
  have representation : points = (range count).image term := by
    ext point
    constructor
    · intro member
      obtain ⟨_, bounded, same⟩ := mem_axis.mp member
      have start : first ≤ point := points.min'_le point member
      obtain ⟨index, equal⟩ := (Nat.modEq_iff_exists_eq_add start).mp (congruent.trans same.symm)
      rw [Nat.mul_comm step index] at equal
      refine mem_image.mpr ⟨index, mem_range.mpr (Nat.lt_succ_of_le ?_), equal.symm⟩
      exact (Nat.le_div_iff_mul_le pos).mpr (by omega)
    · intro member
      obtain ⟨index, valid, rfl⟩ := mem_image.mp member
      have bound : index * step ≤ upper - first :=
        (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_lt_succ (mem_range.mp valid))
      unfold term
      exact mem_axis.mpr ⟨by omega, by omega, Nat.add_mul_modulus_modEq_iff.mpr congruent⟩
  have injective : Function.Injective term := fun _ _ equal =>
    Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel equal)
  have size : points.card = count := by
    rw [representation, card_image_of_injective _ injective, card_range]
  refine ⟨first, ?_⟩
  change points = (range points.card).image term
  rw [size]
  exact representation

theorem axis_card_le (lower upper step residue : ℕ) :
    (axis lower upper step residue).card ≤ upper - lower := by
  rw [← Nat.card_Ioc]
  exact card_le_card (filter_subset _ _)

end Jacobsthal.Rectangle
