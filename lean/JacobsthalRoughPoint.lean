import JacobsthalRoughWeight
import JacobsthalTailSign

open Finset
open scoped Classical

namespace Jacobsthal.Page.Family

variable (family : Family) {width point : ℕ} {data : EndData} {residue : ℕ → ℕ}

theorem rough_nonneg (present : 0 < (family.key width).1)
    (data : EndData) (residue : ℕ → ℕ) (point : ℕ) :
    0 ≤ family.roughWeight data width residue point := by
  obtain ⟨_, _, _, _, real, _⟩ := family.marked_of_positive present
  exact sum_nonneg fun _ _ => divisorWeight_nonneg real _

theorem rough_two (window : Window width) (shape : data.Parameters width)
    (divides : (family.key width).1 ∣ 2 * data.denominator)
    (cases : (family.profile data width residue).missing = 1 ∨
      (family.profile data width residue).missing = 2 ∧ 2 ∣ data.denominator)
    (candidate : point ∈ data.positive width residue (family.profile data width residue)) :
    family.roughWeight data width residue point = 2 := by
  obtain ⟨_, sifted, value, tail, valid, chosen⟩ := mem_filter.mp candidate
  have params : data.LayerParams width residue (law data width residue) :=
    family.params residue shape (by linarith only [window.large])
  have member := params.smooth_mem sifted valid
  have positive := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
  have identity := (signed_split member valid.2.2.2.1).mp ⟨valid.1, rfl⟩
  have hit := rough_of_split window shape sifted chosen positive valid
  rw [family.rough_value member hit, tailAt_eq positive valid]
  exact divisorWeight_prime valid.2.2.2.1 (family.tail_sign window shape member
    (sifted 2 Nat.prime_two (window.two_low shape)) identity divides cases chosen)

end Jacobsthal.Page.Family
