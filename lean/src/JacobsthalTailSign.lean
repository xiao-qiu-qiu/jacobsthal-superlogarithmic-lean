import JacobsthalDoubleSign
import JacobsthalSmallFiber

open Finset
open scoped Classical

namespace Jacobsthal.Page

variable {data : EndData} {residue : ℕ → ℕ} {point value tail width : ℕ} {side : Bool}

private theorem chosen_one {profile : Character.Profile}
    (one : profile.missing = 1) (chosen : profile.coefficient side value = 1) :
    (if profile.positiveSign side value then (1 : ℂ) else -1) = 1 := by
  by_cases sign : profile.positiveSign side value
  · simp [sign]
  · norm_num [Character.Profile.coefficient, Character.Profile.signed, one, sign] at chosen

private theorem chosen_two {profile : Character.Profile}
    (two : profile.missing = 2) (even : 2 ∣ profile.denominator)
    (chosen : profile.coefficient side value = 1) :
    (if profile.positiveSign side value then (1 : ℂ) else -1) = -1 := by
  by_cases sign : profile.positiveSign side value
  · rw [Character.Profile.coefficient, Character.Profile.signed, two,
      ite_eq_left Nat.prime_two.squarefree, Nat.prime_two.primeFactors, prod_singleton,
      profile.factor_eq value Nat.prime_two, ite_eq_left even, ite_eq_left sign] at chosen
    norm_num at chosen
  · simp [sign]

theorem Family.tail_sign (family : Family) (window : Window width) (shape : data.Parameters width)
    (member : value ∈ (law data width residue).samples)
    (avoids : point % 2 ≠ residue 2 % 2)
    (identity : data.signedValue point = oriented side ((value : ℤ) * tail))
    (divides : (family.key width).1 ∣ 2 * data.denominator)
    (cases : (family.profile data width residue).missing = 1 ∨
      (family.profile data width residue).missing = 2 ∧ 2 ∣ data.denominator)
    (chosen : (family.profile data width residue).coefficient side value = 1) :
    (family.key width).2 (tail : ZMod (family.key width).1) = 1 := by
  let profile := family.profile data width residue
  have params : data.LayerParams width residue (law data width residue) :=
    family.params residue shape (by linarith only [window.large])
  have present := Nat.pos_of_dvd_of_pos divides (Nat.mul_pos (by norm_num) shape.denominator_pos)
  have criterion : (family.key width).1 ∣ data.denominator ↔ profile.missing ∣ 1 := by
    have result := profile.missing_dvd_iff shape.denominator_pos 1
    rw [mul_one] at result
    exact result
  rcases cases with one | ⟨two, even⟩
  · have dividesBase : (family.key width).1 ∣ intersectionMod data ∅ := by
      rw [intersectionMod, prod_empty, mul_one]
      exact criterion.mpr (one ▸ dvd_refl _)
    have hit := (hit_iff params member (empty_subset _) identity).mp (by simp)
    rw [family.intersection_sign side shape.denominator_pos shape.reduced member
      (empty_subset _) dividesBase hit]
    exact chosen_one one chosen
  have missing : ¬ (family.key width).1 ∣ data.denominator := by
    rw [criterion]
    change ¬ (family.profile data width residue).missing ∣ 1
    rw [two]
    norm_num
  have inside : ({2} : Finset ℕ) ⊆ active data width residue value :=
    singleton_subset_iff.mpr (mem_union_left _
      (Nat.prime_two.mem_primeFactors even shape.denominator_pos.ne'))
  obtain ⟨first, second⟩ := active_coprime shape.denominator_pos shape.reduced member inside
  have lift : (family.key width).1 ∣ data.denominator * ∏ prime ∈ ({2} : Finset ℕ), prime := by
    rw [prod_singleton, mul_comm]
    exact divides
  have coprime := first.coprime_dvd_right lift
  have unit := residueClass_unit data residue side coprime (second.coprime_dvd_right lift)
  have sign := family.sign_value data width residue side value present unit
  obtain ⟨_, _, _, primitive, real, _⟩ := family.marked_of_positive present
  have negative := parity_sign present primitive real divides missing
  have relation := opposite_lift shape.reduced even avoids (window.two_low shape) divides
  rw [tail_lift coprime identity relation, map_mul, negative]
  have baseSign : (family.key width).2
      (residueClass (family.key width).1 data residue side value) = -1 :=
    sign.symm.trans (chosen_two two even chosen)
  rw [baseSign]
  norm_num

end Jacobsthal.Page
