import JacobsthalScaled
import JacobsthalFiberUnweight
import JacobsthalFiberDecay

open Real Filter

namespace Jacobsthal.Page

variable {data : EndData} {width value prime : ℕ} {residue : ℕ → ℕ} {side : Bool}

theorem Family.full_upper (family : Family) (window : Window width) (shape : data.Parameters width)
    (narrow : drift width ≤ 1 / 2) (positive : 0 < value)
    (chosen : (family.profile data width residue).coefficient side value = 1) :
    let profile := family.profile data width residue
    family.full data width residue side value ≤
      2 * width * (profile.rate * log width) * profile.law.mass value := by
  intro profile
  have rate : 0 ≤ profile.rate := sub_nonneg.mpr (family.beta_lt width).le
  have mass := profile.law.mass_nonneg value
  have den := Nat.cast_pos (α := ℝ) |>.mpr shape.denominator_pos
  have valPos := Nat.cast_pos (α := ℝ) |>.mpr positive
  obtain ⟨tick, _, upper, _, slope⟩ := family.middle window shape narrow residue side positive
  have factor : 1 - exp (-profile.rate * tick) ≤ 2 * (profile.rate * log width) := by
    linarith only [add_one_le_exp (-profile.rate * tick), mul_le_mul_of_nonneg_left upper rate]
  have large := log_natCast_nonneg width
  rw [full, slope, chosen, one_mul]
  have bound := mul_le_mul_of_nonneg_left factor (span_nonneg data width side value)
  rw [mul_sub, mul_one] at bound
  refine (mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_right
    (span_le data width side value) (by positivity))) (show 0 ≤
      profile.law.mass value * value / data.denominator by positivity)).trans_eq ?_
  field_simp

theorem floor_fiber_cost : ∀ᶠ width : ℕ in atTop,
    ∀ prime : ℕ, prime ≤ EndData.switchPoint width →
    (prime.totient : ℝ) * (log width * (floorPoint width + 1)) ≤ (width : ℝ) * flatError width := by
  filter_upwards [floor_fiber_decay] with width bound prime small
  rw [EndData.switchPoint, show (0.30 : ℝ) = 0.3 by norm_num] at small
  have extra : (prime.totient : ℝ) ≤ exp (log width ^ (0.3 : ℝ)) :=
    (Nat.le_floor_iff (exp_pos _).le).mp ((Nat.totient_le prime).trans small)
  have cost := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (by norm_num : (0 : ℝ) ≤ 2) : log width ≤ log width + 2)
    (by unfold floorPoint; positivity : 0 ≤ floorPoint width + 1)
  rw [mul_comm (prime.totient : ℝ)]
  exact (mul_le_mul cost extra (Nat.cast_nonneg _) (by
    have logPos := log_natCast_nonneg width
    unfold floorPoint
    positivity)).trans bound

end Jacobsthal.Page
