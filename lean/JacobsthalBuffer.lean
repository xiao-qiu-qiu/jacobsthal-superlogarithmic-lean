import JacobsthalAllowance

open Filter Real

namespace Jacobsthal.Page

theorem Family.buffer_bound (family : Family) : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ), data.Parameters width →
      let profile := family.profile data width residue
      0 < profile.conductor → profile.conductor ∣ 2 * data.denominator →
        1 ≤ buffer width * (profile.rate * log width) := by
  obtain ⟨gap, positive, separation⟩ := family.gap
  filter_upwards [log_budget_limit.eventually_ge_atTop 1,
    log_budget_limit.eventually_ge_atTop (2 / gap)] with width large enough data residue shape
  let profile := family.profile data width residue
  change 0 < profile.conductor → profile.conductor ∣ 2 * data.denominator →
    1 ≤ buffer width * (profile.rate * log width)
  intro present divides
  have one : 1 ≤ (profile.conductor : ℝ) :=
    by exact_mod_cast (show 1 ≤ profile.conductor from present)
  have size : (profile.conductor : ℝ) ≤ 2 * (data.denominator : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (by norm_num) shape.denominator_pos) divides
  have height : (data.denominator : ℝ) ≤ buffer width :=
    shape.height.trans (exp_le_exp.mpr
      (rpow_le_rpow_of_exponent_le large (by norm_num : (0.04 : ℝ) ≤ 0.05)))
  have root : √(profile.conductor : ℝ) ≤ 2 * buffer width :=
    (sqrt_le_self_iff.mpr (Or.inr one)).trans
      (size.trans (mul_le_mul_of_nonneg_left height (by norm_num)))
  have rootPos := sqrt_pos_of_pos (zero_lt_one.trans_le one)
  have lower : gap / √(profile.conductor : ℝ) ≤ profile.rate :=
    separation data width residue present
  have ratePos := (div_pos positive rootPos).trans_le lower
  have scaled := ((div_le_iff₀ rootPos).mp lower).trans
    (mul_le_mul_of_nonneg_left root ratePos.le)
  have total := ((div_le_iff₀ positive).mp enough).trans
    (mul_le_mul_of_nonneg_left scaled (log_natCast_nonneg width))
  calc
    1 = 2 / (2 : ℝ) := by norm_num
    _ ≤ log width * (profile.rate * (2 * buffer width)) / 2 :=
      div_le_div_of_nonneg_right total (by norm_num)
    _ = buffer width * (profile.rate * log width) := by ring

end Jacobsthal.Page
