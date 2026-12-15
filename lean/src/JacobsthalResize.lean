import JacobsthalDoubleSign
import JacobsthalPsiAP

open Real H2ANT.PrimeDistribution

namespace Jacobsthal.Page

private theorem limit_near {level : ℝ} (large : 1 ≤ level) :
    ∃ index : ℕ, exp level ≤ limitAt index ∧ limitAt index ≤ exp (2 * level) := by
  let height := level ^ (2.5 : ℝ)
  let index := ⌈exp height⌉₊
  have high : 1 ≤ height := one_le_rpow large (by norm_num)
  have lower : exp height ≤ (index : ℝ) := Nat.le_ceil _
  have positive := (exp_pos _).trans_le lower
  have logs : height ≤ log index := (le_log_iff_exp_le positive).mpr lower
  have double : 2 ≤ exp height := by linarith only [high, add_one_le_exp height]
  have upper : log index ≤ 2 * height := by
    rw [log_le_iff_le_exp positive, two_mul, exp_add]
    refine (Nat.ceil_lt_add_one (exp_pos height).le).le.trans ?_
    nlinarith only [double]
  have identity : height ^ (0.4 : ℝ) = level := by
    rw [show height = level ^ (2.5 : ℝ) by rfl, ← rpow_mul (zero_le_one.trans large),
      show (2.5 : ℝ) * 0.4 = 1 by norm_num, rpow_one]
  refine ⟨index, le_trans (exp_le_exp.mpr ?_) (le_max_right _ _), max_le ?_ ?_⟩
  · exact identity.ge.trans (rpow_le_rpow (zero_le_one.trans high) logs (by norm_num))
  · linarith only [large, add_one_le_exp (2 * level)]
  · apply exp_le_exp.mpr
    refine (rpow_le_rpow (log_natCast_nonneg _) upper (by norm_num : (0 : ℝ) ≤ 0.4)).trans ?_
    rw [mul_rpow (by norm_num) (zero_le_one.trans high), identity]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans large)
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0.4 : ℝ) ≤ 1)

theorem resize (width : ℕ) {level : ℝ} (large : 1 ≤ level) :
    ∃ index : ℕ, min (limitAt width) (exp level) ≤ limitAt index ∧
      limitAt index ≤ limitAt width ∧ limitAt index ≤ exp (2 * level) := by
  obtain ⟨index, lower, upper⟩ := limit_near large
  rcases le_total (limitAt width) (limitAt index) with small | big
  · exact ⟨width, min_le_left _ _, le_rfl, small.trans upper⟩
  · exact ⟨index, (min_le_right _ _).trans lower, big, upper⟩

namespace Family

variable (family : Family) {index width : ℕ}

theorem preserve (present : 0 < (family.key width).1)
    (small : limitAt index ≤ limitAt width)
    (fits : ((family.key width).1 : ℝ) ≤ limitAt index) :
    family.key index = family.key width ∧ family.beta index = family.beta width := by
  obtain ⟨inst, _, bounded, _, _, nonprincipal, _, _, inside, zero⟩ :=
    family.marked_of_positive present
  have high : 2 ≤ limitAt index := le_max_left _ _
  have transfer : strip (limitAt index) family.radius (family.beta width) := by
    simp only [strip, Complex.ofReal_im, abs_zero, zero_add, Complex.ofReal_re] at inside ⊢
    refine le_trans (sub_le_sub_left ?_ 1) inside
    exact div_le_div_of_nonneg_left family.positive.le (log_pos (by linarith only [high]))
      (log_le_log (by linarith only [high]) (by linarith only [small]))
  have first := (family.picked index).locate fits nonprincipal transfer zero
  have second := (family.picked width).locate bounded nonprincipal inside zero
  exact ⟨first.1.symm.trans second.1, Complex.ofReal_injective first.2.1.symm⟩

theorem local_theta :
    ∃ speed constant : ℝ, 0 < speed ∧ 0 < constant ∧
      ∀ {width modulus number : ℕ} [NeZero modulus] {level size endpoint : ℝ},
      0 < (family.key width).1 → ((family.key width).1 : ℝ) ≤ exp level →
      1 ≤ level → exp 1 ≤ size → 2 * level ≤ family.speed * √(log size) →
      (modulus : ℝ) ≤ limitAt width → (modulus : ℝ) ≤ exp level →
      Nat.Coprime number modulus → 1 ≤ endpoint → endpoint ≤ size →
      |thetaAP endpoint modulus number - family.mainTerm width modulus number endpoint| ≤
        constant * remainder speed size := by
  obtain ⟨speed, constant, positive, pos, bound⟩ := family.theta_estimate
  refine ⟨speed, constant, positive, pos, ?_⟩
  intro width modulus number inst level size endpoint present fits high large short original
    localSize coprime above below
  obtain ⟨index, lower, smaller, upper⟩ := resize width high
  obtain ⟨_, _, bounded, _⟩ := family.marked_of_positive present
  obtain ⟨same, equal⟩ := family.preserve present smaller ((le_min bounded fits).trans lower)
  have result := bound large (upper.trans (exp_le_exp.mpr short))
    ((le_min original localSize).trans lower) coprime above below
  unfold mainTerm symbol at result
  rw [same, equal] at result
  exact result

end Family

end Jacobsthal.Page
