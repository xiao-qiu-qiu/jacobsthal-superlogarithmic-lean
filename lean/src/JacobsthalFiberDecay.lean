import JacobsthalBlockError

open Real Filter Finset

namespace Jacobsthal.Page

theorem analytic_fiber_decay {speed constant : ℝ} (speedPos : 0 < speed) (pos : 0 < constant) :
    ∀ᶠ width : ℕ in atTop,
      4 * exp (log width ^ (0.16 : ℝ)) * (constant * remainder speed (cap width)) *
        exp (log width ^ (0.3 : ℝ)) ≤ (width : ℝ) * flatError width := by
  have half := half_pos speedPos
  filter_upwards [analytic_decay half pos, window_region half, windows]
    with width decay region window
  have large : 1 ≤ log width := by linarith only [window.large]
  have budget : log width ^ (0.3 : ℝ) ≤ speed / 2 * √(log (cap width)) :=
    (rpow_le_rpow_of_exponent_le large (by norm_num : (0.3 : ℝ) ≤ 0.4)).trans
      (exp_le_exp.mp ((le_max_right (2 : ℝ) _).trans region))
  have bound : remainder speed (cap width) * exp (log width ^ (0.3 : ℝ)) ≤
      remainder (speed / 2) (cap width) := by
    unfold remainder
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [budget]))
      ((exp_pos _).le.trans window.size)
  rw [flatError, mul_assoc, mul_assoc constant]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound pos.le)
    (by positivity : 0 ≤ 4 * exp (log width ^ (0.16 : ℝ)))).trans decay

private theorem fiber_budget : ∀ᶠ width : ℕ in atTop,
    4 * log width ^ (0.3 : ℝ) ≤ log width ^ (0.35 : ℝ) := by
  have grows : Tendsto (fun width : ℕ => log width ^ (0.05 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.05)).comp log_budget_limit
  filter_upwards [log_budget_limit.eventually_gt_atTop 0, grows.eventually_ge_atTop 4]
    with width positive enough
  refine (mul_le_mul_of_nonneg_right enough (rpow_nonneg positive.le (0.3 : ℝ))).trans_eq ?_
  rw [← rpow_add positive, show (0.05 : ℝ) + 0.3 = 0.35 by norm_num]

theorem floor_fiber_decay : ∀ᶠ width : ℕ in atTop,
    (log width + 2) * (floorPoint width + 1) * exp (log width ^ (0.3 : ℝ)) ≤
      (width : ℝ) * flatError width := by
  have tiny := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.3)).tendsto_div_nhds_zero
  filter_upwards [windows, fiber_budget, log_budget_limit.eventually (tiny.eventually_le_const
    zero_lt_one)] with width window saving slow
  have high : 4 ≤ log width := by linarith only [window.large]
  have positive : 0 < log width := by linarith only [high]
  have bottom : 1 ≤ floorPoint width :=
    (one_le_exp_iff.mpr (by linarith only [high] : 0 ≤ 90 / 100 * log width)).trans window.low
  have cost : log (log width) ≤ log width ^ (0.3 : ℝ) :=
    (div_le_one (rpow_pos_of_pos positive _)).mp slow
  have fixed := log_le_log (by norm_num : (0 : ℝ) < 4) high
  unfold flatError
  calc
    _ ≤ (2 * log width) * (2 * floorPoint width) * exp (log width ^ (0.3 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [high])
        (by linarith only [bottom]) (by linarith only [bottom]) (by positivity)) (exp_pos _).le
    _ = (width : ℝ) * exp (log 4 + log (log width) + -(log width ^ (0.35 : ℝ)) +
        log width ^ (0.3 : ℝ)) := by
      rw [exp_add, exp_add, exp_add, exp_log (by norm_num : (0 : ℝ) < 4), exp_log positive, floorPoint]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [fixed, cost, saving])) (Nat.cast_nonneg width)

private theorem fiber_product {width value : ℕ} {data : EndData} {residue : ℕ → ℕ}
    (shape : data.Parameters width) (high : 16 ≤ log width)
    {part : Finset ℕ} (member : part ∈ smallParts (active data width residue value) width) :
    ((∏ prime ∈ part, prime : ℕ) : ℝ) ≤ exp (log width ^ (0.16 : ℝ)) := by
  have positive : 0 < log width := by linarith only [high]
  have params : data.LayerParams width residue (law data width residue) :=
    ⟨shape.toGeometry, shape.reduced, ((log_pos_iff (Nat.cast_nonneg width)).mp positive).le,
      rfl, pool_iff data width residue, high⟩
  obtain ⟨inside, short⟩ := mem_smallParts.mp member
  have size : (part.card : ℝ) ≤ log width ^ (0.06 : ℝ) :=
    (Nat.le_floor_iff (rpow_nonneg positive.le _)).mp short
  have bound (prime : ℕ) (belongs : prime ∈ part) : (prime : ℝ) ≤ exp (log width ^ (0.1 : ℝ)) :=
    (Nat.le_floor_iff (exp_pos _).le).mp ((active_small params (inside belongs)).trans_eq shape.low_eq)
  rw [Nat.cast_prod]
  refine (prod_le_prod₀ (s := part) (g := fun _ => exp (log width ^ (0.1 : ℝ)))
    (fun prime _ => Nat.cast_nonneg prime) bound).trans ?_
  rw [prod_const, ← exp_nat_mul, exp_le_exp]
  refine (mul_le_mul_of_nonneg_right size (rpow_nonneg positive.le _)).trans_eq ?_
  rw [← rpow_add positive, show (0.06 : ℝ) + 0.1 = 0.16 by norm_num]

theorem fiber_size : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ) (value prime : ℕ), data.Parameters width →
      prime ≤ EndData.switchPoint width →
      ∀ part ∈ smallParts (active data width residue value) width,
        ((intersectionMod data part * prime : ℕ) : ℝ) ≤ limitAt width := by
  filter_upwards [log_budget_limit.eventually_ge_atTop 16, fiber_budget]
    with width high saving data residue value prime shape small part member
  have large : 1 ≤ log width := by linarith only [high]
  rw [EndData.switchPoint, show (0.30 : ℝ) = 0.3 by norm_num] at small
  have primeBound : (prime : ℝ) ≤ exp (log width ^ (0.3 : ℝ)) :=
    (Nat.le_floor_iff (exp_pos _).le).mp small
  have bound := mul_le_mul shape.height (fiber_product shape high member)
    (Nat.cast_nonneg _) (exp_pos _).le
  refine le_trans ?_ (le_max_right (2 : ℝ) (exp (log width ^ (0.4 : ℝ))))
  rw [intersectionMod, Nat.cast_mul, Nat.cast_mul]
  refine (mul_le_mul bound primeBound (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [saving, rpow_nonneg (zero_le_one.trans large) (0.3 : ℝ),
    rpow_le_rpow_of_exponent_le large (by norm_num : (0.04 : ℝ) ≤ 0.3),
    rpow_le_rpow_of_exponent_le large (by norm_num : (0.16 : ℝ) ≤ 0.3),
    rpow_le_rpow_of_exponent_le large (by norm_num : (0.35 : ℝ) ≤ 0.4)]

end Jacobsthal.Page
