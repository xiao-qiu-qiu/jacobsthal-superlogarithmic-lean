import JacobsthalRoot
import JacobsthalScarcity

open Real Filter Finset

noncomputable section
namespace Jacobsthal.Effective

def height (index width : ℕ) := log width / 2 + speed index * log (log width) ^ 2

structure Window (index budget width : ℕ) (tolerance : ℝ) : Prop where
  positive : 1 ≤ budget
  wide : budget ≤ width
  lower : lengthScale (speed index) budget ≤ (width : ℝ)
  high : 200000 ≤ log width
  deep : 70 ≤ log (log width)
  logs : 1 ≤ log budget
  small : log (log budget) ^ 2 ≤ log budget / 10
  fits : log (log width) ^ 2 ≤ log width / 10
  reach : 6 ≤ speed index * log (log width)
  short : 1080 * speed index ≤ tolerance
  enough : 2164 ≤ tolerance * log (log width) ^ 2

variable {index budget width : ℕ} {tolerance : ℝ}

theorem speed_le_one (index : ℕ) : speed index ≤ 1 :=
  (div_le_one (by positivity : (0 : ℝ) < index + 1)).mpr (by simp)

theorem height_range (index width : ℕ) :
    log width / 2 ≤ height index width ∧
      height index width ≤ log width / 2 + log (log width) ^ 2 := by
  unfold height
  exact ⟨le_add_of_nonneg_right (mul_nonneg (speed_pos index).le (sq_nonneg _)),
    add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) (speed_le_one _))⟩

theorem Window.log_lower (bounds : Window index budget width tolerance) :
    2 * log budget - speed index * log (log budget) ^ 2 ≤ log width := by
  have widthPos : (0 : ℝ) < width := Nat.cast_pos.mpr (bounds.positive.trans bounds.wide)
  have below := bounds.lower
  rw [scale_exponential bounds.positive] at below
  exact (le_log_iff_exp_le widthPos).mpr below

theorem Window.center_cost (bounds : Window index budget width tolerance)
    {count : ℕ} (card : count ≤ budget) :
    (count : ℝ) / ⌈exp (height index width)⌉₊ * log width ^ 2 ≤ 1 / 64000 := by
  have budgetPos : (0 : ℝ) < budget := Nat.cast_pos.mpr bounds.positive
  have logPos : 0 < log width := by linarith only [bounds.high]
  have ordered := log_le_log (zero_lt_one.trans_le bounds.logs)
    (log_le_log budgetPos (Nat.cast_le.mpr bounds.wide))
  have paid := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg bounds.logs) ordered 2)
    (speed_pos index).le
  have extra := mul_le_mul_of_nonneg_right bounds.reach ((log_nonneg bounds.logs).trans ordered)
  have gap : 3 * log (log width) ≤ height index width - log budget := by
    unfold height
    nlinarith only [paid, extra, bounds.log_lower]
  have ratio := div_le_div₀ budgetPos.le (Nat.cast_le.mpr card : (count : ℝ) ≤ budget)
    (exp_pos (height index width)) (Nat.le_ceil _)
  calc
    _ ≤ (budget : ℝ) / exp (height index width) * log width ^ 2 :=
      mul_le_mul_of_nonneg_right ratio (sq_nonneg _)
    _ = exp (log budget - height index width + 2 * log (log width)) := by
      rw [exp_add, exp_sub, exp_log budgetPos, two_mul, exp_add, exp_log logPos, sq]
    _ ≤ exp (-log (log width)) := exp_le_exp.mpr (by linarith only [gap])
    _ ≤ 1 / 64000 := by
      rw [exp_neg, exp_log logPos, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [bounds.high])

theorem Window.large_cost (bounds : Window index budget width tolerance)
    {count large : ℕ} (card : count ≤ budget)
    (high : exp (55 / 100 * log width) ≤ (large : ℝ)) :
    (count : ℝ) * ((width : ℝ) / large + 1) / exp (99 / 100 * log width) ≤ 1 / 1000 := by
  have budgetPos : (0 : ℝ) < budget := Nat.cast_pos.mpr bounds.positive
  have widthPos := budgetPos.trans_le (Nat.cast_le.mpr bounds.wide)
  have logPos : 0 < log width := by linarith only [bounds.high]
  have price := (mul_le_of_le_one_left (sq_nonneg (log (log budget))) (speed_le_one index)).trans
    bounds.small
  have countBound : (count : ℝ) ≤ exp (53 / 100 * log width) := by
    refine (Nat.cast_le.mpr card).trans ((log_le_iff_le_exp budgetPos).mp ?_)
    linarith only [bounds.logs, bounds.log_lower, price]
  have term : (width : ℝ) / large + 1 ≤ 2 * exp (45 / 100 * log width) := by
    have fraction := div_le_div_of_nonneg_left widthPos.le (exp_pos _) high
    have rewrite : (width : ℝ) / exp (55 / 100 * log width) = exp (45 / 100 * log width) := by
      rw [show 45 / 100 * log width = log width - 55 / 100 * log width by ring,
        exp_sub, exp_log widthPos]
    rw [rewrite] at fraction
    linarith only [fraction, one_le_exp_iff.mpr (show 0 ≤ 45 / 100 * log width by positivity)]
  have numerator := mul_le_mul countBound term (by positivity) (exp_pos _).le
  refine (div_le_div_of_nonneg_right numerator (exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_div_assoc, ← exp_add, ← exp_sub,
    show 53 / 100 * log width + 45 / 100 * log width - 99 / 100 * log width =
      -(log width / 100) by ring, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith only [bounds.high, add_one_le_exp (log width / 100)]

end Jacobsthal.Effective

end

namespace Jacobsthal.Effective

def windowStart (index : ℕ) : ℕ := 4 ^ (4 ^ (64 + 6 * (index + 1)))

variable {index budget width : ℕ} {tolerance : ℝ}

private theorem tower_log {exponent value : ℕ} (large : 4 ^ exponent ≤ value) :
    (exponent : ℝ) ≤ log value := by
  have four : 1 ≤ log 4 :=
    (le_log_iff_exp_le (by norm_num)).mpr (by linarith only [exp_one_lt_d9])
  have step : (4 : ℝ) ^ exponent ≤ value := by exact_mod_cast large
  have bound := log_le_log (by positivity) step
  rw [log_pow] at bound
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) four).trans bound

theorem logs_of_start (large : windowStart index ≤ budget) :
    200000 ≤ log budget ∧ 64 + 6 * ((index : ℝ) + 1) ≤ log (log budget) ∧
      log (log budget) ^ 2 ≤ log budget / 10 := by
  let exponent := 64 + 6 * (index + 1)
  have bound : ((4 ^ exponent : ℕ) : ℝ) ≤ log budget := tower_log large
  have high : 200000 ≤ log budget := by
    refine le_trans ?_ bound
    exact_mod_cast (show 200000 ≤ 4 ^ exponent from
      (show 200000 ≤ (4 : ℕ) ^ 9 by norm_num).trans
        (Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)))
  have lower : (exponent : ℝ) ≤ log (log budget) :=
    (tower_log (le_refl (4 ^ exponent))).trans (log_le_log (by positivity) bound)
  unfold exponent at lower
  push_cast at lower
  have enough : 60 ≤ log (log budget) := by linarith only [lower, Nat.cast_nonneg (α := ℝ) index]
  have cubic := Real.pow_div_factorial_le_exp (log (log budget)) (by linarith only [enough]) 3
  rw [exp_log (by linarith only [high] : 0 < log budget)] at cubic
  norm_num [Nat.factorial] at cubic
  have price := mul_le_mul_of_nonneg_right enough (sq_nonneg (log (log budget)))
  exact ⟨high, lower, by linarith only [cubic, price]⟩

theorem window_of_start (short : 1080 * speed index ≤ tolerance)
    (large : windowStart index ≤ budget) :
    Window index budget (trialWidth index budget) tolerance := by
  obtain ⟨high, _, tiny⟩ := logs_of_start large
  have one : 1 ≤ budget := (show 0 < windowStart index by unfold windowStart; positivity).trans_le large
  have below : (budget : ℝ) ≤ lengthScale (speed index) budget := by
    rw [scale_exponential one]
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr one)).mp (by
      linarith only [high, tiny,
        mul_le_of_le_one_left (sq_nonneg (log (log budget))) (speed_le_one index)])
  have wide : budget ≤ trialWidth index budget := Nat.cast_le.mp (below.trans (Nat.le_ceil _))
  obtain ⟨big, enough, fits⟩ := logs_of_start (large.trans wide)
  have reach : 6 ≤ speed index * log (log (trialWidth index budget)) := by
    rw [speed, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [enough]
  have deep : 70 ≤ log (log (trialWidth index budget)) := by
    linarith only [enough, Nat.cast_nonneg (α := ℝ) index]
  refine ⟨one, wide, Nat.le_ceil _, big, deep, by linarith only [high], tiny, fits, reach, short, ?_⟩
  have logs : 1 ≤ log (log (trialWidth index budget)) :=
    by linarith only [enough, Nat.cast_nonneg (α := ℝ) index]
  have product := mul_le_mul_of_nonneg_right short (zero_le_one.trans logs)
  have room : 6480 ≤ tolerance * log (log (trialWidth index budget)) := by
    linarith only [product, reach]
  rw [sq, ← mul_assoc]
  exact (show (2164 : ℝ) ≤ 6480 by norm_num).trans
    (room.trans (le_mul_of_one_le_right (by linarith only [room]) logs))

theorem Window.fixed_root (window : Window index budget width tolerance) :
    ∀ (primes : Finset ℕ) (residue : ℕ → ℕ),
      (∀ p ∈ primes, Nat.Prime p) → primes.card ≤ budget → Covers primes residue width →
      ((rootSet width residue).card : ℝ) * log width ^ 2 / width ≤
        tolerance * log (log width) ^ 2 := by
  intro primes residue valid card cover
  have bound := root_bound_at window.high
  have cap : log width / 2 + speed index * log (log width) ^ 2 ≤ 60 / 100 * log width := by
    have upper := (height_range index width).2
    unfold height at upper
    linarith only [window.fits, upper]
  have pos := mul_nonneg (speed_pos index).le (sq_nonneg (log (log width)))
  refine (bound primes residue _ valid cover pos cap).trans ?_
  have fixed : log 4 * exp 1 ≤ 9 := by
    have logBound := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    exact (mul_le_mul logBound (by linarith only [exp_one_lt_d9] : exp 1 ≤ 3)
      (exp_pos _).le (by norm_num)).trans_eq (by norm_num)
  have main := mul_le_mul_of_nonneg_left fixed (add_nonneg pos (by norm_num : (0 : ℝ) ≤ 2))
  have room := mul_le_mul_of_nonneg_right window.short (sq_nonneg (log (log width)))
  have tail := window.center_cost card
  unfold height at tail
  linarith only [main, room, tail, window.enough]

end Jacobsthal.Effective
