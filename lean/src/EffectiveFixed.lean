import EffectiveRecipe
import EffectiveInitial
import EffectiveUniform
import JacobsthalConcrete

open Filter Real Finset

namespace Jacobsthal.Effective

open Signed.Boundary

theorem Window.fixed_scale {index budget width : ℕ} {tolerance : ℝ}
    (window : Window index budget width tolerance) (family : Page.Family) :
    ∀ data : EndData, data.Parameters width → (family.key width).1 ∣ 2 * data.denominator →
      exp (99 / 100 * log width) ≤ (1 - family.beta width) * width := by
  intro data shape divides
  have high : 1 ≤ log width := by linarith only [window.high]
  have large : (0 : ℝ) < width := Nat.cast_pos.mpr (window.positive.trans window.wide)
  have margin : log 16384 ≤ log width ^ (0.04 : ℝ) := by
    have base : log 16384 ≤ 10 := by
      rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, log_pow]
      norm_num
      linarith only [log_two_lt_d9]
    rw [rpow_def_of_pos (zero_lt_one.trans_le high)]
    refine base.trans (le_trans ?_ (exp_le_exp.mpr
      (show 1 + 1 + 0.8 ≤ log (log width) * 0.04 by linarith only [window.deep])))
    rw [exp_add, exp_add]
    have step : 2.7 ≤ exp 1 := by linarith only [exp_one_gt_d9]
    exact (show (10 : ℝ) ≤ 2.7 * 2.7 * (0.8 + 1) by norm_num).trans
      (mul_le_mul (mul_self_le_mul_self (by norm_num) step) (add_one_le_exp _) (by norm_num)
        (by positivity))
  have root : 300 ≤ √(log width) :=
    (le_sqrt (by norm_num) (by linarith only [high])).mpr (by linarith only [window.high])
  have reach : 300 * log width ^ (0.04 : ℝ) ≤ log width := by
    have upper : log width ^ (0.04 : ℝ) ≤ √(log width) := by
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le high (by norm_num)
    exact (mul_le_mul root upper (by positivity) (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by linarith only [high]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (family.separation_at high margin data shape divides).2 (Nat.cast_nonneg width))
  calc
    _ ≤ exp (-3 * log width ^ (0.04 : ℝ) + log width) :=
      exp_le_exp.mpr (by linarith only [reach])
    _ = _ := by rw [exp_add, exp_log large]

def Controlled (tolerance : ℝ) (width : ℕ) : Prop :=
  ∀ (index budget : ℕ), Window index budget width tolerance → jacobsthal budget ≤ width

structure Cutoffs where
  center : ℕ
  layer : ℕ
  fibers : ℕ

def Cutoffs.floor (cuts : Cutoffs) := max cuts.center (max cuts.layer cuts.fibers)

def Cutoffs.Valid (cuts : Cutoffs) (depth : ℕ) : Prop :=
  (∀ width ≥ cuts.center, CenterAt (speed depth) width) ∧
  ∃ index : ℕ, (∃ family : Page.Family, family.radius = speed index) ∧
    ∀ family : Page.Family, family.radius = speed index →
      (∀ width ≥ cuts.layer, family.LayerAt width) ∧ (∀ width ≥ cuts.fibers, family.EndAt width)

def rateIndex (depth : ℕ) := 1080 * (depth + 1)

theorem rate_fits (depth : ℕ) : 1080 * speed (rateIndex depth) ≤ speed depth := by
  unfold speed rateIndex
  push_cast
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem cutoffs_exist : ∃ cuts : Cutoffs, cuts.Valid Recipe.depth := by
  obtain ⟨_, data⟩ := Linear.concrete
  obtain ⟨_, inputs⟩ := data.natural_inputs.exists
  obtain ⟨pos, chooseCenter⟩ := fixed_center inputs.1 inputs.2
  let tolerance := rootTolerance trimTolerance
  have small : speed Recipe.depth ≤ tolerance := by
    rw [Recipe.depth_eq]
    have high : 1 / tolerance ≤ (⌈1 / tolerance⌉₊ : ℝ) + 1 :=
      (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
    rw [speed, div_le_iff₀ (by positivity), mul_comm tolerance]
    exact (div_le_iff₀ pos).mp high
  obtain ⟨first, choose⟩ := eventually_atTop.mp chooseCenter
  obtain ⟨index, family, radius⟩ := Page.rational_families.exists
  obtain ⟨second, third, uniform⟩ := family.uniform_estimates
  refine ⟨⟨first, second, third⟩, ?_, index, ⟨family, radius⟩,
    fun other same => uniform other (radius.trans same.symm)⟩
  intro width high primes residue level valid low upper bound
  exact choose width high primes residue level valid low upper
    (bound.trans (mul_le_mul_of_nonneg_right small (sq_nonneg _)))

theorem Cutoffs.controlled {depth : ℕ} {cuts : Cutoffs} (verified : cuts.Valid depth)
    (width : ℕ) (high : cuts.floor ≤ width) : Controlled (speed depth) width := by
  obtain ⟨choose, _, ⟨family, radius⟩, uniform⟩ := verified
  obtain ⟨layer, finish⟩ := uniform family radius
  obtain ⟨first, rest⟩ := max_le_iff.mp high
  obtain ⟨second, third⟩ := max_le_iff.mp rest
  intro index budget window
  by_contra! fail
  obtain ⟨primes, residue, valid, card, cover⟩ := lt_jacobsthal_iff.mp fail
  obtain ⟨low, upper⟩ := height_range index width
  obtain ⟨center, shape, rho⟩ := choose width first primes residue _ valid low upper
    (window.fixed_root primes residue valid card cover)
  let terminal := fixedEndpoint width (height index width) center
  obtain ⟨ratio, sparse⟩ := initial_bound window.high terminal primes residue shape.toGeometry valid cover rho
    (window.center_cost card)
  obtain ⟨present, divides, tiny, mass⟩ := layer width second terminal residue shape sparse
  exact finish width third terminal primes residue shape valid rho ratio (window.large_cost card (Nat.le_ceil _))
    present divides tiny (window.fixed_scale family terminal shape divides) mass cover

def tailStart (index widthFloor : ℕ) := max (windowStart index) widthFloor

theorem fixed_bound {tolerance : ℝ} {widthFloor index : ℕ}
    (known : ∀ width ≥ widthFloor, Controlled tolerance width)
    (short : 1080 * speed index ≤ tolerance) :
    ∀ budget ≥ tailStart index widthFloor,
      (jacobsthal budget : ℝ) ≤ 2 * lengthScale (speed index) budget := by
  intro budget large
  obtain ⟨first, enough⟩ := max_le_iff.mp large
  have window := window_of_start short first
  have bound := known _ (enough.trans window.wide) index budget window
  have unit : 1 ≤ lengthScale (speed index) budget := by
    rw [scale_exponential window.positive, one_le_exp_iff]
    linarith only [window.logs, window.small,
      mul_le_of_le_one_left (sq_nonneg (log (log budget))) (speed_le_one index)]
  have order := (Nat.cast_le.mpr bound : (jacobsthal budget : ℝ) ≤ trialWidth index budget)
  exact order.trans ((Nat.ceil_lt_add_one (zero_le_one.trans unit)).le.trans
    (by linarith only [unit]))

theorem fixed_parameters : ∃ widthFloor : ℕ, ∀ budget ≥ tailStart (rateIndex Recipe.depth) widthFloor,
    (jacobsthal budget : ℝ) ≤ 2 * lengthScale (speed (rateIndex Recipe.depth)) budget := by
  obtain ⟨cuts, verified⟩ := cutoffs_exist
  exact ⟨cuts.floor,
    fixed_bound (Cutoffs.controlled verified) (rate_fits _)⟩

theorem target : Target := by
  obtain ⟨widthFloor, bound⟩ := fixed_parameters
  exact ⟨_, 2, speed_pos _, by norm_num, eventually_atTop.mpr ⟨_, bound⟩⟩

end Jacobsthal.Effective
