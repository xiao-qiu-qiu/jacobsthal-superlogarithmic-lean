import JacobsthalUnconditional
import EffectiveFinite

open Filter Real

namespace Jacobsthal

private theorem lengthScale_one_le {index budget : ℕ} (high : 3 ≤ index) (positive : 1 ≤ budget) :
    1 ≤ lengthScale (speed index) budget := by
  rcases positive.eq_or_lt with equal | large
  · simp [← equal, lengthScale]
  have half : (1 : ℝ) / 2 ≤ log budget :=
    (show (1 : ℝ) / 2 ≤ log 2 by linarith only [log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast large))
  have logPos : 0 < log budget := by linarith
  have low : -1 ≤ log (log budget) := by
    have inverse : (log budget)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ logPos]
      linarith
    have bound := log_le_sub_one_of_pos (inv_pos.mpr logPos)
    rw [log_inv] at bound
    linarith
  have square : log (log budget) ^ 2 ≤ 4 * log budget := by
    have bound := add_one_le_exp (log (log budget) / 2)
    calc
      _ ≤ (2 * exp (log (log budget) / 2)) ^ 2 := by
        rw [sq_le_sq]
        exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_abs_self _)
      _ = _ := by
        rw [mul_pow, sq (exp _), ← exp_add, add_halves, exp_log logPos]
        norm_num
  have small : speed index ≤ 1 / 4 := by
    unfold speed
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [show (3 : ℝ) ≤ index by exact_mod_cast high])
  rw [scale_exponential positive, Real.one_le_exp_iff]
  linarith only [logPos, square, mul_le_mul_of_nonneg_right small (sq_nonneg (log (log budget)))]

def allParameter (index threshold : ℕ) : ℕ := 3 + index + threshold + (4 ^ threshold + 1)

theorem all_k_of_threshold {index threshold : ℕ}
    (tail : ∀ budget ≥ threshold, (jacobsthal budget : ℝ) ≤ lengthScale (speed index) budget) :
    let param := allParameter index threshold
    3 ≤ param ∧
      (∀ budget ≥ param, (jacobsthal budget : ℝ) ≤ lengthScale (speed param) budget) ∧
      (∀ budget ≥ 1, (jacobsthal budget : ℝ) ≤ (param : ℝ) * lengthScale (speed param) budget) := by
  intro param
  have first : 3 + index + threshold ≤ param := Nat.le_add_right _ _
  have high : 3 ≤ param := (Nat.le_add_right _ index).trans ((Nat.le_add_right _ threshold).trans first)
  have large : threshold ≤ param := (Nat.le_add_left _ _).trans first
  have enough : 4 ^ threshold + 1 ≤ param := Nat.le_add_left _ _
  have slow : speed param ≤ speed index := by
    have order : index ≤ param := (Nat.le_add_left _ _).trans ((Nat.le_add_right _ threshold).trans first)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ order)
  have improved (budget : ℕ) (big : threshold ≤ budget) :
      (jacobsthal budget : ℝ) ≤ lengthScale (speed param) budget := by
    refine (tail budget big).trans ?_
    unfold lengthScale
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg slow) (sq_nonneg _))) (sq_nonneg _)
  refine ⟨high, fun budget big => improved budget (large.trans big), ?_⟩
  intro budget positive
  have unit := lengthScale_one_le high positive
  rcases le_total threshold budget with big | small
  · exact (improved budget big).trans (le_mul_of_one_le_left (zero_le_one.trans unit)
      (by exact_mod_cast (show 1 ≤ param by omega)))
  · have early : jacobsthal budget ≤ 4 ^ threshold + 1 :=
      jacobsthal_le_iff.mpr fun modulus nonzero size =>
        finite_upper threshold modulus nonzero (size.trans small)
    exact (Nat.cast_le.mpr (early.trans enough)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) unit)

def effectiveParameter (index widthFloor : ℕ) :=
  allParameter (2 * index + 1) (Effective.tailStart index widthFloor)

theorem absorb_two {index widthFloor : ℕ}
    (bound : ∀ budget ≥ Effective.tailStart index widthFloor,
      (jacobsthal budget : ℝ) ≤ 2 * lengthScale (speed index) budget) :
    ∀ budget ≥ Effective.tailStart index widthFloor,
      (jacobsthal budget : ℝ) ≤ lengthScale (speed (2 * index + 1)) budget := by
  intro budget large
  refine (bound budget large).trans ?_
  have big := (max_le_iff.mp large).1
  have one : 0 < budget :=
    (show 0 < Effective.windowStart index by unfold Effective.windowStart; positivity).trans_le big
  have high := (Effective.logs_of_start big).2.1
  have logs : 1 ≤ log (log budget) := by linarith only [high, Nat.cast_nonneg (α := ℝ) index]
  have reach : 6 ≤ speed index * log (log budget) := by
    rw [speed, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [high]
  have changeRate : speed (2 * index + 1) = speed index / 2 := by
    unfold speed
    push_cast
    rw [div_div]
    congr 1
    ring
  have gain := mul_le_mul_of_nonneg_right reach (zero_le_one.trans logs)
  rw [scale_exponential one, scale_exponential one, changeRate]
  nth_rw 1 [← exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [← exp_add, exp_le_exp]
  linarith only [gain, logs, log_two_lt_d9]

def exponentIndex (depth : ℕ) := 2 * Effective.rateIndex depth + 1

def threshold (depth : ℕ) (cuts : Effective.Cutoffs) :=
  Effective.tailStart (Effective.rateIndex depth) cuts.floor

theorem effective_from_cutoffs {depth : ℕ} {cuts : Effective.Cutoffs} (valid : cuts.Valid depth) :
    (∀ budget ≥ threshold depth cuts, (jacobsthal budget : ℝ) ≤
      lengthScale (speed (exponentIndex depth)) budget) ∧
    (∀ budget ≥ 1, (jacobsthal budget : ℝ) ≤
      ((4 ^ threshold depth cuts + 1 : ℕ) : ℝ) * lengthScale (speed (exponentIndex depth)) budget) := by
  have tail := absorb_two (Effective.fixed_bound (Effective.Cutoffs.controlled valid)
    (Effective.rate_fits depth))
  refine ⟨tail, ?_⟩
  intro budget positive
  have large : 3 ≤ exponentIndex depth := by unfold exponentIndex Effective.rateIndex; omega
  have unit := lengthScale_one_le large positive
  rcases le_total (threshold depth cuts) budget with later | early
  · exact (tail budget later).trans (le_mul_of_one_le_left (zero_le_one.trans unit)
      (by exact_mod_cast (show 1 ≤ 4 ^ threshold depth cuts + 1 from Nat.succ_pos _)))
  · have cap : jacobsthal budget ≤ 4 ^ threshold depth cuts + 1 :=
      jacobsthal_le_iff.mpr fun modulus nonzero size =>
        finite_upper _ modulus nonzero (size.trans early)
    exact (Nat.cast_le.mpr cap).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) unit)

theorem fixed_rate_all : ∃ cuts : Effective.Cutoffs,
    let depth := Effective.Recipe.depth
    cuts.Valid depth ∧
    (∀ budget ≥ threshold depth cuts, (jacobsthal budget : ℝ) ≤
      lengthScale (speed (exponentIndex depth)) budget) ∧
    (∀ budget ≥ 1, (jacobsthal budget : ℝ) ≤
      ((4 ^ threshold depth cuts + 1 : ℕ) : ℝ) * lengthScale (speed (exponentIndex depth)) budget) := by
  obtain ⟨cuts, valid⟩ := Effective.cutoffs_exist
  exact ⟨cuts, valid, effective_from_cutoffs valid⟩

def denominatorAt (depth : ℕ) : ℕ := 2160 * (depth + 1) + 2

def explicitDenominator : ℕ := denominatorAt Effective.Recipe.depth

theorem rate_of_cutoffs {depth : ℕ} {cuts : Effective.Cutoffs} (valid : cuts.Valid depth) :
    ∃ base : ℕ,
      (∀ budget ≥ base, (jacobsthal budget : ℝ) ≤
        lengthScale (1 / (denominatorAt depth : ℝ)) budget) ∧
      (∀ budget ≥ 1, (jacobsthal budget : ℝ) ≤
        (4 ^ base + 1 : ℝ) * lengthScale (1 / (denominatorAt depth : ℝ)) budget) := by
  obtain ⟨tail, all⟩ := effective_from_cutoffs valid
  have equal : (denominatorAt depth : ℝ) = (exponentIndex depth : ℝ) + 1 := by
    unfold denominatorAt exponentIndex Effective.rateIndex
    push_cast
    ring
  rw [equal]
  push_cast at all
  exact ⟨threshold depth cuts, tail, all⟩

theorem explicit_rate : ∃ base : ℕ,
    (∀ budget ≥ base, (jacobsthal budget : ℝ) ≤
      lengthScale (1 / (explicitDenominator : ℝ)) budget) ∧
    (∀ budget ≥ 1, (jacobsthal budget : ℝ) ≤
      (4 ^ base + 1 : ℝ) * lengthScale (1 / (explicitDenominator : ℝ)) budget) := by
  obtain ⟨_, valid⟩ := Effective.cutoffs_exist
  exact rate_of_cutoffs valid

theorem all_k_of_cutoffs {depth : ℕ} {cuts : Effective.Cutoffs} (valid : cuts.Valid depth) :
    ∃ param : ℕ, 3 ≤ param ∧
    (∀ budget ≥ param, (jacobsthal budget : ℝ) ≤ lengthScale (speed param) budget) ∧
    (∀ budget ≥ 1, (jacobsthal budget : ℝ) ≤ (param : ℝ) * lengthScale (speed param) budget) :=
  ⟨effectiveParameter (Effective.rateIndex depth) cuts.floor,
    all_k_of_threshold (effective_from_cutoffs valid).1⟩

theorem all_k : ∃ param : ℕ, 3 ≤ param ∧
    (∀ budget ≥ param, (jacobsthal budget : ℝ) ≤ lengthScale (speed param) budget) ∧
    (∀ budget ≥ 1, (jacobsthal budget : ℝ) ≤ (param : ℝ) * lengthScale (speed param) budget) := by
  obtain ⟨_, valid⟩ := Effective.cutoffs_exist
  exact all_k_of_cutoffs valid

theorem all_intervals : ∃ param : ℕ, 3 ≤ param ∧
    ∀ budget : ℕ, 1 ≤ budget → ∀ modulus : ℕ, modulus ≠ 0 → modulus.primeFactors.card ≤ budget →
      ∀ start : ℤ, ∃ point : ℕ,
        (point : ℝ) < (param : ℝ) * (budget : ℝ) ^ 2 *
          exp (-(1 / ((param : ℝ) + 1)) * log (log budget) ^ 2) ∧
        Int.gcd (start + point) modulus = 1 := by
  obtain ⟨param, high, _, bound⟩ := all_k
  refine ⟨param, high, ?_⟩
  intro budget positive modulus nonzero size start
  obtain ⟨point, small, coprime⟩ :=
    (everyInterval_iff nonzero).mpr (jacobsthal_spec budget modulus nonzero size) start
  refine ⟨point, ?_, coprime⟩
  rw [mul_assoc]
  exact (Nat.cast_lt.mpr small).trans_le (bound budget positive)

end Jacobsthal
