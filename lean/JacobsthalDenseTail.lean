import JacobsthalLocalTail

open Finset Real Filter H2ANT.PrimeDistribution
open scoped Topology

namespace Jacobsthal.Page

private theorem dense_moment (primes : Finset ℕ) (order : ℕ) :
    (∑ part ∈ primes.powersetCard order,
      (4 : ℝ) ^ part.card / ((∏ prime ∈ part, prime : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) ^ order * exp (8 * ∑ prime ∈ primes, (prime : ℝ)⁻¹) := by
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), sum_mul]
  calc
    _ = ∑ part ∈ primes.powersetCard order, ∏ prime ∈ part, 8 * (prime : ℝ)⁻¹ := by
      refine sum_congr rfl fun part member => ?_
      rw [prod_mul_distrib, prod_const, prod_inv_distrib, Nat.cast_prod,
        (mem_powersetCard.mp member).2, div_mul_eq_mul_div, ← mul_pow,
        show (4 : ℝ) * 2 = 8 by norm_num, div_eq_mul_inv]
    _ ≤ ∑ part ∈ primes.powerset, ∏ prime ∈ part, 8 * (prime : ℝ)⁻¹ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => prod_nonneg fun _ _ => by positivity
      exact fun _ member => mem_powerset.mpr (mem_powersetCard.mp member).1
    _ ≤ _ := by
      rw [← prod_one_add, mul_sum]
      exact prod_one_add_le_exp_sum primes fun _ => by positivity

private theorem dense_reciprocal {width : ℕ} {data : EndData} (shape : data.Parameters width)
    (high : 1 ≤ log width) (large : 2 ≤ (width : ℝ)) :
    (∑ prime ∈ Nat.primesLE data.low, (prime : ℝ)⁻¹) ≤
      log (log width) + (meisselMertensConstant + 2 * mertensOneBound) := by
  have low : data.low ≤ width := by
    rw [shape.low_eq]
    apply (Nat.cast_le (α := ℝ)).mp
    refine (Nat.floor_le (exp_pos _).le).trans ?_
    have bound := rpow_le_rpow_of_exponent_le high (by norm_num : (0.1 : ℝ) ≤ 1)
    rw [rpow_one] at bound
    exact (exp_le_exp.mpr bound).trans_eq (exp_log (by linarith only [large]))
  have included : Nat.primesLE data.low ⊆ Nat.primesLE width := by
    intro prime listed
    obtain ⟨small, primality⟩ := Nat.mem_primesLE.mp listed
    exact Nat.mem_primesLE.mpr ⟨small.trans low, primality⟩
  refine (sum_le_sum_of_subset_of_nonneg (f := fun prime : ℕ => (prime : ℝ)⁻¹)
    included (fun _ _ _ => by positivity)).trans ?_
  have estimate := (abs_le.mp (abs_mertens_two_sub_le large)).2
  rw [Nat.floor_natCast] at estimate
  have charge := div_le_self (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) mertensOneBound_pos.le) high
  linarith only [estimate, charge]

theorem dense_tail : ∀ᶠ width : ℕ in atTop, ∀ data : EndData, data.Parameters width →
    (∑ part ∈ (Nat.primesLE data.low).powersetCard (cutOrder width),
      (4 : ℝ) ^ part.card / ((∏ prime ∈ part, prime : ℕ) : ℝ)) ≤
        exp (-0.2 * log width ^ (0.06 : ℝ)) := by
  have grows : Tendsto (fun width : ℕ => log width ^ (0.06 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.06)).comp log_budget_limit
  have comparison : Tendsto (fun width : ℕ => log (log width) / log width ^ (0.06 : ℝ))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.06)).tendsto_div_nhds_zero.comp
      log_budget_limit
  filter_upwards [log_budget_limit.eventually_ge_atTop 1, eventually_ge_atTop 2,
    comparison.eventually_le_const (by norm_num : (0 : ℝ) < 0.02),
    grows.eventually_ge_atTop (10 * (8 * (meisselMertensConstant + 2 * mertensOneBound) + 1))]
    with width high large small enough data shape
  have total := dense_reciprocal shape high (by exact_mod_cast large)
  have positive := rpow_pos_of_pos (zero_lt_one.trans_le high) (0.06 : ℝ)
  have slow : log (log width) ≤ 0.02 * log width ^ (0.06 : ℝ) :=
    (div_le_iff₀ positive).mp small
  have rounded : log width ^ (0.06 : ℝ) < (cutOrder width : ℝ) + 1 := Nat.lt_floor_add_one _
  have factor := mul_le_mul_of_nonneg_left
    (show (0.5 : ℝ) ≤ log 2 by linarith only [log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) (cutOrder width))
  refine (dense_moment (Nat.primesLE data.low) (cutOrder width)).trans ?_
  rw [show (1 : ℝ) / 2 = exp (-log 2) by rw [exp_neg, exp_log (by norm_num), one_div],
    ← exp_nat_mul, ← exp_add, exp_le_exp, mul_neg]
  linarith only [total, slow, rounded, factor, enough, positive]

end Jacobsthal.Page
