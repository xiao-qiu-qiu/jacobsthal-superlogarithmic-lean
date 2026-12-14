import JacobsthalSeparation
import JacobsthalIntersectionSize

open Finset Real Filter
open scoped Classical

namespace Jacobsthal.Page

noncomputable def bigCut (width : ℕ) := exp (log width ^ (0.9 : ℝ))

noncomputable def largeFactors (points : Finset ℕ) (width multiplier : ℕ) :=
  points.filter fun number : ℕ =>
    multiplier ∣ number ∧ (number / multiplier).Prime ∧
      bigCut width < ((number / multiplier : ℕ) : ℝ)

private theorem exists_large_factor {width number : ℕ} (positive : 0 < log width)
    (narrow : log width ^ (0.96 : ℝ) ≤ 90 / 100 * log width)
    (square : Squarefree number) (few : number.primeFactors.card < cutOrder width)
    (high : exp (90 / 100 * log width) < (number : ℝ)) :
    ∃ prime ∈ number.primeFactors, bigCut width < (prime : ℝ) := by
  by_contra! below
  have count : (number.primeFactors.card : ℝ) ≤ log width ^ (0.06 : ℝ) :=
    (Nat.le_floor_iff (rpow_nonneg positive.le _)).mp few.le
  apply high.not_ge
  calc
    (number : ℝ) = ∏ prime ∈ number.primeFactors, (prime : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree square]
    _ ≤ ∏ _prime ∈ number.primeFactors, bigCut width :=
      prod_le_prod₀ (fun prime _ => Nat.cast_nonneg prime) below
    _ ≤ exp (90 / 100 * log width) := by
      rw [prod_const, bigCut, ← exp_nat_mul, exp_le_exp]
      refine (mul_le_mul_of_nonneg_right count (rpow_nonneg positive.le _)).trans ?_
      rw [← rpow_add positive, show (0.06 : ℝ) + 0.9 = 0.96 by norm_num]
      exact narrow

theorem large_cost : ∀ᶠ width : ℕ in atTop, ∀ (points primes : Finset ℕ),
    (∀ number ∈ points, Squarefree number ∧ number.primeFactors ⊆ primes ∧
      number.primeFactors.card < cutOrder width ∧ exp (90 / 100 * log width) < (number : ℝ)) →
    (∑ number ∈ points, (2 : ℝ) ^ number.primeFactors.card) ≤
      ∑ part ∈ primes.powerset, 2 * (2 : ℝ) ^ part.card *
        ((largeFactors points width (∏ prime ∈ part, prime)).card : ℝ) := by
  filter_upwards [log_budget_limit.eventually_gt_atTop 0,
    power_reach 2 (by norm_num : (0.96 : ℝ) < 1)] with width positive enough points primes valid
  rw [rpow_one] at enough
  have narrow : log width ^ (0.96 : ℝ) ≤ 90 / 100 * log width := by
    linarith only [positive, enough]
  let group (part : Finset ℕ) := largeFactors points width (∏ prime ∈ part, prime)
  let term (number : ℕ) (part : Finset ℕ) : ℝ :=
    if number ∈ group part then 2 * (2 : ℝ) ^ part.card else 0
  calc
    _ ≤ ∑ number ∈ points, ∑ part ∈ primes.powerset, term number part := by
      refine sum_le_sum fun number member => ?_
      obtain ⟨square, inside, few, high⟩ := valid number member
      obtain ⟨prime, listed, large⟩ := exists_large_factor positive narrow square few high
      let part := number.primeFactors.erase prime
      let multiplier : ℕ := ∏ other ∈ part, other
      have subset : part ⊆ number.primeFactors := erase_subset _ _
      have included : part ∈ primes.powerset := mem_powerset.mpr (subset.trans inside)
      have factor : multiplier * prime = number :=
        (prod_erase_mul number.primeFactors (fun other : ℕ => other) listed).trans
          (Nat.prod_primeFactors_of_squarefree square)
      have pos : 0 < multiplier := prod_pos fun _ present =>
        (Nat.prime_of_mem_primeFactors (subset present)).pos
      have quotient : number / multiplier = prime := by
        rw [← factor, Nat.mul_div_cancel_left _ pos]
      have counted : number ∈ group part := by
        refine mem_filter.mpr ⟨member, ⟨prime, factor.symm⟩, ?_⟩
        change (number / multiplier).Prime ∧ bigCut width < ((number / multiplier : ℕ) : ℝ)
        rw [quotient]
        exact ⟨Nat.prime_of_mem_primeFactors listed, large⟩
      refine le_trans ?_ (single_le_sum (f := term number)
        (fun _ _ => ite_nonneg (by positivity) le_rfl) included)
      unfold term
      rw [ite_eq_left counted, ← card_erase_add_one listed, pow_succ, mul_comm]
    _ = ∑ part ∈ primes.powerset, ∑ number ∈ points, term number part := sum_comm
    _ = _ := by
      refine sum_congr rfl fun part _ => ?_
      have subset : group part ⊆ points := filter_subset _ _
      have same : (points.filter fun number : ℕ => number ∈ group part) = group part := by
        ext number
        rw [mem_filter]
        exact ⟨And.right, fun member => ⟨subset member, member⟩⟩
      simp only [term, ← sum_filter, same, sum_const, nsmul_eq_mul]
      exact mul_comm _ _

end Jacobsthal.Page
