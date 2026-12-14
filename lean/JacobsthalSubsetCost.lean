import JacobsthalLocalTail

open Finset Real

namespace Jacobsthal.Page

noncomputable def subsetPrice (part : Finset ℕ) : ℝ :=
  (2 : ℝ) ^ part.card / ((∏ prime ∈ part, prime : ℕ) : ℝ)

private theorem subset_product (primes : Finset ℕ) {factor : ℝ} (nonnegative : 0 ≤ factor)
    (small : (∑ prime ∈ primes, (prime : ℝ)⁻¹) ≤ 1) :
    (∑ part ∈ primes.powerset, ∏ prime ∈ part, factor * (prime : ℝ)⁻¹) ≤ exp factor := by
  rw [← prod_one_add]
  calc
    _ ≤ exp (∑ prime ∈ primes, factor * (prime : ℝ)⁻¹) :=
      prod_one_add_le_exp_sum primes fun _ => by positivity
    _ ≤ _ := by
      rw [← mul_sum, exp_le_exp]
      exact mul_le_of_le_one_right nonnegative small

theorem subset_cost (primes : Finset ℕ) (small : (∑ prime ∈ primes, (prime : ℝ)⁻¹) ≤ 1) :
    (∑ part ∈ primes.powerset, subsetPrice part) ≤ exp 2 := by
  refine le_trans (le_of_eq ?_) (subset_product primes (by norm_num : (0 : ℝ) ≤ 2) small)
  refine sum_congr rfl fun part _ => ?_
  rw [subsetPrice, prod_mul_distrib, prod_const, prod_inv_distrib, Nat.cast_prod, div_eq_mul_inv]

theorem subset_tail (primes : Finset ℕ) (order : ℕ)
    (small : (∑ prime ∈ primes, (prime : ℝ)⁻¹) ≤ 1) :
    (∑ part ∈ primes.powerset with order ≤ part.card, subsetPrice part) ≤
      (1 / 2 : ℝ) ^ order * exp 4 := by
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), sum_mul]
  calc
    _ ≤ ∑ part ∈ primes.powerset with order ≤ part.card,
        ∏ prime ∈ part, 4 * (prime : ℝ)⁻¹ := by
      refine sum_le_sum fun part member => ?_
      calc
        _ ≤ subsetPrice part * 2 ^ part.card :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (mem_filter.mp member).2)
            (by unfold subsetPrice; positivity)
        _ = _ := by
          rw [subsetPrice, prod_mul_distrib, prod_const, prod_inv_distrib, Nat.cast_prod,
            div_mul_eq_mul_div, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num, div_eq_mul_inv]
    _ ≤ ∑ part ∈ primes.powerset, ∏ prime ∈ part, 4 * (prime : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        prod_nonneg fun _ _ => by positivity
    _ ≤ _ := subset_product primes (by norm_num) small

theorem crowded_cost (primes points : Finset ℕ) (order amount : ℕ)
    (small : (∑ prime ∈ primes, (prime : ℝ)⁻¹) ≤ 1)
    (supported : ∀ number ∈ points, Squarefree number ∧ number ≤ amount ∧
      number.primeFactors ⊆ primes ∧ order ≤ number.primeFactors.card) :
    (∑ number ∈ points, (2 : ℝ) ^ number.primeFactors.card) ≤
      (amount : ℝ) * ((1 / 2 : ℝ) ^ order * exp 4) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (subset_tail primes order small) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum_of_injOn Nat.primeFactors ?_ ?_ ?_ ?_
  · intro first firstIn second secondIn equal
    calc
      first = ∏ prime ∈ first.primeFactors, prime :=
        (Nat.prod_primeFactors_of_squarefree (supported first firstIn).1).symm
      _ = second := by rw [equal, Nat.prod_primeFactors_of_squarefree (supported second secondIn).1]
  · intro part member
    obtain ⟨number, listed, rfl⟩ := mem_image.mp member
    obtain ⟨_, _, inside, enough⟩ := supported number listed
    exact mem_filter.mpr ⟨mem_powerset.mpr inside, enough⟩
  · intro number listed
    obtain ⟨free, below, _⟩ := supported number listed
    have nonzero : (number : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr free.ne_zero
    calc
      _ = (number : ℝ) * subsetPrice number.primeFactors := by
        rw [subsetPrice, Nat.prod_primeFactors_of_squarefree free, mul_div_cancel₀ _ nonzero]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr below)
        (by unfold subsetPrice; positivity)
  · intro part _ _
    unfold subsetPrice
    positivity

end Jacobsthal.Page
