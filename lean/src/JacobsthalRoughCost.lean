import JacobsthalSplitWeight
import JacobsthalSquareCost
import JacobsthalLargeCost
import JacobsthalSubsetCost
import JacobsthalPositiveBands

open Finset Real Filter
open scoped Classical

namespace Jacobsthal.Page

private theorem rough_squares {low amount : ℕ} {points : Finset ℕ} (positive : 0 < low)
    (inside : points ⊆ Ioc 0 amount)
    (avoids : ∀ number ∈ points, ∀ prime : ℕ, prime.Prime → prime ≤ low → ¬prime ∣ number) :
    (∑ number ∈ points with ¬Squarefree number, (number.divisors.card : ℝ)) ≤
      3 * (amount : ℝ) * (1 + log amount) / low := by
  refine le_trans ?_ (Rectangle.square_cost amount low positive)
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
  intro number listed
  obtain ⟨member, repeated⟩ := mem_filter.mp listed
  refine mem_filter.mpr ⟨inside member, ?_⟩
  by_contra missing
  apply repeated
  refine Nat.squarefree_iff_prime_squarefree.mpr fun prime isPrime divides => ?_
  have factor := (dvd_mul_right prime prime).trans divides
  have above : low < prime := lt_of_not_ge fun small => avoids number member prime isPrime small factor
  exact missing ⟨prime, isPrime, above, by rw [sq]; exact divides⟩

private theorem rough_sparse {points sparse primes : Finset ℕ} {width : ℕ} {price : ℝ}
    (subset : sparse ⊆ points) (nonnegative : 0 ≤ price)
    (small : (∑ prime ∈ primes, (prime : ℝ)⁻¹) ≤ 1)
    (bound : ∀ part ⊆ primes, ((largeFactors points width (∏ prime ∈ part, prime)).card : ℝ) ≤
      price / ((∏ prime ∈ part, prime : ℕ) : ℝ)) :
    (∑ part ∈ primes.powerset, 2 * (2 : ℝ) ^ part.card *
      ((largeFactors sparse width (∏ prime ∈ part, prime)).card : ℝ)) ≤ 2 * exp 2 * price := by
  calc
    _ ≤ ∑ part ∈ primes.powerset, 2 * subsetPrice part * price := by
      refine sum_le_sum fun part member => ?_
      have included : largeFactors sparse width (∏ prime ∈ part, prime) ⊆
          largeFactors points width (∏ prime ∈ part, prime) := filter_subset_filter _ subset
      have count := ((Nat.cast_le (α := ℝ)).mpr (card_le_card included)).trans
        (bound part (mem_powerset.mp member))
      refine (mul_le_mul_of_nonneg_left count (by positivity : 0 ≤ 2 * (2 : ℝ) ^ part.card)).trans_eq ?_
      unfold subsetPrice
      ring
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (subset_cost primes small) (by norm_num)) nonnegative

theorem rough_cost : ∀ᶠ width : ℕ in atTop,
    ∀ (key : Source) (low amount : ℕ) (points : Finset ℕ) (price : ℝ),
      0 < low → 0 ≤ price → H2ANT.DirichletLFunctions.IsReal key.2 →
      points ⊆ Ioc 0 amount →
      (∀ number ∈ points, exp (90 / 100 * log width) < (number : ℝ) ∧ Nat.Coprime number key.1 ∧
        ∀ prime : ℕ, prime.Prime → prime ≤ low → ¬prime ∣ number) →
      (∑ prime ∈ splitPrimes key low amount, (prime : ℝ)⁻¹) ≤ 1 →
      (∀ part ⊆ splitPrimes key low amount,
        ((largeFactors points width (∏ prime ∈ part, prime)).card : ℝ) ≤
          price / ((∏ prime ∈ part, prime : ℕ) : ℝ)) →
      (∑ number ∈ points, divisorWeight key number) ≤
        3 * (amount : ℝ) * (1 + log amount) / low +
          amount * ((1 / 2 : ℝ) ^ cutOrder width * exp 4) + 2 * exp 2 * price := by
  filter_upwards [large_cost] with width large key low amount points price positive nonnegative
    real inside valid small bound
  let primes := splitPrimes key low amount
  let clean := points.filter fun number => Squarefree number ∧ 0 < divisorWeight key number
  let crowded := clean.filter fun number => cutOrder width ≤ number.primeFactors.card
  let sparse := clean.filter fun number => ¬cutOrder width ≤ number.primeFactors.card
  have factors (number : ℕ) (member : number ∈ clean) : number.primeFactors ⊆ primes := by
    obtain ⟨listed, square, paid⟩ := mem_filter.mp member
    obtain ⟨above, below⟩ := mem_Ioc.mp (inside listed)
    obtain ⟨_, unit, avoids⟩ := valid number listed
    intro prime belongs
    have primality := Nat.prime_of_mem_primeFactors belongs
    have divides := Nat.dvd_of_mem_primeFactors belongs
    have high : low < prime := lt_of_not_ge fun short => avoids prime primality short divides
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd above divides).trans below,
      primality⟩, high, split_weight real square unit paid prime belongs⟩
  have many : (∑ number ∈ crowded, (2 : ℝ) ^ number.primeFactors.card) ≤
      (amount : ℝ) * ((1 / 2 : ℝ) ^ cutOrder width * exp 4) := by
    refine crowded_cost primes crowded (cutOrder width) amount small ?_
    intro number member
    obtain ⟨listed, enough⟩ := mem_filter.mp member
    obtain ⟨present, square, _⟩ := mem_filter.mp listed
    exact ⟨square, (mem_Ioc.mp (inside present)).2, factors number listed, enough⟩
  have few : (∑ number ∈ sparse, (2 : ℝ) ^ number.primeFactors.card) ≤ 2 * exp 2 * price := by
    have subset : sparse ⊆ points := (filter_subset _ clean).trans (filter_subset _ points)
    refine (large sparse primes ?_).trans (rough_sparse subset nonnegative small bound)
    intro number member
    obtain ⟨listed, short⟩ := mem_filter.mp member
    obtain ⟨present, square, _⟩ := mem_filter.mp listed
    exact ⟨square, factors number listed, lt_of_not_ge short, (valid number present).1⟩
  have cleanBound : (∑ number ∈ clean, (2 : ℝ) ^ number.primeFactors.card) ≤
      (amount : ℝ) * ((1 / 2 : ℝ) ^ cutOrder width * exp 4) + 2 * exp 2 * price := by
    rw [← sum_filter_add_sum_filter_not clean
      (fun number => cutOrder width ≤ number.primeFactors.card)]
    exact add_le_add many few
  rw [add_assoc]
  refine le_trans ?_ (add_le_add (rough_squares positive inside fun number member =>
    (valid number member).2.2) cleanBound)
  unfold clean
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun number _ => ?_
  by_cases square : Squarefree number
  · rw [ite_eq_right (not_not.mpr square), zero_add]
    by_cases paid : 0 < divisorWeight key number
    · rw [ite_eq_left (show Squarefree number ∧ 0 < divisorWeight key number from ⟨square, paid⟩)]
      exact squarefree_weight_le key square
    · exact (le_of_not_gt paid).trans (ite_nonneg (by positivity) le_rfl)
  · rw [ite_eq_left square]
    exact (divisorWeight_le key number).trans (le_add_of_nonneg_right (ite_nonneg (by positivity) le_rfl))

end Jacobsthal.Page
