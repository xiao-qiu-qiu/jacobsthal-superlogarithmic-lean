import JacobsthalDivisorSwap
import JacobsthalStripBudget

open Finset Real
open scoped Classical

namespace Jacobsthal.Rectangle

private theorem square_divisors {prime value : ℕ} (isPrime : prime.Prime) (positive : 0 < value) :
    ((prime ^ 2 * value).divisors.card : ℝ) ≤ 3 * (value.divisors.card : ℝ) := by
  have inside : (prime ^ 2 * value).divisors ⊆
      ((prime ^ 2).divisors ×ˢ value.divisors).image (fun pair => pair.1 * pair.2) := by
    intro divisor member
    obtain ⟨left, right, first, second, equal⟩ :=
      exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp member).1
    exact mem_image.mpr ⟨(left, right), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨first, pow_ne_zero _ isPrime.ne_zero⟩,
        Nat.mem_divisors.mpr ⟨second, positive.ne'⟩⟩, equal.symm⟩
  have bound := (card_le_card inside).trans card_image_le
  rw [card_product, Nat.divisors_prime_pow isPrime, card_map, card_range] at bound
  exact_mod_cast (show (prime ^ 2 * value).divisors.card ≤ 3 * value.divisors.card from bound)

private theorem divisor_volume {limit amount : ℕ} (below : limit ≤ amount) :
    (∑ number ∈ Ioc 0 limit, (number.divisors.card : ℝ)) ≤
      (limit : ℝ) * (1 + log amount) := by
  calc
    _ = ∑ left ∈ Ioc 0 limit, ((limit / left : ℕ) : ℝ) := by
      simpa only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.sub_zero] using
        divisor_swap limit (fun _ _ => 1)
    _ ≤ ∑ left ∈ Ioc 0 limit, (limit : ℝ) / left := sum_le_sum fun _ _ => Nat.cast_div_le
    _ = (limit : ℝ) * segment 0 limit := by simp only [segment, mul_sum, div_eq_mul_inv]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (segment_le amount)) (Nat.cast_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (f := fun left : ℕ => (left : ℝ)⁻¹)
        (Ioc_subset_Ioc_right below) fun _ _ _ => by positivity

private theorem square_multiples (amount : ℕ) {prime : ℕ} (isPrime : prime.Prime) :
    (∑ number ∈ Ioc 0 amount with prime ^ 2 ∣ number, (number.divisors.card : ℝ)) ≤
      3 * (amount : ℝ) * (1 + log amount) * ((prime : ℝ) ^ 2)⁻¹ := by
  let step := prime ^ 2
  have positive : 0 < step := pow_pos isPrime.pos _
  calc
    _ = ∑ value ∈ Ioc 0 (amount / step), ((step * value).divisors.card : ℝ) := by
      symm
      refine sum_nbij' (fun value => step * value) (fun number => number / step) ?_ ?_ ?_ ?_ ?_
      · intro value member
        obtain ⟨above, below⟩ := mem_Ioc.mp member
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos positive above,
          (Nat.mul_le_mul_left step below).trans (Nat.mul_div_le amount step)⟩,
          dvd_mul_right step value⟩
      · intro number member
        obtain ⟨inside, divides⟩ := mem_filter.mp member
        obtain ⟨above, below⟩ := mem_Ioc.mp inside
        exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd above divides) positive,
          Nat.div_le_div_right below⟩
      · exact fun value _ => Nat.mul_div_cancel_left value positive
      · exact fun _ listed => Nat.mul_div_cancel' (mem_filter.mp listed).2
      · exact fun _ _ => rfl
    _ ≤ ∑ value ∈ Ioc 0 (amount / step), 3 * (value.divisors.card : ℝ) :=
      sum_le_sum fun _ member => square_divisors isPrime (mem_Ioc.mp member).1
    _ ≤ 3 * ((amount : ℝ) / step * (1 + log amount)) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((divisor_volume (Nat.div_le_self amount step)).trans ?_)
        (by norm_num)
      exact mul_le_mul_of_nonneg_right Nat.cast_div_le (add_nonneg zero_le_one
        (log_natCast_nonneg amount))
    _ = _ := by
      unfold step
      rw [Nat.cast_pow, div_eq_mul_inv]
      ring

theorem square_cost (amount low : ℕ) (positive : 0 < low) :
    (∑ number ∈ Ioc 0 amount with ∃ prime : ℕ, prime.Prime ∧ low < prime ∧ prime ^ 2 ∣ number,
      (number.divisors.card : ℝ)) ≤ 3 * (amount : ℝ) * (1 + log amount) / low := by
  let primes := (Ioc low (max low amount)).filter Nat.Prime
  let weight (number prime : ℕ) : ℝ :=
    if prime ^ 2 ∣ number then (number.divisors.card : ℝ) else 0
  have nonneg (number prime : ℕ) : 0 ≤ weight number prime :=
    ite_nonneg (Nat.cast_nonneg _) le_rfl
  have tail : (∑ prime ∈ primes, ((prime : ℝ) ^ 2)⁻¹) ≤ (low : ℝ)⁻¹ := by
    refine (sum_le_sum_of_subset_of_nonneg (f := fun prime : ℕ => ((prime : ℝ) ^ 2)⁻¹)
      (filter_subset Nat.Prime (Ioc low (max low amount))) (fun _ _ _ => by positivity)).trans ?_
    exact (sum_Ioc_inv_sq_le_sub positive.ne' (le_max_left low amount)).trans
      (sub_le_self _ (by positivity))
  calc
    _ ≤ ∑ number ∈ Ioc 0 amount, ∑ prime ∈ primes, weight number prime := by
      rw [sum_filter]
      refine sum_le_sum fun number member => ?_
      split
      next found =>
        obtain ⟨prime, isPrime, large, divides⟩ := found
        obtain ⟨above, below⟩ := mem_Ioc.mp member
        have factor : prime ∣ prime ^ 2 := ⟨prime, sq prime⟩
        have small := (Nat.le_of_dvd above (factor.trans divides)).trans below
        have listed : prime ∈ primes := mem_filter.mpr
          ⟨mem_Ioc.mpr ⟨large, small.trans (le_max_right _ _)⟩, isPrime⟩
        refine le_trans ?_ (single_le_sum (f := weight number) (fun entry _ => nonneg number entry)
          listed)
        simp [weight, divides]
      next => exact sum_nonneg fun prime _ => nonneg number prime
    _ = ∑ prime ∈ primes, ∑ number ∈ Ioc 0 amount, weight number prime := sum_comm
    _ ≤ ∑ prime ∈ primes, 3 * (amount : ℝ) * (1 + log amount) * ((prime : ℝ) ^ 2)⁻¹ := by
      refine sum_le_sum fun prime listed => ?_
      simpa only [sum_filter, weight] using square_multiples amount (mem_filter.mp listed).2
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left tail
        (mul_nonneg (by positivity) (add_nonneg zero_le_one (log_natCast_nonneg amount)))

end Jacobsthal.Rectangle
