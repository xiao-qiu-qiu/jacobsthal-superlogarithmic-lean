import JacobsthalBase
import JacobsthalBonferroni
import JacobsthalIntersection

open Finset
open scoped Classical

namespace Jacobsthal

private theorem finite_cover_zero (primes points : Finset ℕ) (hits : ℕ → ℕ → Prop)
    (covered : ∀ point ∈ points, ∃ prime ∈ primes, hits prime point) :
    (∑ subset ∈ primes.powerset, (-1 : ℝ) ^ subset.card *
      ((points.filter fun point => ∀ prime ∈ subset, hits prime point).card : ℝ)) = 0 := by
  have bound := Bonferroni.truncation primes points hits (order := primes.card + 1) (by omega)
  have full : (primes.powerset.filter fun subset => subset.card < primes.card + 1) =
      primes.powerset := by
    exact filter_true_of_mem fun _ member =>
      Nat.lt_succ_of_le (card_le_card (mem_powerset.mp member))
  have empty : (points.filter fun point => ∀ prime ∈ primes, ¬hits prime point) = ∅ := by
    rw [filter_eq_empty_iff]
    intro point present avoids
    obtain ⟨prime, member, hit⟩ := covered point present
    exact avoids prime member hit
  rw [full, empty, card_empty, Nat.cast_zero, sub_zero,
    powersetCard_eq_empty.mpr (Nat.lt_succ_self _), sum_empty, abs_nonpos_iff] at bound
  exact bound

private theorem finite_cover_bound {primes : Finset ℕ} {residue : ℕ → ℕ} {width : ℕ}
    (valid : ∀ prime ∈ primes, Nat.Prime prime) (covered : Covers primes residue width) :
    (width : ℝ) * (∏ prime ∈ primes, (1 - 1 / (prime : ℝ))) ≤ 2 ^ primes.card := by
  let count := fun subset : Finset ℕ =>
    (((range width).filter fun point => ∀ prime ∈ subset,
      point % prime = residue prime % prime).card : ℝ)
  have zero : (∑ subset ∈ primes.powerset, (-1 : ℝ) ^ subset.card * count subset) = 0 := by
    unfold count
    convert finite_cover_zero primes (range width)
      (fun prime point => point % prime = residue prime % prime)
      (fun point present => covered point (mem_range.mp present)) using 1
    congr!
  have error : |(∑ subset ∈ primes.powerset, (-1 : ℝ) ^ subset.card * count subset) -
      (width : ℝ) * (∏ prime ∈ primes, (1 - 1 / (prime : ℝ)))| ≤ 2 ^ primes.card := by
    simp only [sub_eq_add_neg, prod_one_add, prod_neg]
    rw [← sub_eq_add_neg, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ primes.powerset, (1 : ℝ) := by
        refine sum_le_sum fun subset present => ?_
        rw [mul_left_comm (width : ℝ), ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul]
        have estimate := Signed.intersection_bound subset residue width
          (fun prime member => valid prime (mem_powerset.mp present member))
        simpa only [count, div_eq_mul_inv, one_mul, prod_inv_distrib] using estimate
      _ = 2 ^ primes.card := by simp
  rw [zero, zero_sub, abs_neg] at error
  exact (le_abs_self _).trans error

theorem finite_upper (budget : ℕ) : Uniform budget (4 ^ budget + 1) := by
  apply uniform_iff_no_cover.mpr
  intro primes residue valid size covered
  have density : (1 / 2 : ℝ) ^ primes.card ≤ ∏ prime ∈ primes, (1 - 1 / (prime : ℝ)) := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => by norm_num) fun prime present => ?_
    have lower : (2 : ℝ) ≤ prime := by exact_mod_cast (valid prime present).two_le
    linarith only [one_div_le_one_div_of_le (by norm_num) lower]
  have small := (mul_le_mul_of_nonneg_left density
    (Nat.cast_nonneg (α := ℝ) (4 ^ budget + 1))).trans (finite_cover_bound valid covered)
  rw [div_pow, one_pow, ← div_eq_mul_one_div, div_le_iff₀ (by positivity), ← mul_pow] at small
  norm_num at small
  linarith only [small, pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) size]

end Jacobsthal
