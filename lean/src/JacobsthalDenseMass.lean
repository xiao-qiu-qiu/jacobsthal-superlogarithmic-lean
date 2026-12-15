import JacobsthalDivisorClass
import JacobsthalTwoClasses
import JacobsthalDivisorWeight

open Finset Real

namespace Jacobsthal.Rectangle

private theorem cover_sum (points entries : Finset ℕ) (amount step : ℕ)
    (inside : points ⊆ Ioc 0 amount)
    (covered : ∀ number ∈ points, ∃ entry ∈ entries, number ≡ entry [MOD step]) :
    (∑ number ∈ points, (number.divisors.card : ℝ)) ≤
      ∑ entry ∈ entries, ∑ number ∈ axis 0 amount step entry, (number.divisors.card : ℝ) := by
  let term (number entry : ℕ) : ℝ :=
    if number ≡ entry [MOD step] then number.divisors.card else 0
  calc
    _ ≤ ∑ number ∈ points, ∑ entry ∈ entries, term number entry := by
      refine sum_le_sum fun number member => ?_
      obtain ⟨entry, listed, hit⟩ := covered number member
      refine le_trans ?_ (single_le_sum (f := term number)
        (fun _ _ => ite_nonneg (Nat.cast_nonneg _) le_rfl) listed)
      simp [term, hit]
    _ = ∑ entry ∈ entries, ∑ number ∈ points, term number entry := sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun entry _ => ?_
      rw [axis, sum_filter]
      exact sum_le_sum_of_subset_of_nonneg inside fun _ _ _ =>
        ite_nonneg (Nat.cast_nonneg _) le_rfl

theorem dense_mass (key : Page.Source) (part points : Finset ℕ) (candidate : ℕ → ℕ)
    (amount : ℕ) (valid : ∀ prime ∈ part, Nat.Prime prime)
    (inside : points ⊆ Ioc 0 amount)
    (supported : ∀ number ∈ points, ∀ prime ∈ part,
      prime ∣ number ∨ number ≡ candidate prime [MOD prime]) :
    (∑ number ∈ points, Page.divisorWeight key number) ≤
      2 * ((amount : ℝ) * (1 + log amount) *
        (4 ^ part.card / ((∏ prime ∈ part, prime : ℕ) : ℝ)) +
        2 ^ part.card * (Nat.sqrt amount : ℝ)) := by
  let step := ∏ prime ∈ part, prime
  have positive : 0 < step := Nat.pos_of_ne_zero (prime_set_product valid).1
  obtain ⟨entries, count, cover⟩ := two_classes part candidate valid
  have classes : (entries.card : ℝ) ≤ 2 ^ part.card := by exact_mod_cast count
  have divisors : (step.divisors.card : ℝ) ≤ 2 ^ part.card := by
    exact_mod_cast part_divisors part valid
  have nonneg : 0 ≤ 1 + log amount := add_nonneg zero_le_one (log_natCast_nonneg _)
  refine (sum_le_sum fun number _ => Page.divisorWeight_le key number).trans ?_
  refine (cover_sum points entries amount step inside
    (fun number member => cover number (supported number member))).trans ?_
  refine (sum_le_sum fun entry _ => divisor_class amount entry positive).trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ 2 ^ part.card * (2 * ((amount : ℝ) / step * 2 ^ part.card * (1 + log amount) +
        (Nat.sqrt amount : ℝ))) := by
      gcongr
    _ = _ := by
      rw [show (4 : ℝ) ^ part.card = 2 ^ part.card * 2 ^ part.card by
        rw [← mul_pow]; norm_num]
      dsimp only [step]
      ring

end Jacobsthal.Rectangle
