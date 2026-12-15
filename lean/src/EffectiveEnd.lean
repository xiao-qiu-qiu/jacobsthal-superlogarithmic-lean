import JacobsthalComplete

open Finset Filter Real
open scoped Classical

namespace Jacobsthal.Page.Family

private theorem fixed_missing {profile : Character.Profile} {side : Bool} {value : ℕ}
    (positive : 0 < profile.denominator) (divides : profile.conductor ∣ 2 * profile.denominator)
    (chosen : profile.coefficient side value = 1) :
    profile.missing = 1 ∨ profile.missing = 2 ∧ 2 ∣ profile.denominator := by
  rw [mul_comm, profile.missing_dvd_iff positive] at divides
  rcases (Nat.dvd_prime Nat.prime_two).mp divides with unit | two
  · exact Or.inl unit
  refine Or.inr ⟨two, ?_⟩
  by_contra odd
  have member : 2 ∈ profile.missing.primeFactors := by
    rw [two, Nat.prime_two.primeFactors]
    exact mem_singleton_self _
  have bound := profile.coefficient_le_factor side value member
  rw [chosen, profile.factor_eq value Nat.prime_two] at bound
  norm_num [odd] at bound

private theorem fixed_weight_constant : 16 * exp 2 + 1 ≤ 145 := by
  have two : exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add, ← sq]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 2).trans (by norm_num)
  linarith

def EndAt (family : Family) (width : ℕ) : Prop :=
    ∀ (data : EndData) (primes : Finset ℕ) (residue : ℕ → ℕ),
      data.Parameters width → (∀ p ∈ primes, Nat.Prime p) →
      data.rho primes residue ≤ 1 / 64000 → (primes.card : ℝ) / data.center ≤ 1 / 64000 →
      (primes.card : ℝ) * ((width : ℝ) / data.large + 1) / exp (99 / 100 * log width) ≤ 1 / 1000 →
      let profile := family.profile data width residue
      0 < profile.conductor → profile.conductor ∣ 2 * data.denominator →
      profile.rate * log width ≤ 1 / 300 → exp (99 / 100 * log width) ≤ profile.rate * width →
      1 / 2 ≤ ((data.positive width residue profile).card : ℝ) / (profile.rate * (width : ℝ)) →
      ¬ Covers primes residue width

theorem fixed_end (family : Family) : ∀ᶠ width : ℕ in atTop, family.EndAt width := by
  filter_upwards [windows, family.small_fiber, family.rough_fiber, family.total_weight,
    eventually_ge_atTop 1] with width window small rough total large
  intro data primes residue shape valid rho center tail profile present divides tiny scale mass cover
  have positive : 0 < profile.rate * width := (exp_pos _).trans_le scale
  have split : (family.weighted data width residue).SplitFibers width residue 145 := by
    refine ⟨?_, fun point _ => family.rough_nonneg (width := width) present data residue point,
      ?_, ?_, ?_⟩
    · intro prime primality above close different
      exact (small data residue shape present divides prime primality above close different).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (72 : ℝ) ≤ 145) positive.le)
          (Nat.cast_nonneg _))
    · intro point member
      change point ∈ data.positive width residue profile at member
      obtain ⟨_, _, _, _, _, chosen⟩ := mem_filter.mp member
      exact family.rough_two window shape divides
        (fixed_missing shape.denominator_pos divides chosen) member
    · exact (total data residue shape divides (tiny.trans (by norm_num))).trans
        (mul_le_mul_of_nonneg_right fixed_weight_constant positive.le)
    · intro prime primality above far below different
      have gap := (abs_le.mp (rough data residue shape present divides prime primality above
        far below different)).2
      rw [le_div_iff₀ (Nat.cast_pos.mpr primality.pos), mul_comm]
      exact (sub_le_iff_le_add.mp gap).trans_eq (add_comm _ _)
  have inside : (family.weighted data width residue).candidates ⊆ range width :=
    EndData.layer_inside (data := data) (residue := residue)
      (select := fun side value => profile.coefficient side value = 1)
  have estimates := split.estimates inside positive.le (shape.switch_bounds window.large)
  have bounds := EndData.finish_bounds (profile := profile) (weight := family.roughWeight data width residue)
    valid (by exact_mod_cast large) shape.toGeometry positive estimates
  have upper := bounds.normalized_bound (by norm_num) cover
  change ((data.positive width residue profile).card : ℝ) / (profile.rate * width) ≤
    (145 + 1 + 1) * (data.rho primes residue + (primes.card : ℝ) / data.center) +
      (primes.card : ℝ) * ((width : ℝ) / data.large + 1) / (profile.rate * width) at upper
  have last : (primes.card : ℝ) * ((width : ℝ) / data.large + 1) / (profile.rate * width) ≤
      1 / 1000 := (div_le_div_of_nonneg_left (by positivity) (exp_pos _) scale).trans tail
  linarith only [upper, mass, rho, center, last]

end Jacobsthal.Page.Family
