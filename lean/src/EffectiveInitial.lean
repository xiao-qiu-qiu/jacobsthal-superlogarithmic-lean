import EffectiveWindow

open Real Filter Finset

namespace Jacobsthal.Effective

theorem initial_bound {width : ℕ} (large : 200000 ≤ log width) :
    ∀ (data : EndData) (primes : Finset ℕ)
    (residue : ℕ → ℕ), data.Geometry width → (∀ p ∈ primes, Nat.Prime p) →
    Covers primes residue width → data.rho primes residue ≤ 1 / 64000 →
    (primes.card : ℝ) / data.center * log width ^ 2 ≤ 1 / 64000 →
    (primes.card : ℝ) / data.center ≤ 1 / 64000 ∧
      ((data.initial width residue).card : ℝ) / ((width : ℝ) / log width) ≤ 1 / 500 := by
  have estimates := EndData.preliminary_bounds_at large
  have high : 1 ≤ log width := by linarith only [large]
  have one : 1 ≤ width := (show 1 ≤ 16000 by norm_num).trans (sieve_width large)
  intro data primes residue shape valid cover rho tail
  have logPos : 0 < log width := zero_lt_one.trans_le high
  have widthPos : (0 : ℝ) < width := Nat.cast_pos.mpr one
  have centerPos : (0 : ℝ) < data.center := Nat.cast_pos.mpr shape.center_pos
  have cost := (estimates data primes residue shape valid).normalized_bound (by norm_num) cover
  rw [EndData.preliminary_rho shape] at cost
  have small : (primes.card : ℝ) / data.center * log width ≤ 1 / 64000 := by
    refine le_trans ?_ tail
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left logPos.le high) (by positivity)
  have ratio := (le_mul_of_one_le_right
    (by positivity : 0 ≤ (primes.card : ℝ) / data.center) high).trans small
  have le : (1 : ℝ) ≤ (width : ℝ) / data.center :=
    (one_le_div centerPos).mpr ((Nat.cast_le.mpr shape.ordered).trans
      (shape.large_le (by exact_mod_cast one)))
  have large : (primes.card : ℝ) * ((width : ℝ) / data.center + 1) /
      ((width : ℝ) / log width) ≤ 2 * ((primes.card : ℝ) / data.center * log width) := by
    have double : (width : ℝ) / data.center + 1 ≤ 2 * ((width : ℝ) / data.center) := by
      linarith only [le]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left double
      (Nat.cast_nonneg primes.card)) (div_nonneg widthPos.le logPos.le)).trans_eq ?_
    field_simp
  refine ⟨ratio, cost.trans ?_⟩
  dsimp only [EndData.preliminary]
  linarith only [rho, ratio, large, small]

end Jacobsthal.Effective
