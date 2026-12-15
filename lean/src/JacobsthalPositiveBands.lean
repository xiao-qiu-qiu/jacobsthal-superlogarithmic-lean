import JacobsthalPositiveClasses

open Finset Real
open scoped Classical

namespace Jacobsthal.Page

noncomputable def splitPrimes (key : Source) (low amount : ℕ) :=
  (Nat.primesLE amount).filter fun prime : ℕ => low < prime ∧ key.2 (prime : ZMod key.1) = 1

private theorem split_slice (key : Source) (low amount : ℕ) {rate : ℝ}
    (large : exp 2 ≤ (low : ℝ)) (pos : 0 ≤ rate)
    (bound : ∀ size : ℝ, (low : ℝ) < size → plusTheta key size ≤ 2 * rate * size * log size)
    (level : ℕ) :
    (∑ prime ∈ splitPrimes key low amount with ⌊log (prime : ℕ)⌋₊ = level, (prime : ℝ)⁻¹) ≤
      12 * rate := by
  let slice := (splitPrimes key low amount).filter fun prime : ℕ => ⌊log prime⌋₊ = level
  change (∑ prime ∈ slice, (prime : ℝ)⁻¹) ≤ 12 * rate
  rcases slice.eq_empty_or_nonempty with empty | ⟨sample, listed⟩
  · rw [empty, sum_empty]
    positivity
  have upper (prime : ℕ) (member : prime ∈ slice) : (prime : ℝ) < exp ((level : ℝ) + 1) := by
    obtain ⟨inside, same⟩ := mem_filter.mp member
    have primality := Nat.prime_of_mem_primesLE (mem_filter.mp inside).1
    apply (log_lt_iff_lt_exp (Nat.cast_pos.mpr primality.pos)).mp
    rw [← same]
    exact Nat.lt_floor_add_one _
  have above : (low : ℝ) < exp ((level : ℝ) + 1) :=
    (Nat.cast_lt.mpr (mem_filter.mp (mem_filter.mp listed).1).2.1).trans (upper sample listed)
  have high : 1 ≤ (level : ℝ) := by linarith only [exp_lt_exp.mp (large.trans_lt above)]
  have levelPos : 0 < (level : ℝ) := zero_lt_one.trans_le high
  apply (mul_le_mul_iff_left₀ (mul_pos levelPos (exp_pos (level : ℝ)))).mp
  calc
    _ ≤ ∑ prime ∈ slice, log prime := by
      rw [sum_mul]
      refine sum_le_sum fun prime member => ?_
      obtain ⟨inside, same⟩ := mem_filter.mp member
      have primePos : 0 < (prime : ℝ) :=
        Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE (mem_filter.mp inside).1).pos
      have lower : (level : ℝ) ≤ log prime := by
        rw [← same]
        exact Nat.floor_le (log_natCast_nonneg _)
      rw [inv_mul_le_iff₀ primePos, mul_comm (prime : ℝ)]
      exact mul_le_mul lower ((le_log_iff_exp_le primePos).mp lower)
        (exp_pos _).le (log_natCast_nonneg _)
    _ ≤ plusTheta key (exp ((level : ℝ) + 1)) := by
      unfold plusTheta
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun prime _ _ => log_natCast_nonneg prime)
      intro prime member
      obtain ⟨inside, _, sign⟩ := mem_filter.mp (mem_filter.mp member).1
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor (upper prime member).le,
        Nat.prime_of_mem_primesLE inside⟩, sign⟩
    _ ≤ 2 * rate * exp ((level : ℝ) + 1) * log (exp ((level : ℝ) + 1)) := bound _ above
    _ = 2 * rate * exp (level : ℝ) * (exp 1 * ((level : ℝ) + 1)) := by
      rw [log_exp, exp_add]
      ring
    _ ≤ 2 * rate * exp (level : ℝ) * (3 * (2 * (level : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul exp_one_lt_three.le (by linarith only [high])
        (by positivity) (by norm_num)) (by positivity)
    _ = _ := by ring

theorem split_harmonic (key : Source) (low amount : ℕ) {rate : ℝ}
    (large : exp 2 ≤ (low : ℝ)) (pos : 0 ≤ rate)
    (bound : ∀ size : ℝ, (low : ℝ) < size → plusTheta key size ≤ 2 * rate * size * log size) :
    (∑ prime ∈ splitPrimes key low amount, (prime : ℝ)⁻¹) ≤ 12 * rate * (1 + log amount) := by
  have lands : ∀ prime ∈ splitPrimes key low amount, ⌊log prime⌋₊ ∈ range (⌊log amount⌋₊ + 1) := by
    intro prime member
    obtain ⟨small, primality⟩ := Nat.mem_primesLE.mp (mem_filter.mp member).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (log_le_log (Nat.cast_pos.mpr primality.pos) (Nat.cast_le.mpr small))))
  rw [← sum_fiberwise_of_maps_to (g := fun prime : ℕ => ⌊log prime⌋₊) lands
    (fun prime => (prime : ℝ)⁻¹)]
  refine (sum_le_sum fun level _ => split_slice key low amount large pos bound level).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [Nat.floor_le (log_natCast_nonneg amount)])
    (by positivity)

end Jacobsthal.Page
