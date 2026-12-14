import JacobsthalPsiAP

open Finset Real H2ANT.PrimeDistribution
open scoped Classical

namespace Jacobsthal.Page

noncomputable def plusTheta (key : Source) (size : ℝ) : ℝ :=
  ∑ prime ∈ Nat.primesLE ⌊size⌋₊ with key.2 ((prime : ℕ) : ZMod key.1) = 1, log prime

theorem plusTheta_le {key : Source} {size cost : ℝ} (pos : 0 < key.1)
    (nonnegative : 0 ≤ cost)
    (bound : ∀ number : ℕ, number < key.1 → Nat.Coprime number key.1 →
      key.2 (number : ZMod key.1) = 1 → thetaAP size key.1 number ≤ cost) :
    plusTheta key size ≤ (key.1.totient : ℝ) * cost := by
  let selected := (Nat.primesLE ⌊size⌋₊).filter fun prime : ℕ => key.2 (prime : ZMod key.1) = 1
  let units := (range key.1).filter key.1.Coprime
  let classes := units.filter fun number : ℕ => key.2 (number : ZMod key.1) = 1
  have lands : ∀ prime ∈ selected, prime % key.1 ∈ classes := by
    intro prime member
    have hit : key.2 ((prime % key.1 : ℕ) : ZMod key.1) = 1 := by
      rw [ZMod.natCast_mod]
      exact (mem_filter.mp member).2
    have nonzero : key.2 ((prime % key.1 : ℕ) : ZMod key.1) ≠ 0 := hit.trans_ne one_ne_zero
    have coprime := (ZMod.isUnit_iff_coprime _ _).mp (MulChar.apply_ne_zero_iff.mp nonzero)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt prime pos), coprime.symm⟩, hit⟩
  change (∑ prime ∈ selected, log prime) ≤ _
  rw [← sum_fiberwise_of_maps_to (g := fun prime => prime % key.1) lands
    (fun prime => log prime)]
  calc
    _ ≤ ∑ _number ∈ classes, cost := by
      refine sum_le_sum fun number listed => ?_
      obtain ⟨unit, hit⟩ := mem_filter.mp listed
      obtain ⟨inside, coprime⟩ := mem_filter.mp unit
      have small := mem_range.mp inside
      refine le_trans ?_ (bound number small coprime.symm hit)
      rw [thetaAP_eq_sum_Ioc]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun prime _ _ => log_natCast_nonneg prime
      intro prime member
      obtain ⟨chosen, equal⟩ := mem_filter.mp member
      obtain ⟨below, isPrime⟩ := Nat.mem_primesLE.mp (mem_filter.mp chosen).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨isPrime.pos, below⟩, isPrime,
        equal.trans (Nat.mod_eq_of_lt small).symm⟩
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.totient_eq_card_coprime]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ units)))
        nonnegative

end Jacobsthal.Page
