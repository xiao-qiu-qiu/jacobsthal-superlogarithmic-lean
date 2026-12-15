import JacobsthalJoinClass
import JacobsthalBlockError

open Finset Real H2ANT.PrimeDistribution
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

def fiberLog (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool)
    (value prime tail : ℕ) : ℝ :=
  if (tail : ZMod prime) = extraClass data residue side value prime then
    (prime.totient : ℝ) * logWeight width tail else 0

def fiberActual (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool)
    (value prime : ℕ) (part : Finset ℕ) :=
  ∑ tail ∈ primeSet data width residue side value part,
    fiberLog data width residue side value prime tail

def fiberTotal (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool)
    (value prime : ℕ) :=
  (prime.totient : ℝ) * ∑ point ∈ forbiddenFiber (data.block width residue side value) residue prime,
    logWeight width (tailAt data value point)

variable {data : EndData} {width value prime number : ℕ} {residue : ℕ → ℕ}
    {side : Bool} {part : Finset ℕ}

theorem FiberPrime.total_eq (test : FiberPrime data residue prime) (side : Bool)
    (params : data.LayerParams width residue (law data width residue))
    (low : data.low ≤ data.large) (member : value ∈ (law data width residue).samples) :
    (∑ point ∈ data.block width residue side value,
      fiberLog data width residue side value prime (tailAt data value point)) =
      fiberTotal data width residue side value prime := by
  rw [fiberTotal, forbiddenFiber, mul_sum, sum_filter]
  refine sum_congr rfl fun point listed => ?_
  rw [block_eq side params low member] at listed
  have identity := unsieved_identity member (mem_filter.mp listed).1
  simp only [test.hit_iff member identity, fiberLog]

theorem FiberPrime.actual_eq (test : FiberPrime data residue prime)
    (window : Window width) (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value)
    (first : number ≡ representative data residue side value part [MOD intersectionMod data part])
    (last : (number : ZMod prime) = extraClass data residue side value prime) :
    fiberActual data width residue side value prime part =
      (prime.totient : ℝ) *
        (thetaAP (upperEdge data width side value) (intersectionMod data part * prime) number -
        thetaAP (lowerEdge data width side value) (intersectionMod data part * prime) number) := by
  let modulus := intersectionMod data part * prime
  let lower := lowerEdge data width side value
  let upper := upperEdge data width side value
  have left : 0 ≤ lower := (exp_pos _).le.trans (window.low.trans (le_max_left _ _))
  have order : lower ≤ upper := edge_order ..
  have included : apPrimes lower modulus number ⊆ apPrimes upper modulus number := by
    intro tail present
    obtain ⟨primality, hit, bound⟩ := (apPrimes_mem left).mp present
    exact (apPrimes_mem (left.trans order)).mpr ⟨primality, hit, bound.trans order⟩
  have sets : ((primeSet data width residue side value part).filter
      (fun tail : ℕ => (tail : ZMod prime) = extraClass data residue side value prime)).filter
      (fun tail : ℕ => floorPoint width < (tail : ℝ)) =
      apPrimes upper modulus number \ apPrimes lower modulus number := by
    ext tail
    have both : tail ≡ number [MOD modulus] ↔
        (tail : ZMod (intersectionMod data part)) =
          residueClass (intersectionMod data part) data residue side value ∧
        (tail : ZMod prime) = extraClass data residue side value prime := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul (test.coprime inside),
        ← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff,
        (ZMod.natCast_eq_natCast_iff ..).mpr first, representative_hit side test.positive inside,
        last]
    have edges : lower < tail ∧ (tail : ℝ) ≤ upper ↔
        floorPoint width < (tail : ℝ) ∧ inPlate data width side value tail :=
      edge_iff test.positive (Nat.pos_of_ne_zero (mem_filter.mp member).2.1)
    rw [mem_filter, mem_filter, mem_primeSet, mem_sdiff, apPrimes_mem (left.trans order),
      apPrimes_mem left, both]
    constructor
    · rintro ⟨⟨⟨primality, _, plate, hits⟩, extra⟩, above⟩
      obtain ⟨strict, close⟩ := edges.mpr ⟨above, plate⟩
      exact ⟨⟨primality, ⟨hits, extra⟩, close⟩, fun bad => strict.not_ge bad.2.2⟩
    · rintro ⟨⟨primality, hits, close⟩, excluded⟩
      have strict : lower < tail := lt_of_not_ge fun bad => excluded ⟨primality, hits, bad⟩
      obtain ⟨above, plate⟩ := edges.mp ⟨strict, close⟩
      exact ⟨⟨⟨primality, window.low.trans_lt above, plate, hits.1⟩, hits.2⟩, above⟩
  unfold fiberActual fiberLog
  rw [← sum_filter, ← mul_sum]
  unfold logWeight
  rw [← sum_filter, sets, sum_sdiff_eq_sub included]
  rfl

end Jacobsthal.Page
