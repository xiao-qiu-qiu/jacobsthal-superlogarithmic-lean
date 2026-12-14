import JacobsthalDivisorWeight
import JacobsthalSmallFiber

open Real Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

def RoughAt (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (profile : Character.Profile)
    (value point : ℕ) : Prop :=
  (∀ prime : ℕ, prime.Prime → prime ≤ data.low → point % prime ≠ residue prime % prime) ∧
  profile.coefficient (decide (0 < data.signedValue point)) value = 1 ∧
  (data.signedValue point).natAbs = value * tailAt data value point ∧
  exp (90 / 100 * log width) < (tailAt data value point : ℝ) ∧
  ∀ prime : ℕ, prime.Prime → prime ≤ data.low → ¬prime ∣ tailAt data value point

def Family.roughWeight (family : Family) (data : EndData) (width : ℕ)
    (residue : ℕ → ℕ) (point : ℕ) : ℝ :=
  ∑ value ∈ (law data width residue).samples with
      RoughAt data width residue (family.profile data width residue) value point,
    divisorWeight (family.key width) (tailAt data value point)

variable {data : EndData} {residue : ℕ → ℕ} {width value other point tail : ℕ}
    {profile : Character.Profile}

theorem RoughAt.coprime (hit : RoughAt data width residue profile value point)
    (member : other ∈ (law data width residue).samples) :
    Nat.Coprime other (tailAt data value point) := by
  refine Nat.coprime_of_dvd fun prime primality divides => ?_
  obtain ⟨nonzero, factors⟩ := (mem_filter.mp member).2
  have listed := factors (primality.mem_primeFactors divides nonzero)
  exact hit.2.2.2.2 prime primality ((pool_iff data width residue prime).mp listed).2.1

theorem RoughAt.unique (first : RoughAt data width residue profile value point)
    (second : RoughAt data width residue profile other point)
    (left : value ∈ (law data width residue).samples)
    (right : other ∈ (law data width residue).samples) : value = other := by
  have equal := first.2.2.1.symm.trans second.2.2.1
  apply Nat.dvd_antisymm
  · apply (second.coprime left).dvd_of_dvd_mul_right
    rw [← equal]
    exact dvd_mul_right _ _
  · apply (first.coprime right).dvd_of_dvd_mul_right
    rw [equal]
    exact dvd_mul_right _ _

theorem rough_of_split (window : Window width) (shape : data.Parameters width)
    (sifted : ∀ prime : ℕ, prime.Prime → prime ≤ data.low → point % prime ≠ residue prime % prime)
    (chosen : profile.coefficient (decide (0 < data.signedValue point)) value = 1)
    (positive : 0 < value) (valid : data.splitAt width point value tail) :
    RoughAt data width residue profile value point := by
  refine ⟨sifted, chosen, ?_⟩
  rw [tailAt_eq positive valid]
  refine ⟨valid.1, valid.2.2.2.2, ?_⟩
  intro prime primality small divides
  have equal := (Nat.prime_dvd_prime_iff_eq primality valid.2.2.2.1).mp divides
  have high : data.large < tail := Nat.cast_lt (α := ℝ) |>.mp
    ((shape.upper.trans (exp_le_exp.mpr (by linarith only [window.large]))).trans_lt
      valid.2.2.2.2)
  exact high.not_ge (equal ▸ small.trans (window.low_le shape))

theorem Family.rough_value (family : Family)
    (member : value ∈ (law data width residue).samples)
    (hit : RoughAt data width residue (family.profile data width residue) value point) :
    family.roughWeight data width residue point =
      divisorWeight (family.key width) (tailAt data value point) := by
  refine sum_eq_single_of_mem value (mem_filter.mpr ⟨member, hit⟩) ?_
  intro other listed different
  obtain ⟨right, second⟩ := mem_filter.mp listed
  exact (different (second.unique hit right member)).elim

end Jacobsthal.Page
