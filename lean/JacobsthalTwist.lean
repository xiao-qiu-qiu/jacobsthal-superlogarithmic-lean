import JacobsthalPositiveEstimate
import JacobsthalRoughZone

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

structure CoFactor (key : Source) (low factor : ℕ) : Prop where
  pos : 0 < factor
  sign : key.2 (factor : ZMod key.1) = 1
  rough : ∀ prime : ℕ, prime.Prime → prime ≤ low → ¬prime ∣ factor

theorem cofactor_product {key : Source} {low amount : ℕ} {part : Finset ℕ}
    (inside : part ⊆ splitPrimes key low amount) :
    CoFactor key low (∏ prime ∈ part, prime) := by
  have valid (prime : ℕ) (listed : prime ∈ part) :=
    Nat.prime_of_mem_primesLE (mem_filter.mp (inside listed)).1
  refine ⟨Nat.pos_of_ne_zero (prime_set_product valid).1, ?_, ?_⟩
  · rw [Nat.cast_prod, map_prod]
    exact prod_eq_one fun _ listed => (mem_filter.mp (inside listed)).2.2
  intro prime primality small
  refine primality.prime.not_dvd_finsetProd fun other listed divides => ?_
  have same := (Nat.prime_dvd_prime_iff_eq primality (valid other listed)).mp divides
  exact (mem_filter.mp (inside listed)).2.1.not_ge (same ▸ small)

variable {key : Source} {data : EndData} {width value factor number : ℕ}
    {residue : ℕ → ℕ} {part : Finset ℕ} {side : Bool}

theorem CoFactor.coprime (fact : CoFactor key data.low factor)
    (params : data.LayerParams width residue (law data width residue))
    (inside : part ⊆ active data width residue value) :
    Nat.Coprime factor (intersectionMod data part) := by
  refine Nat.coprime_mul_iff_right.mpr ⟨?_, Nat.coprime_prod_right_iff.mpr ?_⟩
  · apply Nat.Coprime.symm
    exact Nat.coprime_of_dvd fun prime primality divides => fact.rough prime primality
      ((Nat.le_of_dvd params.geometry.denominator_pos divides).trans params.geometry.denominator_low)
  · intro prime listed
    have primality := active_prime (inside listed)
    exact (primality.coprime_iff_not_dvd.mpr
      (fact.rough prime primality (active_small params (inside listed)))).symm

def displacement (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value factor number : ℕ) :=
  (oriented side (data.signedValue (base data residue).val) - (value : ℤ) * (factor * number)).natAbs

theorem displacement_iff (positive : 0 < data.denominator)
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value) :
    intersectionMod data part ∣ displacement data residue side value factor number ↔
      ((factor * number : ℕ) : ZMod (intersectionMod data part)) =
        residueClass (intersectionMod data part) data residue side value := by
  have unit : Nat.Coprime value (intersectionMod data part) := active_value positive member inside
  rw [residueClass_iff data residue side unit, Int.modEq_iff_dvd,
    Int.natCast_dvd, displacement, Int.natCast_mul]

theorem twist_iff (fact : CoFactor key data.low factor)
    (params : data.LayerParams width residue (law data width residue))
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value) :
    intersectionMod data part ∣ displacement data residue side value factor number ↔
      number ≡ representative data residue side (value * factor) part [MOD intersectionMod data part] := by
  have pos := params.geometry.denominator_pos
  let : NeZero (intersectionMod data part) := ⟨(intersectionMod_pos pos inside).ne'⟩
  have unit : Nat.Coprime (value * factor) (intersectionMod data part) := Nat.coprime_mul_iff_left.mpr
    ⟨active_value pos member inside, fact.coprime params inside⟩
  rw [← ZMod.natCast_eq_natCast_iff, representative, ZMod.natCast_zmod_val,
    residueClass_iff data residue side unit, Int.modEq_iff_dvd, Int.natCast_dvd, displacement,
    Int.natCast_mul, mul_assoc]

theorem twist_unit (side : Bool) (fact : CoFactor key data.low factor)
    (params : data.LayerParams width residue (law data width residue))
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value) :
    Nat.Coprime (representative data residue side (value * factor) part) (intersectionMod data part) := by
  have pos := params.geometry.denominator_pos
  let : NeZero (intersectionMod data part) := ⟨(intersectionMod_pos pos inside).ne'⟩
  rw [← ZMod.isUnit_iff_coprime, representative, ZMod.natCast_zmod_val]
  exact residueClass_unit data residue side
    (Nat.coprime_mul_iff_left.mpr ⟨active_value pos member inside, fact.coprime params inside⟩)
    (active_signed pos params.reduced inside)

theorem Family.twist_symbol (family : Family) (side : Bool)
    (fact : CoFactor (family.key width) data.low factor)
    (params : data.LayerParams width residue (law data width residue))
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value) :
    family.symbol width (intersectionMod data part) (representative data residue side (value * factor) part) =
      family.symbol width (intersectionMod data part) (representative data residue side value part) := by
  have pos := params.geometry.denominator_pos
  let entry := representative data residue side (value * factor) part
  have hits := (displacement_iff (factor := factor) (number := entry) (side := side)
    pos member inside).mp ((twist_iff fact params member inside).mpr (Nat.ModEq.refl _))
  rw [family.symbol_eq side pos params.reduced member inside]
  unfold symbol
  split
  · rename_i divides
    have sign := family.intersection_sign side pos params.reduced member inside divides hits
    rw [Nat.cast_mul, map_mul, fact.sign, one_mul] at sign
    rw [sign]
    split <;> simp
  · rfl

end Jacobsthal.Page
