import JacobsthalTwist

open Real Finset H2ANT.PrimeDistribution
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

def twistBase (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value factor : ℕ)
    (left right : ℝ) :=
  (Ioc ⌊left⌋₊ ⌊right⌋₊).filter fun number : ℕ =>
    number.Prime ∧ data.denominator ∣ displacement data residue side value factor number

def twistHit (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value factor prime number : ℕ) :=
  data.denominator * prime ∣ displacement data residue side value factor number

def twistClear (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool)
    (value factor : ℕ) (left right : ℝ) :=
  Bonferroni.clear (twistBase data residue side value factor left right)
    (twistHit data residue side value factor) (active data width residue value)

def twistActual (data : EndData) (residue : ℕ → ℕ) (side : Bool)
    (value factor : ℕ) (left right : ℝ) (part : Finset ℕ) :=
  ∑ number ∈ Bonferroni.meet (twistBase data residue side value factor left right)
    (twistHit data residue side value factor) part, log number

private theorem join_divisibility {step amount : ℕ} {part : Finset ℕ}
    (positive : 0 < step) (valid : ∀ prime ∈ part, Nat.Prime prime) :
    (step ∣ amount ∧ ∀ prime ∈ part, step * prime ∣ amount) ↔
      step * (∏ prime ∈ part, prime) ∣ amount := by
  constructor
  · rintro ⟨⟨quotient, rfl⟩, hits⟩
    exact Nat.mul_dvd_mul_left step (prod_primes_dvd quotient
      (fun prime member => (valid prime member).prime)
      (fun prime member => Nat.dvd_of_mul_dvd_mul_left positive (hits prime member)))
  · intro divides
    exact ⟨(dvd_mul_right _ _).trans divides, fun prime member =>
      (Nat.mul_dvd_mul_left step (dvd_prod_of_mem (fun number => number) member)).trans divides⟩

variable {key : Source} {data : EndData} {width value factor : ℕ} {residue : ℕ → ℕ}
    {part : Finset ℕ} {left right : ℝ}

theorem twist_actual (side : Bool) (fact : CoFactor key data.low factor)
    (params : data.LayerParams width residue (law data width residue))
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value) (order : left ≤ right) :
    twistActual data residue side value factor left right part =
      thetaAP right (intersectionMod data part) (representative data residue side (value * factor) part) -
      thetaAP left (intersectionMod data part) (representative data residue side (value * factor) part) := by
  let entry := representative data residue side (value * factor) part
  let modulus := intersectionMod data part
  have equal : Bonferroni.meet (twistBase data residue side value factor left right)
      (twistHit data residue side value factor) part =
      (Ioc ⌊left⌋₊ ⌊right⌋₊).filter fun number => number.Prime ∧ number ≡ entry [MOD modulus] := by
    ext number
    rw [Bonferroni.meet, mem_filter, twistBase, mem_filter, mem_filter]
    simp only [twistHit, and_assoc]
    rw [join_divisibility params.geometry.denominator_pos
      (fun _ listed => active_prime (inside listed))]
    exact and_congr_right' (and_congr_right' (twist_iff fact params member inside))
  rw [twistActual, equal, thetaAP_eq_sum_Ioc, thetaAP_eq_sum_Ioc, eq_sub_iff_add_eq, add_comm]
  simp only [sum_filter]
  exact sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono order)

theorem twist_truncated (side : Bool) (data : EndData) (width value factor : ℕ)
    (residue : ℕ → ℕ) (left right : ℝ) (positive : 1 ≤ cutOrder width)
    (model : Finset ℕ → ℝ) :
    |(∑ number ∈ twistClear data width residue side value factor left right, log number) -
      ∑ part ∈ (active data width residue value).powerset, (-1 : ℝ) ^ part.card * model part| ≤
      2 * (∑ part ∈ smallParts (active data width residue value) width,
        |twistActual data residue side value factor left right part - model part|) +
      2 * (∑ part ∈ (active data width residue value).powerset with cutOrder width ≤ part.card,
        |model part|) :=
  truncated_error _ _ _ _ _ (Bonferroni.weighted (active data width residue value)
    (twistBase data residue side value factor left right) (twistHit data residue side value factor)
    (fun number => log number) (fun _ _ => log_natCast_nonneg _) positive)

end Jacobsthal.Page
