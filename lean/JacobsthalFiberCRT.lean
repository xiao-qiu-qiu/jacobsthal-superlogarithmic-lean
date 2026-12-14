import JacobsthalCongruence

open Finset

noncomputable section

namespace Jacobsthal.Page

def extraClass (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value prime : ℕ) : ZMod prime :=
  (value : ZMod prime)⁻¹ * (if side then 1 else -1) *
    (data.signedValue (residue prime) : ZMod prime)

structure FiberPrime (data : EndData) (residue : ℕ → ℕ) (prime : ℕ) : Prop where
  isPrime : prime.Prime
  above : data.low < prime
  different : ¬ data.numerator ≡ (data.denominator : ℤ) * residue prime [ZMOD prime]
  large : 2 ≤ data.low
  small : data.denominator ≤ data.low
  positive : 0 < data.denominator

namespace FiberPrime

variable {data : EndData} {residue : ℕ → ℕ} {prime width value point tail : ℕ}
    {side : Bool} {part : Finset ℕ}

theorem odd (test : FiberPrime data residue prime) : 2 < prime :=
  test.large.trans_lt test.above

theorem denominator_coprime (test : FiberPrime data residue prime) :
    Nat.Coprime data.denominator prime :=
  (test.isPrime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt test.positive (test.small.trans_lt test.above))).symm

theorem value_coprime (test : FiberPrime data residue prime)
    (member : value ∈ (law data width residue).samples) : Nat.Coprime value prime := by
  obtain ⟨nonzero, factors⟩ := (mem_filter.mp member).2
  apply Nat.Coprime.symm
  apply test.isPrime.coprime_iff_not_dvd.mpr
  intro divides
  have listed := factors (test.isPrime.mem_primeFactors divides nonzero)
  exact test.above.not_ge ((pool_iff data width residue prime).mp listed).2.1

theorem coprime (test : FiberPrime data residue prime)
    (inside : part ⊆ active data width residue value) :
    Nat.Coprime (intersectionMod data part) prime := by
  apply Nat.Coprime.symm
  refine Nat.coprime_mul_iff_right.mpr
    ⟨test.denominator_coprime.symm, Nat.coprime_prod_right_iff.mpr ?_⟩
  intro other belongs
  have listed := inside belongs
  have small : other ≤ data.low := by
    rcases mem_union.mp listed with factor | allowed
    · exact (Nat.le_of_mem_primeFactors factor).trans test.small
    · exact ((pool_iff data width residue other).mp (mem_filter.mp allowed).1).2.1
  exact (Nat.coprime_primes test.isPrime (active_prime listed)).mpr (small.trans_lt test.above).ne'

theorem unit (test : FiberPrime data residue prime) (side : Bool)
    (member : value ∈ (law data width residue).samples) :
    IsUnit (extraClass data residue side value prime) := by
  have valid := (ZMod.isUnit_iff_coprime _ _).mpr (test.value_coprime member)
  have inverse : IsUnit (value : ZMod prime)⁻¹ :=
    IsUnit.mul_iff.mp ((ZMod.mul_inv_of_unit _ valid).symm ▸ isUnit_one :
      IsUnit ((value : ZMod prime) * (value : ZMod prime)⁻¹)) |>.2
  have reduced : Nat.Coprime prime (data.signedValue (residue prime)).natAbs := by
    exact test.isPrime.coprime_iff_not_dvd.mpr fun divides =>
      test.different (Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr divides))
  refine (inverse.mul ?_).mul ?_
  · split <;> simp
  · rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one,
      Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact reduced.gcd_eq_one

theorem hit_iff (test : FiberPrime data residue prime)
    (member : value ∈ (law data width residue).samples)
    (identity : data.signedValue point = oriented side ((value : ℤ) * tail)) :
    point % prime = residue prime % prime ↔
      (tail : ZMod prime) = extraClass data residue side value prime := by
  have denominator := (ZMod.isUnit_iff_coprime _ _).mpr test.denominator_coprime
  have signed : point % prime = residue prime % prime ↔
      (data.signedValue point : ZMod prime) = (data.signedValue (residue prime) : ZMod prime) := by
    rw [← ZMod.natCast_eq_natCast_iff']
    simp only [EndData.signedValue, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_left_inj,
      denominator.mul_right_inj]
  have valid := (ZMod.isUnit_iff_coprime _ _).mpr (test.value_coprime member)
  rw [signed, identity, ← valid.mul_right_inj (b := (tail : ZMod prime)),
    extraClass, ← mul_assoc, ← mul_assoc, ZMod.mul_inv_of_unit _ valid, one_mul]
  cases side <;> simp [oriented, neg_eq_iff_eq_neg]

end FiberPrime

end Jacobsthal.Page
