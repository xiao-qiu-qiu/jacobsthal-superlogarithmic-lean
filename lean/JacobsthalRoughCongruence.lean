import JacobsthalFiberCRT

open Finset

namespace Jacobsthal.Page

def roughBad (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value prime tail : ℕ) : Prop :=
  prime ∣ tail ∨ oriented side ((value : ℤ) * tail) ≡ data.signedValue (residue prime)
    [ZMOD ↑(data.denominator * prime)]

variable {data : EndData} {residue : ℕ → ℕ} {side : Bool}
    {width value prime point tail other : ℕ}

theorem roughBad_class (primality : prime.Prime)
    (member : value ∈ (law data width residue).samples)
    (bad : roughBad data residue side value prime tail) :
    prime ∣ tail ∨ tail ≡ (extraClass data residue side value prime).val [MOD prime] := by
  rcases bad with factor | hit
  · exact Or.inl factor
  right
  have reduced := hit.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left prime data.denominator))
  have coprime : Nat.Coprime value prime := by
    apply Nat.Coprime.symm
    apply primality.coprime_iff_not_dvd.mpr
    intro divides
    obtain ⟨nonzero, factors⟩ := (mem_filter.mp member).2
    have listed := factors (primality.mem_primeFactors divides nonzero)
    have different := ((pool_iff data width residue prime).mp listed).2.2.2
    have product : (prime : ℤ) ∣ (value : ℤ) * tail :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr divides) _
    have zero : (prime : ℤ) ∣ oriented side ((value : ℤ) * tail) := by
      cases side <;> simp [oriented, product]
    exact different (Int.modEq_iff_dvd.mpr
      (Int.modEq_zero_iff_dvd.mp (reduced.symm.trans (Int.modEq_zero_iff_dvd.mpr zero))))
  let : NeZero prime := ⟨primality.ne_zero⟩
  have unit := (ZMod.isUnit_iff_coprime _ _).mpr coprime
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ← unit.mul_right_inj,
    extraClass, ← mul_assoc, ← mul_assoc, ZMod.mul_inv_of_unit _ unit, one_mul]
  rw [← ZMod.intCast_eq_intCast_iff] at reduced
  cases side <;> simpa [oriented, neg_eq_iff_eq_neg] using reduced

theorem roughBad_iff (positive : 0 < data.denominator)
    (identity : data.signedValue point = oriented side ((value : ℤ) * tail)) :
    roughBad data residue side value prime tail ↔
      prime ∣ tail ∨ point % prime = residue prime % prime := by
  change _ ↔ prime ∣ tail ∨ point ≡ residue prime [MOD prime]
  rw [roughBad, signed_congruence positive, identity]

theorem roughBad_transfer (congruent : tail ≡ other [MOD data.denominator * prime])
    (bad : roughBad data residue side value prime tail) :
    roughBad data residue side value prime other := by
  rcases bad with factor | hit
  · have same := congruent.of_dvd (Nat.dvd_mul_left prime data.denominator)
    exact Or.inl (Nat.modEq_zero_iff_dvd.mp (same.symm.trans factor.modEq_zero_nat))
  have product := (Int.natCast_modEq_iff.mpr congruent.symm).mul_left (value : ℤ)
  have same : oriented side ((value : ℤ) * other) ≡ oriented side ((value : ℤ) * tail)
      [ZMOD ↑(data.denominator * prime)] := by
    cases side
    · exact product.neg
    · exact product
  exact Or.inr (same.trans hit)

end Jacobsthal.Page
