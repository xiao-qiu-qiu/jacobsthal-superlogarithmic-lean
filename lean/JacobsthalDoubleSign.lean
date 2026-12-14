import JacobsthalParitySign
import JacobsthalCongruence

open Finset H2ANT.DirichletLFunctions

namespace Jacobsthal.Page

variable {data : EndData} {residue : ℕ → ℕ} {point value tail width modulus : ℕ} {side : Bool}

theorem Family.marked_of_positive (family : Family) (positive : 0 < (family.key width).1) :
    Marked (limitAt width) family.radius (family.key width) (family.beta width) :=
  (family.picked width).choice.resolve_left (fun absent => positive.ne' absent.1)

theorem opposite_lift (reduced : Nat.Coprime data.denominator data.numerator.natAbs)
    (even : 2 ∣ data.denominator)
    (avoids : point % 2 ≠ residue 2 % 2) (large : 2 ≤ data.low)
    (double : modulus ∣ 2 * data.denominator) :
    (data.signedValue point : ZMod modulus) =
      (data.signedValue (base data residue).val : ZMod modulus) *
        (1 + (data.denominator : ZMod modulus)) := by
  let start := (base data residue).val
  have different : point % 2 ≠ start % 2 := fun same =>
    avoids (same.trans (base_hits (data := data) residue Nat.prime_two large))
  have odd : ¬ (2 : ℤ) ∣ data.signedValue start := by
    intro divides
    have factor : (2 : ℤ) ∣ data.denominator := by exact_mod_cast even
    have other : (2 : ℤ) ∣ data.numerator := by
      simpa only [EndData.signedValue, sub_sub_cancel] using
        dvd_sub (dvd_mul_of_dvd_left factor (start : ℤ)) divides
    have both := Nat.dvd_gcd even (Int.natCast_dvd.mp (by simpa using other :
      ((2 : ℕ) : ℤ) ∣ data.numerator))
    rw [reduced.gcd_eq_one] at both
    exact Nat.prime_two.not_dvd_one both
  have parity : (2 : ℤ) ∣ (point : ℤ) - start - data.signedValue start := by omega
  have lifted : data.signedValue point ≡
      data.signedValue start * (1 + data.denominator : ℤ) [ZMOD modulus] := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    apply dvd_trans (Int.natCast_dvd_natCast.mpr double)
    rw [Int.natCast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, mul_comm (2 : ℤ)]
    have diff : data.signedValue point - data.signedValue start * (1 + data.denominator : ℤ) =
        (data.denominator : ℤ) * ((point : ℤ) - start - data.signedValue start) := by
      unfold EndData.signedValue
      ring
    rw [diff]
    exact mul_dvd_mul_left _ parity
  simpa only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast] using
    (ZMod.intCast_eq_intCast_iff ..).mpr lifted

theorem tail_lift (coprime : Nat.Coprime value modulus)
    (identity : data.signedValue point = oriented side ((value : ℤ) * tail))
    {factor : ZMod modulus}
    (relation : (data.signedValue point : ZMod modulus) =
      (data.signedValue (base data residue).val : ZMod modulus) * factor) :
    (tail : ZMod modulus) = residueClass modulus data residue side value * factor := by
  have unit := (ZMod.isUnit_iff_coprime _ _).mpr coprime
  rw [← unit.mul_right_inj, residueClass, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ZMod.mul_inv_of_unit _ unit, one_mul, mul_assoc, ← relation, identity]
  cases side <;> simp [oriented]

end Jacobsthal.Page
