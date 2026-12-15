import JacobsthalPageProfile

open H2ANT.DirichletLFunctions

namespace Jacobsthal.Page

private theorem kernel_lifts {modulus denominator : ℕ} [NeZero modulus]
    (double : modulus ∣ 2 * denominator) (missing : ¬ modulus ∣ denominator)
    (entry : (ZMod modulus)ˣ)
    (inside : ZMod.unitsMap (Nat.gcd_dvd_left modulus denominator) entry = 1) :
    entry.val = 1 ∨ entry.val = 1 + (denominator : ZMod modulus) := by
  let divisor := Nat.gcd modulus denominator
  let offset := entry.val - 1
  have minor : divisor ∣ offset.val := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val]
    change ZMod.castHom (Nat.gcd_dvd_left modulus denominator) (ZMod divisor)
      (entry.val - 1) = 0
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val inside
  have twice : modulus ∣ 2 * divisor := by
    unfold divisor
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (Nat.dvd_mul_left _ _) double
  have half (amount : ℕ) (annihilated : modulus ∣ 2 * amount) :
      (amount : ZMod modulus) = 0 ∨ 2 * (amount : ZMod modulus).val = modulus := by
    apply (ZMod.neg_eq_self_iff _).mp
    rw [neg_eq_iff_add_eq_zero, ← two_mul, ← Nat.cast_two, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr annihilated
  have candidates := half offset.val (twice.trans (Nat.mul_dvd_mul_left 2 minor))
  rw [ZMod.natCast_zmod_val] at candidates
  rcases candidates with zero | midway
  · exact Or.inl (sub_eq_zero.mp zero)
  have other := (half denominator double).resolve_left fun zero =>
    missing ((ZMod.natCast_eq_zero_iff _ _).mp zero)
  have equal : offset = (denominator : ZMod modulus) :=
    ZMod.val_injective modulus (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (midway.trans other.symm))
  exact Or.inr ((sub_eq_iff_eq_add.mp equal).trans (add_comm _ _))

theorem parity_sign {key : Source} {denominator : ℕ} (positive : 0 < key.1)
    (primitive : key.2.IsPrimitive) (real : IsReal key.2)
    (double : key.1 ∣ 2 * denominator) (missing : ¬ key.1 ∣ denominator) :
    key.2 ((1 : ZMod key.1) + (denominator : ZMod key.1)) = -1 := by
  let valid : NeZero key.1 := ⟨positive.ne'⟩
  by_contra different
  have induces : key.2.FactorsThrough (Nat.gcd key.1 denominator) := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap
      (Nat.gcd_dvd_left key.1 denominator)).mpr
    intro entry inside
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
    rcases kernel_lifts double missing entry (MonoidHom.mem_ker.mp inside) with trivial | lifted
    · rw [trivial, map_one]
    have nonzero : key.2 entry.val ≠ 0 := MulChar.apply_ne_zero_iff.mpr entry.isUnit
    exact (((isReal_iff_apply_mem _).mp real entry.val).resolve_left nonzero).resolve_right
      fun negative => different (lifted ▸ negative)
  have divides := DirichletCharacter.conductor_dvd_of_mem_conductorSet key.2
    (d := Nat.gcd key.1 denominator) induces
  rw [show key.2.conductor = key.1 from primitive] at divides
  exact missing (divides.trans (Nat.gcd_dvd_right _ _))

end Jacobsthal.Page
