import JacobsthalRoughBijection
import JacobsthalTwoClasses

open Finset H2ANT.DirichletLFunctions

namespace Jacobsthal.Page

theorem split_weight {key : Source} {number : ℕ} (real : IsReal key.2)
    (square : Squarefree number) (unit : Nat.Coprime number key.1)
    (positive : 0 < divisorWeight key number) :
    ∀ prime ∈ number.primeFactors, key.2 (prime : ZMod key.1) = 1 := by
  intro prime member
  have primality := Nat.prime_of_mem_primeFactors member
  have divides := Nat.dvd_of_mem_primeFactors member
  have nonzero : key.2 (prime : ZMod key.1) ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr ((ZMod.isUnit_iff_coprime _ _).mpr (unit.of_dvd_left divides))
  refine (((isReal_iff_apply_mem _).mp real _).resolve_left nonzero).resolve_right ?_
  intro negative
  have vanishes : key.2.zetaMul prime = 0 := by
    rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply, primality.divisors,
      sum_pair primality.ne_one.symm, ← key.2.apply_eq_toArithmeticFunction_apply Nat.one_ne_zero,
      ← key.2.apply_eq_toArithmeticFunction_apply primality.ne_zero, Nat.cast_one, map_one,
      negative, add_neg_cancel]
  have zero := key.2.isMultiplicative_zetaMul.eq_zero_of_squarefree_of_dvd_eq_zero
    square divides vanishes
  rw [divisorWeight_eq, zero, Complex.zero_re] at positive
  exact lt_irrefl _ positive

theorem squarefree_weight_le (key : Source) {number : ℕ} (square : Squarefree number) :
    divisorWeight key number ≤ (2 : ℝ) ^ number.primeFactors.card := by
  have bound := Rectangle.part_divisors number.primeFactors
    (fun _ listed => Nat.prime_of_mem_primeFactors listed)
  rw [Nat.prod_primeFactors_of_squarefree square] at bound
  exact (divisorWeight_le key number).trans (by exact_mod_cast bound)

end Jacobsthal.Page
