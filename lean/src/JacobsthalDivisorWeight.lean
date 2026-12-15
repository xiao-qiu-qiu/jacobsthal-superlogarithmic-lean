import JacobsthalPageProfile

open Finset H2ANT.DirichletLFunctions
open scoped ComplexOrder

namespace Jacobsthal.Page

noncomputable def divisorWeight (key : Source) (number : ℕ) : ℝ :=
  ∑ divisor ∈ number.divisors, (key.2 (divisor : ZMod key.1)).re

theorem divisorWeight_eq (key : Source) (number : ℕ) :
    divisorWeight key number = (key.2.zetaMul number).re := by
  rw [divisorWeight, DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply,
    Complex.re_sum]
  refine sum_congr rfl fun divisor member => ?_
  exact congrArg Complex.re (key.2.apply_eq_toArithmeticFunction_apply
    (Nat.pos_of_mem_divisors member).ne')

theorem divisorWeight_nonneg {key : Source} (real : IsReal key.2) (number : ℕ) :
    0 ≤ divisorWeight key number := by
  rw [divisorWeight_eq]
  exact (Complex.nonneg_iff.mp (DirichletCharacter.zetaMul_nonneg
    ((isReal_iff_sq_eq_one key.2).mp real) number)).1

theorem divisorWeight_prime {key : Source} {number : ℕ} (prime : number.Prime)
    (positive : key.2 (number : ZMod key.1) = 1) : divisorWeight key number = 2 := by
  rw [divisorWeight, prime.divisors, sum_pair prime.ne_one.symm, Nat.cast_one,
    map_one, positive, Complex.one_re, one_add_one_eq_two]

theorem divisorWeight_le (key : Source) (number : ℕ) :
    divisorWeight key number ≤ (number.divisors.card : ℝ) := by
  calc
    _ ≤ ∑ _divisor ∈ number.divisors, (1 : ℝ) :=
      sum_le_sum fun divisor _ => (Complex.re_le_norm _).trans (key.2.norm_le_one divisor)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

end Jacobsthal.Page
