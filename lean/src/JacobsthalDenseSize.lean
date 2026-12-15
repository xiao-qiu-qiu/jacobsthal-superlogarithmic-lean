import JacobsthalIntersectionSize

open Finset Real Filter

namespace Jacobsthal.Page

private theorem dense_product {data : EndData} {width : ℕ} {part : Finset ℕ}
    (positive : 0 < log width) (shape : data.Parameters width)
    (member : part ∈ smallParts (Nat.primesLE data.low) width) :
    ((∏ prime ∈ part, prime : ℕ) : ℝ) ≤ exp (log width ^ (0.16 : ℝ)) := by
  obtain ⟨inside, short⟩ := mem_smallParts.mp member
  have length : (part.card : ℝ) ≤ log width ^ (0.06 : ℝ) :=
    (Nat.le_floor_iff (rpow_nonneg positive.le _)).mp short
  have bound (prime : ℕ) (listed : prime ∈ part) : (prime : ℝ) ≤ exp (log width ^ (0.1 : ℝ)) := by
    have small := (Nat.mem_primesLE.mp (inside listed)).1
    rw [shape.low_eq] at small
    exact (Nat.le_floor_iff (exp_pos _).le).mp small
  rw [Nat.cast_prod]
  refine (prod_le_prod₀ (s := part) (g := fun _ => exp (log width ^ (0.1 : ℝ)))
    (fun prime _ => Nat.cast_nonneg prime) bound).trans ?_
  rw [prod_const, ← exp_nat_mul, exp_le_exp]
  refine (mul_le_mul_of_nonneg_right length (rpow_nonneg positive.le _)).trans_eq ?_
  rw [← rpow_add positive, show (0.06 : ℝ) + 0.1 = 0.16 by norm_num]

theorem dense_size : ∀ᶠ width : ℕ in atTop, 1 ≤ cutOrder width ∧
    ∀ data : EndData, data.Parameters width →
      ((smallParts (Nat.primesLE data.low) width).card : ℝ) ≤ exp (log width ^ (0.2 : ℝ)) ∧
      ∀ part ∈ smallParts (Nat.primesLE data.low) width,
        (((2 * data.denominator) * ∏ prime ∈ part, prime : ℕ) : ℝ) ≤
          exp (log width ^ (0.2 : ℝ)) ∧
        (2 : ℝ) ^ part.card ≤ exp (log width ^ (0.2 : ℝ)) := by
  have grows : Tendsto (fun width : ℕ => log width ^ (0.04 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.04)).comp log_budget_limit
  filter_upwards [size_bounds, log_budget_limit.eventually_ge_atTop 1,
    grows.eventually_ge_atTop 3] with width known large enough
  have positive := zero_lt_one.trans_le large
  have expand := exp_le_exp.mpr
    (rpow_le_rpow_of_exponent_le large (by norm_num : (0.16 : ℝ) ≤ 0.2))
  refine ⟨known.1, ?_⟩
  intro data shape
  let family := smallParts (Nat.primesLE data.low) width
  have valid (part : Finset ℕ) (member : part ∈ family) (prime : ℕ) (listed : prime ∈ part) :=
    Nat.prime_of_mem_primesLE ((mem_smallParts.mp member).1 listed)
  constructor
  · have count : family.card ≤ (Icc 1 ⌊exp (log width ^ (0.16 : ℝ))⌋₊).card := by
      refine card_le_card_of_injOn (fun part : Finset ℕ => ∏ prime ∈ part, prime) ?_ ?_
      · intro part member
        exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (prime_set_product (valid part member)).1,
          Nat.le_floor (dense_product positive shape member)⟩
      · intro first firstMem second secondMem same
        exact (prime_set_product (valid first firstMem)).2.symm.trans
          ((congrArg Nat.primeFactors same).trans (prime_set_product (valid second secondMem)).2)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at count
    exact ((Nat.le_floor_iff (exp_pos _).le).mp count).trans expand
  intro part member
  have product := dense_product positive shape member
  constructor
  · have two : 2 ≤ exp (log width ^ (0.04 : ℝ)) := by
      linarith only [enough, add_one_le_exp (log width ^ (0.04 : ℝ))]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_two]
    refine (mul_le_mul (mul_le_mul two shape.height (Nat.cast_nonneg _) (exp_pos _).le)
      product (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    calc
      _ ≤ 3 * log width ^ (0.16 : ℝ) := by
        linarith only [rpow_le_rpow_of_exponent_le large (by norm_num : (0.04 : ℝ) ≤ 0.16)]
      _ ≤ log width ^ (0.04 : ℝ) * log width ^ (0.16 : ℝ) :=
        mul_le_mul_of_nonneg_right enough (rpow_nonneg positive.le _)
      _ = log width ^ (0.2 : ℝ) := by
        rw [← rpow_add positive, show (0.04 : ℝ) + 0.16 = 0.2 by norm_num]
  · refine le_trans ?_ (product.trans expand)
    rw [Nat.cast_prod, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => by norm_num) fun prime listed => ?_
    exact_mod_cast (valid part member prime listed).two_le

end Jacobsthal.Page
