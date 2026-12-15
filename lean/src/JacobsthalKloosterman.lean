import Mathlib

open Finset ComplexConjugate

noncomputable section

namespace Jacobsthal.Kloosterman

variable {prime : ℕ} [Fact prime.Prime]

def sum (left right : ZMod prime) : ℂ :=
  ∑ unit : (ZMod prime)ˣ, ZMod.stdAddChar (left * (unit : ZMod prime) + right * (unit : ZMod prime)⁻¹)

abbrev Pair (modulus : ℕ) := (ZMod modulus)ˣ × (ZMod modulus)ˣ

abbrev Vector (modulus : ℕ) := ZMod modulus × ZMod modulus

def coordinates (pair : Pair prime) : Vector prime :=
  (pair.1.val + pair.2.val, pair.1.val⁻¹ + pair.2.val⁻¹)

def phase (frequency vector : Vector prime) : ZMod prime :=
  frequency.1 * vector.1 + frequency.2 * vector.2

def collision (first second : Pair prime) : ℝ :=
  if coordinates first = coordinates second then 1 else 0

theorem square_expansion (frequency : Vector prime) :
    (sum frequency.1 frequency.2) ^ 2 =
      ∑ pair : Pair prime, ZMod.stdAddChar (phase frequency (coordinates pair)) := by
  rw [Fintype.sum_prod_type, sum, pow_two, sum_mul]
  refine sum_congr rfl fun first _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun second _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  unfold phase coordinates
  dsimp
  ring

theorem fourth_expansion (frequency : Vector prime) :
    ((‖sum frequency.1 frequency.2‖ ^ 4 : ℝ) : ℂ) =
      ∑ first : Pair prime, ∑ second : Pair prime, ZMod.stdAddChar
        (phase frequency (coordinates first) - phase frequency (coordinates second)) := by
  have fourth (value : ℂ) : ((‖value‖ ^ 4 : ℝ) : ℂ) = value ^ 2 * conj (value ^ 2) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul]
  rw [fourth, square_expansion, map_sum, sum_mul]
  refine sum_congr rfl fun first _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun second _ => ?_
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

theorem orthogonality (first second : Pair prime) :
    (∑ frequency : Vector prime, ZMod.stdAddChar
      (phase frequency (coordinates first) - phase frequency (coordinates second))) =
      (((prime : ℝ) ^ 2 * collision first second : ℝ) : ℂ) := by
  let difference := (coordinates first).1 - (coordinates second).1
  let inverseDifference := (coordinates first).2 - (coordinates second).2
  calc
    _ = (∑ left : ZMod prime, ZMod.stdAddChar (left * difference)) *
        (∑ right : ZMod prime, ZMod.stdAddChar (right * inverseDifference)) := by
      rw [Fintype.sum_prod_type, sum_mul]
      refine sum_congr rfl fun left _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun right _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      dsimp [phase, difference, inverseDifference]
      ring
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar prime),
        AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar prime), ZMod.card]
      simp only [difference, inverseDifference, sub_eq_zero, collision, Prod.ext_iff]
      split_ifs <;> simp_all [pow_two]

theorem fourth_moment (modulus : ℕ) [Fact modulus.Prime] :
    ∑ frequency : Vector modulus, ‖sum frequency.1 frequency.2‖ ^ 4 =
      (modulus : ℝ) ^ 2 * ∑ first : Pair modulus, ∑ second : Pair modulus, collision first second := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [fourth_expansion]
  rw [sum_comm]
  simp_rw [mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun first _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun second _ => orthogonality first second

theorem equal_products {first second third fourth : ZMod prime}
    (firstNZ : first ≠ 0) (secondNZ : second ≠ 0) (thirdNZ : third ≠ 0) (fourthNZ : fourth ≠ 0)
    (nonzero : first + second ≠ 0) (equalSum : first + second = third + fourth)
    (equalInverse : first⁻¹ + second⁻¹ = third⁻¹ + fourth⁻¹) :
    first * second = third * fourth := by
  have formula (left right : ZMod prime) (leftNZ : left ≠ 0) (rightNZ : right ≠ 0) :
      left⁻¹ + right⁻¹ = (left + right) / (left * right) := by
    field_simp
    ring
  rw [formula first second firstNZ secondNZ, formula third fourth thirdNZ fourthNZ, ← equalSum,
    div_eq_div_iff (mul_ne_zero firstNZ secondNZ) (mul_ne_zero thirdNZ fourthNZ)] at equalInverse
  exact mul_left_cancel₀ nonzero equalInverse.symm

theorem classify_collision {first second : Pair prime} (equal : coordinates first = coordinates second) :
    second = first ∨ second = first.swap ∨ (first.2 = -first.1 ∧ second.2 = -second.1) := by
  have equalSum : first.1.val + first.2.val = second.1.val + second.2.val := congrArg Prod.fst equal
  by_cases zero : first.1.val + first.2.val = 0
  · have zeroSecond := equalSum.symm.trans zero
    right
    right
    exact ⟨Units.ext (eq_neg_of_add_eq_zero_right zero), Units.ext (eq_neg_of_add_eq_zero_right zeroSecond)⟩
  have products := equal_products first.1.ne_zero first.2.ne_zero second.1.ne_zero second.2.ne_zero
    zero equalSum (congrArg Prod.snd equal)
  have roots : (second.1.val - first.1.val) * (second.1.val - first.2.val) = 0 := by
    linear_combination products - second.1.val * equalSum
  rcases mul_eq_zero.mp roots with firstRoot | secondRoot
  · have firstEq := sub_eq_zero.mp firstRoot
    rw [firstEq] at equalSum
    exact Or.inl (Prod.ext (Units.ext firstEq) (Units.ext (add_left_cancel equalSum.symm)))
  · have secondEq := sub_eq_zero.mp secondRoot
    rw [secondEq, add_comm first.1.val] at equalSum
    exact Or.inr (Or.inl (Prod.ext (Units.ext secondEq) (Units.ext (add_left_cancel equalSum.symm))))

def opposite (pair : Pair prime) : ℝ := if pair.2 = -pair.1 then 1 else 0

theorem collision_bound (first second : Pair prime) :
    collision first second ≤ (if second = first then 1 else 0) +
      (if second = first.swap then 1 else 0) + opposite first * opposite second := by
  unfold collision opposite
  split
  · rename_i equal
    rcases classify_collision equal with same | swapped | both
    · rw [ite_eq_left same]
      split_ifs <;> norm_num
    · rw [ite_eq_left swapped]
      split_ifs <;> norm_num
    · rw [ite_eq_left both.1, ite_eq_left both.2]
      split_ifs <;> norm_num
  · split_ifs <;> norm_num

theorem count_opposite (modulus : ℕ) [Fact modulus.Prime] :
    ∑ pair : Pair modulus, opposite pair = (Fintype.card (ZMod modulus)ˣ : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp [opposite]

theorem count_collisions (modulus : ℕ) [Fact modulus.Prime] :
    ∑ first : Pair modulus, ∑ second : Pair modulus, collision first second ≤
      3 * (Fintype.card (ZMod modulus)ˣ : ℝ) ^ 2 := by
  refine le_trans (sum_le_sum fun first _ => sum_le_sum fun second _ => collision_bound first second) ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, count_opposite]
  simp [Pair, Fintype.card_prod]
  nlinarith

def scaled (left right : ZMod prime) (unit : (ZMod prime)ˣ) : Vector prime :=
  (left * unit.val, right * unit.val⁻¹)

theorem scaling (left right : ZMod prime) (unit : (ZMod prime)ˣ) :
    sum (scaled left right unit).1 (scaled left right unit).2 = sum left right := by
  apply Fintype.sum_equiv (Equiv.mulLeft unit)
  intro point
  congr 1
  simp only [scaled, Equiv.coe_mulLeft, Units.val_mul, mul_inv_rev]
  ring

theorem scaled_injective {left right : ZMod prime} (nonzero : left ≠ 0) :
    Function.Injective (scaled left right) := by
  intro first second equality
  exact Units.ext (mul_left_cancel₀ nonzero (congrArg Prod.fst equality))

theorem orbit_bound {left right : ZMod prime} (nonzero : left ≠ 0) :
    (Fintype.card (ZMod prime)ˣ : ℝ) * ‖sum left right‖ ^ 4 ≤
      ∑ frequency : Vector prime, ‖sum frequency.1 frequency.2‖ ^ 4 := by
  calc
    _ = ∑ _unit : (ZMod prime)ˣ, ‖sum left right‖ ^ 4 := by simp
    _ ≤ _ := by
      refine sum_le_sum_of_injOn (scaled left right) (scaled_injective nonzero).injOn
        (subset_univ _) ?_ (fun _ _ _ => by positivity)
      exact fun unit _ => (congrArg (fun value : ℂ => ‖value‖ ^ 4) (scaling left right unit)).symm.le

theorem fourth_bound {left right : ZMod prime} (nonzero : left ≠ 0) :
    ‖sum left right‖ ^ 4 ≤ 3 * (prime : ℝ) ^ 3 := by
  have countPositive : (0 : ℝ) < Fintype.card (ZMod prime)ˣ := by
    exact_mod_cast Fintype.card_pos
  have countBound : (Fintype.card (ZMod prime)ˣ : ℝ) ≤ prime := by
    exact_mod_cast (ZMod.card_units prime).le.trans (Nat.sub_le _ _)
  apply le_of_mul_le_mul_left _ countPositive
  refine (orbit_bound nonzero).trans ?_
  rw [fourth_moment]
  refine (mul_le_mul_of_nonneg_left (count_collisions prime) (sq_nonneg _)).trans ?_
  calc
    _ = (Fintype.card (ZMod prime)ˣ : ℝ) * (3 * (prime : ℝ) ^ 2) *
        (Fintype.card (ZMod prime)ˣ : ℝ) := by ring
    _ ≤ (Fintype.card (ZMod prime)ˣ : ℝ) * (3 * (prime : ℝ) ^ 2) * prime :=
      mul_le_mul_of_nonneg_left countBound (by positivity)
    _ = _ := by ring

theorem swap (left right : ZMod prime) : sum left right = sum right left := by
  apply Fintype.sum_equiv (Equiv.inv (ZMod prime)ˣ)
  intro point
  congr 1
  rw [show (Equiv.inv (ZMod prime)ˣ) point = point⁻¹ by rfl, Units.val_inv_eq_inv_val, inv_inv, add_comm]

theorem fourth_bound_of_ne_zero {left right : ZMod prime} (nonzero : left ≠ 0 ∨ right ≠ 0) :
    ‖sum left right‖ ^ 4 ≤ 3 * (prime : ℝ) ^ 3 := by
  rcases nonzero with first | second
  · exact fourth_bound first
  · rw [swap]
    exact fourth_bound second

end Jacobsthal.Kloosterman
