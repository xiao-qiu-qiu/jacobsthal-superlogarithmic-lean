import EffectiveAll

namespace Jacobsthal.Effective.Recipe

private theorem suffix_floor (amount : ℕ) {tol cap unit : ℚ} (fine : tol ≤ 0.1)
    (high : cap ≤ 1) (pos : 0 < unit)
    (room : 2 ^ amount * (4 * unit) ≤ cap - (1 - tol)) :
    unit ^ amount ≤ suffix tol amount cap := by
  induction amount generalizing cap with
  | zero => simp [suffix]
  | succ amount prior =>
    let middle := (1 - tol + cap) / 2
    rw [pow_succ] at room
    have step : 2 ^ amount * (4 * unit) ≤ cap - middle := by
      unfold middle
      linarith only [room]
    have space : 4 * unit ≤ cap - middle :=
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))).trans step
    have below : middle ≤ cap := by linarith only [space, pos]
    have above : 0 < middle := by unfold middle at *; linarith only [space, fine, pos]
    have cost : unit ≤ mass middle cap := by
      unfold mass
      rw [le_div_iff₀ (by linarith only [above, below])]
      exact (mul_le_mul_of_nonneg_left (by linarith only [below, high] : 2 * (middle + cap) ≤ 4)
        pos.le).trans ((mul_comm unit 4).le.trans space)
    have first := prior (below.trans high) (by unfold middle at step ⊢; linarith only [step] :
      2 ^ amount * (4 * unit) ≤ middle - (1 - tol))
    rw [pow_succ, suffix]
    exact mul_le_mul first cost pos.le ((pow_nonneg pos.le _).trans first)

private theorem first_supply : 1 / (10 : ℚ) ^ 54 ≤ supply 0.25 := by
  have short : count 0.25 ≤ 9 := by
    have ceiling : ⌈1 / (0.25 : ℚ)⌉₊ ≤ 4 := Nat.ceil_le.mpr (by norm_num)
    unfold count
    omega
  have bound (amount : ℕ) (small : amount ≤ 9) :
      1 / (10 : ℚ) ^ 54 ≤ suffix (0.1 / ((amount : ℚ) + 2.5)) amount 1 := by
    have enough : (amount : ℚ) ≤ 9 := by exact_mod_cast small
    have fine : 0.1 / ((amount : ℚ) + 2.5) ≤ 0.1 := by
      apply div_le_self (by norm_num)
      linarith only [Nat.cast_nonneg (α := ℚ) amount]
    calc
      _ = (1 / (10 : ℚ) ^ 6) ^ 9 := by norm_num
      _ ≤ (1 / (10 : ℚ) ^ 6) ^ amount :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) small
      _ ≤ _ := by
        apply suffix_floor amount fine le_rfl (by norm_num)
        rw [sub_sub_cancel]
        refine le_trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) small) (by norm_num)) ?_
        rw [le_div_iff₀ (by positivity)]
        linarith only [enough]
  exact bound _ short

private theorem count_bound (share : ℚ) (high : 1 / (10 : ℚ) ^ 54 ≤ share) :
    count (1 / (4 * (2 * (2000000000 / (share * mass 0.25 0.28))))) ≤ 10 ^ 68 := by
  have floor : 1 / (10 : ℚ) ^ 56 ≤ share * mass 0.25 0.28 := by
    norm_num [mass]
    linarith only [high]
  have limit : 2000000000 / (share * mass 0.25 0.28) ≤ (10 : ℚ) ^ 66 := by
    rw [div_le_iff₀ (by linarith only [floor])]
    linarith only [floor]
  have ceiling : ⌈1 / (1 / (4 * (2 * (2000000000 / (share * mass 0.25 0.28)))))⌉₊ ≤
      10 ^ 67 := by
    apply Nat.ceil_le.mpr
    rw [one_div_one_div]
    push_cast
    linarith only [limit]
  unfold count
  omega

set_option exponentiation.threshold 512 in
private theorem supply_floor (amount : ℕ) (small : amount ≤ 10 ^ 68) :
    1 / (2 : ℚ) ^ ((amount + 300) * amount) ≤
      suffix (0.1 / ((amount : ℚ) + 2.5)) amount 1 := by
  have enough : (amount : ℚ) ≤ 10 ^ 68 := by exact_mod_cast small
  have fine : 0.1 / ((amount : ℚ) + 2.5) ≤ 0.1 :=
    div_le_self (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℚ) amount])
  rw [pow_mul, ← one_div_pow]
  apply suffix_floor amount fine le_rfl (by positivity)
  rw [sub_sub_cancel, pow_add, ← mul_assoc, ← div_eq_mul_one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have bound : 4 * ((amount : ℚ) + 2.5) ≤ 0.1 * 2 ^ 300 := by
    norm_num
    linarith only [enough]
  rw [mul_assoc, mul_left_comm (0.1 : ℚ)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

private theorem trim_floor {share : ℚ} (pos : 0 < share) (unit : share ≤ 1)
    (large : share / 200000000 ≤ interior) : share / 10 ^ 30 ≤ trim := by
  unfold trim
  apply le_min
  · norm_num [chance, mass]
    linarith only [unit]
  apply le_min
  · linarith only [unit]
  norm_num [chance, mass]
  linarith only [large, pos]

private theorem sync_floor {share : ℚ} (pos : 0 < share) (unit : share ≤ 1)
    (large : share / 10 ^ 30 ≤ trim) : share / 10 ^ 48 ≤ sync trim := by
  unfold sync
  apply le_min
  · linarith only [unit]
  apply le_min
  · linarith only [large, pos]
  norm_num [mass]
  linarith only [large, pos]

private theorem price_floor {share : ℚ} (pos : 0 < share) (unit : share ≤ 1)
    (large : share / 200000000 ≤ interior) : share / 10 ^ 100 ≤ tolerance := by
  have enough := sync_floor pos unit (trim_floor pos unit large)
  unfold tolerance
  norm_num [panel, mass]
  linarith only [enough, pos]

set_option exponentiation.threshold 512 in
private theorem depth_bound (power : ℕ) {price : ℚ} (large : 1 / (2 : ℚ) ^ power / 10 ^ 100 ≤ price) :
    denominatorAt ⌈1 / price⌉₊ ≤ 2 ^ (power + 400) := by
  have positive : 0 < price := lt_of_lt_of_le (by positivity) large
  have height : ⌈1 / price⌉₊ ≤ 2 ^ power * 10 ^ 100 := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [div_le_iff₀ positive]
    rw [div_div, div_le_iff₀ (by positivity)] at large
    exact large.trans_eq (mul_comm ..)
  unfold denominatorAt
  rw [pow_add]
  have high : 1 ≤ 2 ^ power := one_le_pow₀ (by norm_num)
  rw [one_div] at height
  norm_num
  linarith only [height, high]

theorem denominator_bound : explicitDenominator ≤ 2 ^ (10 ^ 140 : ℕ) := by
  let amount := count (1 / (4 * slope))
  have small : amount ≤ 10 ^ 68 := count_bound _ first_supply
  have cost : (amount + 300) * amount + 400 ≤ 10 ^ 140 := by
    refine (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right small 300) small) 400).trans ?_
    norm_num
  let power := (amount + 300) * amount
  have enough : 1 / (2 : ℚ) ^ power / 200000000 ≤ interior :=
    div_le_div_of_nonneg_right (supply_floor amount small) (by norm_num)
  have unit : 1 / (2 : ℚ) ^ power ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  exact (depth_bound power (price_floor (by positivity) unit enough)).trans
    (pow_le_pow_right₀ (by norm_num) cost)

end Jacobsthal.Effective.Recipe

namespace Jacobsthal

open Real

private theorem denominator_pos (depth : ℕ) : 0 < denominatorAt depth :=
  Nat.add_pos_right _ (by norm_num : 0 < 2)

private theorem compare_savings {denom : ℕ} {bound : ℝ} (pos : 0 < denom)
    (order : (denom : ℝ) ≤ bound) (budget : ℕ) :
    lengthScale (1 / (denom : ℝ)) budget ≤ lengthScale (1 / bound) budget := by
  unfold lengthScale
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (one_div_le_one_div_of_le (Nat.cast_pos.mpr pos) order)) (sq_nonneg _))) (sq_nonneg _)

theorem numeric_bound : ∃ base : ℕ,
    (∀ budget ≥ base, (jacobsthal budget : ℝ) ≤
      lengthScale (1 / (2 : ℝ) ^ (10 ^ 140 : ℕ)) budget) ∧
    (∀ budget ≥ 1, (jacobsthal budget : ℝ) ≤
      (4 ^ base + 1 : ℝ) * lengthScale (1 / (2 : ℝ) ^ (10 ^ 140 : ℕ)) budget) := by
  have pos : 0 < explicitDenominator := denominator_pos Effective.Recipe.depth
  have bound := Nat.cast_le (α := ℝ) |>.mpr Effective.Recipe.denominator_bound
  rw [Nat.cast_pow, Nat.cast_ofNat] at bound
  obtain ⟨base, tail, all⟩ := explicit_rate
  exact ⟨base, fun budget high => (tail budget high).trans (compare_savings pos bound budget),
    fun budget high => (all budget high).trans (mul_le_mul_of_nonneg_left
      (compare_savings pos bound budget) (by positivity))⟩

theorem numeric_intervals : ∃ base : ℕ, ∀ budget : ℕ, 1 ≤ budget →
    ∀ modulus : ℕ, modulus ≠ 0 → modulus.primeFactors.card ≤ budget →
    ∀ start : ℤ, ∃ point : ℕ,
      (point : ℝ) < (if base ≤ budget then 1 else 4 ^ base + 1 : ℝ) *
        ((budget : ℝ) ^ 2 * exp (-(1 / (2 : ℝ) ^ (10 ^ 140 : ℕ)) * log (log budget) ^ 2)) ∧
      Int.gcd (start + point) modulus = 1 := by
  obtain ⟨base, tail, all⟩ := numeric_bound
  refine ⟨base, ?_⟩
  intro budget positive modulus nonzero size start
  obtain ⟨point, small, coprime⟩ :=
    (everyInterval_iff nonzero).mpr (jacobsthal_spec budget modulus nonzero size) start
  refine ⟨point, (Nat.cast_lt.mpr small).trans_le ?_, coprime⟩
  split_ifs with high
  · rw [one_mul]
    exact tail budget high
  · exact all budget positive

end Jacobsthal
