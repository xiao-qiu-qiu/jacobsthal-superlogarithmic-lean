import JacobsthalKloosterman

open Finset

noncomputable section

namespace Jacobsthal.Completion

variable {prime : ℕ} [Fact prime.Prime]

def coefficient (weight : ZMod prime → ℂ) (frequency : ZMod prime) : ℂ :=
  ZMod.dft weight frequency / (prime : ℂ)

def oneNorm (weight : ZMod prime → ℂ) : ℝ :=
  ∑ frequency, ‖coefficient weight frequency‖

def curveSum (residue : ZMod prime) (horizontal vertical : ZMod prime → ℂ) : ℂ :=
  ∑ unit : (ZMod prime)ˣ, horizontal unit.val * vertical (residue / unit.val)

def centeredKernel (residue left right : ZMod prime) : ℂ :=
  Kloosterman.sum left (right * residue) -
    if left = 0 then (if right = 0 then (prime : ℂ) else 0) else 0

theorem inversion (weight : ZMod prime → ℂ) (point : ZMod prime) :
    weight point = ∑ frequency, coefficient weight frequency * ZMod.stdAddChar (frequency * point) := by
  calc
    _ = ZMod.dft.symm (ZMod.dft weight) point := by rw [LinearEquiv.symm_apply_apply]
    _ = _ := by
      rw [ZMod.invDFT_apply, smul_eq_mul, mul_sum]
      refine sum_congr rfl fun frequency _ => ?_
      rw [smul_eq_mul, coefficient, div_eq_mul_inv]
      ring

theorem expand_product (residue : ZMod prime) (horizontal vertical : ZMod prime → ℂ)
    (point : ZMod prime) :
    horizontal point * vertical (residue / point) =
      ∑ left, ∑ right, coefficient horizontal left * coefficient vertical right *
        ZMod.stdAddChar (left * point + right * residue * point⁻¹) := by
  rw [inversion horizontal point, inversion vertical (residue / point), sum_mul]
  refine sum_congr rfl fun left _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun right _ => ?_
  rw [AddChar.map_add_eq_mul, div_eq_mul_inv, ← mul_assoc right residue]
  ring

theorem expand_curve (residue : ZMod prime) (horizontal vertical : ZMod prime → ℂ) :
    curveSum residue horizontal vertical =
      ∑ left, ∑ right, coefficient horizontal left * coefficient vertical right *
        Kloosterman.sum left (right * residue) := by
  unfold curveSum
  simp_rw [expand_product residue horizontal vertical]
  rw [sum_comm]
  refine sum_congr rfl fun left _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun right _ => ?_
  rw [Kloosterman.sum, mul_sum]

theorem expand_main (horizontal vertical : ZMod prime → ℂ) :
    (∑ point, horizontal point) * (∑ point, vertical point) / (prime : ℂ) =
      ∑ left, ∑ right, coefficient horizontal left * coefficient vertical right *
        (if left = 0 then (if right = 0 then (prime : ℂ) else 0) else 0) := by
  have nonzero : (prime : ℂ) ≠ 0 := NeZero.ne _
  simp only [mul_ite, mul_zero, ← ite_sum_zero, Fintype.sum_ite_eq', coefficient, ZMod.dft_apply_zero]
  field_simp

theorem expand_deviation (residue : ZMod prime) (horizontal vertical : ZMod prime → ℂ) :
    curveSum residue horizontal vertical -
      (∑ point, horizontal point) * (∑ point, vertical point) / (prime : ℂ) =
      ∑ left, ∑ right, coefficient horizontal left * coefficient vertical right *
        centeredKernel residue left right := by
  rw [expand_curve, expand_main]
  simp only [centeredKernel, mul_sub, sum_sub_distrib]

theorem kernel_bound {residue : ZMod prime} (nonzero : residue ≠ 0) (left right : ZMod prime) :
    ‖centeredKernel residue left right‖ ≤ 2 * (prime : ℝ) ^ (3 / 4 : ℝ) := by
  have positive : 1 ≤ prime := (Fact.out : prime.Prime).pos
  by_cases zero : left = 0 ∧ right = 0
  · obtain ⟨rfl, rfl⟩ := zero
    have kernel : centeredKernel residue 0 0 = -1 := by
      simp only [centeredKernel, zero_mul, ite_true, Kloosterman.sum, add_zero,
        AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card_units,
        nsmul_eq_mul, mul_one, Nat.cast_sub positive, Nat.cast_one]
      ring
    rw [kernel, norm_neg, norm_one]
    have lower := Real.one_le_rpow (by exact_mod_cast positive : (1 : ℝ) ≤ prime)
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    linarith
  have shifted : left ≠ 0 ∨ right * residue ≠ 0 := by
    by_cases leftZero : left = 0
    · exact Or.inr (mul_ne_zero (fun rightZero => zero ⟨leftZero, rightZero⟩) nonzero)
    · exact Or.inl leftZero
  have kernel : centeredKernel residue left right = Kloosterman.sum left (right * residue) := by
    unfold centeredKernel
    split_ifs <;> simp_all
  rw [kernel]
  apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
  refine (Kloosterman.fourth_bound_of_ne_zero shifted).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg prime),
    show (3 / 4 : ℝ) * (↑(4 : ℕ) : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem deviation_bound {residue : ZMod prime} (nonzero : residue ≠ 0)
    (horizontal vertical : ZMod prime → ℂ) :
    ‖curveSum residue horizontal vertical -
      (∑ point, horizontal point) * (∑ point, vertical point) / (prime : ℂ)‖ ≤
      2 * (prime : ℝ) ^ (3 / 4 : ℝ) * oneNorm horizontal * oneNorm vertical := by
  rw [expand_deviation]
  unfold oneNorm
  conv_rhs =>
    lhs
    rw [mul_sum]
  rw [sum_mul]
  apply norm_sum_le_of_le
  intro left _
  rw [mul_sum]
  apply norm_sum_le_of_le
  intro right _
  rw [norm_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left (kernel_bound nonzero left right) (by positivity)).trans ?_
  exact le_of_eq (by ring)

def indicator (points : Finset (ZMod prime)) (point : ZMod prime) : ℂ :=
  if point ∈ points then 1 else 0

def hits (residue : ZMod prime) (horizontal vertical : Finset (ZMod prime)) : Finset (ZMod prime)ˣ :=
  univ.filter fun unit => unit.val ∈ horizontal ∧ residue / unit.val ∈ vertical

theorem sum_indicator (points : Finset (ZMod prime)) :
    ∑ point, indicator points point = (points.card : ℂ) := by
  simp [indicator]

theorem count_hits (residue : ZMod prime) (horizontal vertical : Finset (ZMod prime)) :
    curveSum residue (indicator horizontal) (indicator vertical) =
      ((hits residue horizontal vertical).card : ℂ) := by
  calc
    _ = ∑ unit : (ZMod prime)ˣ,
        if unit.val ∈ horizontal ∧ residue / unit.val ∈ vertical then (1 : ℂ) else 0 := by
      refine sum_congr rfl fun unit _ => ?_
      unfold indicator
      split_ifs <;> simp_all
    _ = _ := by rw [← sum_filter]; simp [hits]

theorem rectangle_bound {residue : ZMod prime} (nonzero : residue ≠ 0)
    (horizontal vertical : Finset (ZMod prime)) :
    |((hits residue horizontal vertical).card : ℝ) - (horizontal.card : ℝ) * vertical.card / prime| ≤
      2 * (prime : ℝ) ^ (3 / 4 : ℝ) * oneNorm (indicator horizontal) * oneNorm (indicator vertical) := by
  have estimate := deviation_bound nonzero (indicator horizontal) (indicator vertical)
  rw [count_hits, sum_indicator, sum_indicator] at estimate
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul]
  simpa only [Complex.ofReal_natCast] using estimate

def periodicHits (residue : ZMod prime) (horizontal vertical : Finset (ZMod prime)) (periods : ℕ) : ℕ :=
  ∑ unit : (ZMod prime)ˣ, if unit.val ∈ horizontal then
    periods + (if residue / unit.val ∈ vertical then 1 else 0) else 0

theorem complete_period (horizontal : Finset (ZMod prime)) :
    (univ.filter fun unit : (ZMod prime)ˣ => unit.val ∈ horizontal).card = (horizontal.erase 0).card := by
  refine card_bij (fun unit _ => unit.val) ?_ ?_ ?_
  · exact fun unit member => mem_erase.mpr ⟨unit.ne_zero, (mem_filter.mp member).2⟩
  · exact fun _ _ _ _ equality => Units.ext equality
  · intro point member
    obtain ⟨nonzero, listed⟩ := mem_erase.mp member
    exact ⟨Units.mk0 point nonzero, mem_filter.mpr ⟨mem_univ _, listed⟩, rfl⟩

theorem periodic_count (residue : ZMod prime) (horizontal vertical : Finset (ZMod prime)) (periods : ℕ) :
    periodicHits residue horizontal vertical periods =
      (horizontal.erase 0).card * periods + (hits residue horizontal vertical).card := by
  calc
    _ = ∑ unit : (ZMod prime)ˣ, ((if unit.val ∈ horizontal then periods else 0) +
        (if unit.val ∈ horizontal ∧ residue / unit.val ∈ vertical then 1 else 0)) := by
      refine sum_congr rfl fun unit _ => ?_
      by_cases member : unit.val ∈ horizontal <;> simp [member]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, complete_period, sum_const]
      simp [hits]

theorem periodic_bound {residue : ZMod prime} (nonzero : residue ≠ 0)
    (horizontal vertical : Finset (ZMod prime)) (periods : ℕ) :
    |(periodicHits residue horizontal vertical periods : ℝ) -
      (horizontal.card : ℝ) * ((periods : ℝ) * prime + vertical.card) / prime| ≤
      2 * (prime : ℝ) ^ (3 / 4 : ℝ) * oneNorm (indicator horizontal) * oneNorm (indicator vertical) +
      (if 0 ∈ horizontal then (periods : ℝ) else 0) := by
  have positive : (prime : ℝ) ≠ 0 := NeZero.ne _
  have erased : ((horizontal.erase 0).card : ℝ) * periods =
      (horizontal.card : ℝ) * periods - (if 0 ∈ horizontal then (periods : ℝ) else 0) := by
    by_cases contains : 0 ∈ horizontal
    · rw [ite_eq_left contains, ← card_erase_add_one contains, Nat.cast_add, Nat.cast_one]
      ring
    · rw [ite_eq_right contains, erase_eq_of_notMem contains, sub_zero]
  rw [periodic_count, Nat.cast_add, Nat.cast_mul, erased]
  have countError := rectangle_bound nonzero horizontal vertical
  rw [abs_le] at countError ⊢
  have extra : 0 ≤ if 0 ∈ horizontal then (periods : ℝ) else 0 := by split <;> positivity
  rw [mul_add, add_div, ← mul_assoc, mul_div_cancel_right₀ _ positive]
  constructor <;> linarith

theorem blocks_bound {residue : ZMod prime} (nonzero : residue ≠ 0)
    (blocks : Finset ℕ) (horizontal : ℕ → Finset (ZMod prime)) (vertical : Finset (ZMod prime))
    (periods : ℕ) {cap : ℝ} (uniform : ∀ block ∈ blocks, oneNorm (indicator (horizontal block)) ≤ cap) :
    |(∑ block ∈ blocks, (periodicHits residue (horizontal block) vertical periods : ℝ)) -
      (∑ block ∈ blocks, ((horizontal block).card : ℝ)) * ((periods : ℝ) * prime + vertical.card) / prime| ≤
      (blocks.card : ℝ) * (2 * (prime : ℝ) ^ (3 / 4 : ℝ) * cap * oneNorm (indicator vertical)) +
      ((blocks.filter fun block => 0 ∈ horizontal block).card : ℝ) * periods := by
  rw [sum_mul, Finset.sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ block ∈ blocks, (2 * (prime : ℝ) ^ (3 / 4 : ℝ) * cap * oneNorm (indicator vertical) +
        if 0 ∈ horizontal block then (periods : ℝ) else 0) := by
      refine sum_le_sum fun block member => (periodic_bound nonzero (horizontal block) vertical periods).trans ?_
      have normNonnegative : 0 ≤ oneNorm (indicator vertical) := sum_nonneg fun _ _ => norm_nonneg _
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (uniform block member) (by positivity)) normNonnegative) le_rfl
    _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]

end Jacobsthal.Completion
