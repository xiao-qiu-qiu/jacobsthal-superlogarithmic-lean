import JacobsthalLargeBound
import JacobsthalRoughCost
import JacobsthalTotalBudget
import JacobsthalDenseWindow

open Finset Real Filter
open scoped Classical

namespace Jacobsthal.Page

private theorem rough_coprime {data : EndData} {width number value conductor : ℕ}
    {residue : ℕ → ℕ} {side : Bool} (window : Window width) (shape : data.Parameters width)
    (divides : conductor ∣ 2 * data.denominator)
    (clean : ∀ prime ∈ Nat.primesLE data.low, ¬roughBad data residue side value prime number) :
    Nat.Coprime number conductor := by
  apply Nat.Coprime.symm
  refine Nat.coprime_of_dvd fun prime primality factor hits => ?_
  have small : prime ≤ data.low := by
    rcases primality.dvd_mul.mp (factor.trans divides) with two | den
    · exact (Nat.le_of_dvd (by norm_num) two).trans (window.two_low shape)
    · exact (Nat.le_of_dvd shape.denominator_pos den).trans shape.denominator_low
  exact clean prime (Nat.mem_primesLE.mpr ⟨small, primality⟩) (Or.inl hits)

theorem roughFee_nonneg (width low : ℕ) : 0 ≤ roughFee width low := by
  have high := log_natCast_nonneg width
  unfold roughFee
  positivity

namespace Family

variable (family : Family)

noncomputable def blockPrice (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (value : ℕ) :=
  8 * exp 2 * ((1 - family.beta width) * width) * (law data width residue).mass value +
    cap width * roughFee width data.low * (value : ℝ)⁻¹

theorem blockPrice_nonneg (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (value : ℕ) :
    0 ≤ family.blockPrice data width residue value := by
  have first := (law data width residue).mass_nonneg value
  have second := roughFee_nonneg width data.low
  have rate := sub_pos.mpr (family.beta_lt width)
  unfold blockPrice cap
  positivity

theorem block_total : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value : ℕ),
    data.Parameters width → (family.key width).1 ∣ 2 * data.denominator →
    (1 - family.beta width) * log width ≤ 1 / 36 →
    value ∈ (law data width residue).samples →
    (family.profile data width residue).coefficient side value = 1 →
    (∑ number ∈ siftedTails data width residue side value, divisorWeight (family.key width) number) ≤
      family.blockPrice data width residue value := by
  filter_upwards [windows, dense_windows, family.positive_harmonic, rough_cost, family.large_bound]
    with width window dense harmonic cost count data residue side value shape divides tiny member selected
  let points := siftedTails data width residue side value
  let amount := ⌊cap width / value⌋₊
  have large : 1 ≤ log width := by linarith only [window.large]
  have pos := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
  have present := Nat.pos_of_dvd_of_pos divides (Nat.mul_pos (by norm_num) shape.denominator_pos)
  obtain ⟨_, _, _, _, real, _⟩ := family.marked_of_positive present
  have low : 0 < data.low := lt_of_lt_of_le (by norm_num) (window.two_low shape)
  have inside : points ⊆ Ioc 0 amount := by
    intro number listed
    have zone : number ∈ Ioc (roughLower data width side value) (roughUpper data width side value) :=
      (mem_filter.mp (mem_filter.mp listed).1).1
    obtain ⟨above, plate⟩ := (rough_edge_iff shape.denominator_pos pos).mp zone
    exact mem_Ioc.mpr ⟨Nat.cast_pos.mp ((exp_pos _).trans above),
      Nat.le_floor (rough_tail_cap large shape pos plate)⟩
  obtain ⟨top, logs, _⟩ := (dense data shape).prefix_bounds pos
  have rate := sub_nonneg.mpr (family.beta_lt width).le
  have small : (∑ prime ∈ splitPrimes (family.key width) data.low amount, (prime : ℝ)⁻¹) ≤ 1 := by
    refine (harmonic data shape divides amount).trans ?_
    have limit : 1 + log amount ≤ 3 * log width := logs.trans (by linarith only [large])
    linarith only [tiny, mul_le_mul_of_nonneg_left limit rate]
  have total := cost (family.key width) data.low amount points (family.primePrice data width residue value)
    low (family.primePrice_nonneg ..) real inside (by
      intro number listed
      obtain ⟨high, _, clean⟩ := (mem_siftedTails shape.denominator_pos pos).mp listed
      exact ⟨high, rough_coprime window shape divides clean, fun prime primality below factor =>
        clean prime (Nat.mem_primesLE.mpr ⟨below, primality⟩) (Or.inl factor)⟩) small
    (fun _ included => count data residue side value _ shape divides member
      (cofactor_product included) selected)
  refine total.trans ?_
  have capPos : 0 ≤ cap width := by unfold cap; positivity
  have logPos := log_natCast_nonneg amount
  have square := div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left top (by norm_num : (0 : ℝ) ≤ 3)) logs
    (show 0 ≤ 1 + log amount by positivity) (by positivity)) (Nat.cast_nonneg data.low)
  have crowded := mul_le_mul_of_nonneg_right top
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ cutOrder width * exp 4)
  refine (add_le_add (add_le_add square crowded) le_rfl).trans_eq ?_
  unfold primePrice blockPrice roughFee
  ring

end Family

end Jacobsthal.Page
