import JacobsthalTwistBound
import JacobsthalLargeInjection
import JacobsthalLargeUnweight

open Finset Real Filter
open scoped Classical

namespace Jacobsthal.Page

theorem sample_le_width {data : EndData} {width value : ℕ} {residue : ℕ → ℕ}
    (large : 1 ≤ log width) (member : value ∈ (law data width residue).samples) : value ≤ width := by
  have bound := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp member).1)
  have small : (value : ℝ) ≤ exp (log width ^ (0.2 : ℝ)) :=
    (Nat.le_floor_iff (exp_pos _).le).mp bound
  have positive := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg width)).mp
    (zero_lt_one.trans_le large))
  have upper := rpow_le_rpow_of_exponent_le large (by norm_num : (0.2 : ℝ) ≤ 1)
  rw [rpow_one] at upper
  exact Nat.cast_le.mp (small.trans ((exp_le_exp.mpr upper).trans_eq (exp_log positive)))

namespace Family

variable (family : Family)

noncomputable def primePrice (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (value : ℕ) :=
  4 * ((1 - family.beta width) * width * (law data width residue).mass value) +
    11 * (cap width / value * exp (-0.2 * log width ^ (0.06 : ℝ)))

theorem primePrice_nonneg (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (value : ℕ) :
    0 ≤ family.primePrice data width residue value := by
  have nonnegative := (law data width residue).mass_nonneg value
  have positive := sub_pos.mpr (family.beta_lt width)
  unfold primePrice cap
  positivity

theorem large_bound : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value factor : ℕ),
    data.Parameters width → (family.key width).1 ∣ 2 * data.denominator →
    value ∈ (law data width residue).samples → CoFactor (family.key width) data.low factor →
    (family.profile data width residue).coefficient side value = 1 →
    ((largeFactors (siftedTails data width residue side value) width factor).card : ℝ) ≤
      family.primePrice data width residue value / factor := by
  filter_upwards [windows, family.twist_bound,
    big_region (speed := 1) (constant := 1) zero_lt_one zero_lt_one family.speed_pos]
    with width window estimate region data residue side value factor shape divides member fact selected
  let points := siftedTails data width residue side value
  rcases (largeFactors points width factor).eq_empty_or_nonempty with empty | ⟨number, listed⟩
  · rw [empty, card_empty, Nat.cast_zero]
    exact div_nonneg (family.primePrice_nonneg ..) (Nat.cast_nonneg _)
  obtain ⟨sifted, multiple, _, huge⟩ := mem_filter.mp listed
  have zone : number ∈ Ioc (roughLower data width side value) (roughUpper data width side value) :=
    (mem_filter.mp (mem_filter.mp sifted).1).1
  obtain ⟨lower, upper⟩ := big_inside fact.pos zone multiple huge
  have order := lower.trans_le upper
  have large : 1 ≤ log width := by linarith only [window.large]
  have params : data.LayerParams width residue (law data width residue) :=
    family.params residue shape (by linarith only [window.large])
  have pos := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
  have nonzero := sifted_mass_ne params member (side := side) ⟨number, sifted⟩
  obtain ⟨below, spanBound⟩ := big_interval large shape pos (sample_le_width large member) fact.pos order
  have above : bigCut width ≤ bigLeft data width side value factor := le_max_left _ _
  have high := above.trans (order.le.trans below)
  obtain ⟨big, _, _, root⟩ := region _ high
  have sizePos := (exp_pos _).trans_le big
  have logs := (le_log_iff_exp_le sizePos).mpr big
  have weighted := estimate data residue side value factor _ _ shape divides member fact nonzero
    selected above order.le below spanBound
  have error := root.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num : (-2 : ℝ) ≤ -0.2)
      (rpow_nonneg (log_natCast_nonneg width) (0.06 : ℝ)))) sizePos.le)
  have final := large_unweight _ sizePos
    (fun _ present => (mem_filter.mp (mem_filter.mp present).1).2.1.pos) logs error weighted
  refine ((Nat.cast_le.mpr (large_injection (side := side) params member fact.pos)).trans final).trans_eq ?_
  unfold primePrice bigSize
  ring

end Family

end Jacobsthal.Page
