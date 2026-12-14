import JacobsthalHyperWindow
import JacobsthalBuffer
import JacobsthalStripBudget

open Real Filter Finset Jacobsthal.Rectangle

namespace Jacobsthal.Page

noncomputable def densePrice (width value : ℕ) : ℝ :=
  6 * ((width : ℝ) / scale width ^ 4) +
    4 * (cap width / value) * (1 + 2 * log width) * exp (-0.2 * log width ^ (0.06 : ℝ))

private theorem dense_samples {width : ℕ} (window : Reach width) (data : EndData)
    (residue : ℕ → ℕ) :
    ((law data width residue).samples.card : ℝ) ≤ scale width ∧
      (∑ value ∈ (law data width residue).samples, (value : ℝ)⁻¹) ≤ 1 + log width := by
  let model := law data width residue
  have inside : model.samples ⊆ Ioc 0 model.cutoff := by
    intro value member
    obtain ⟨small, nonzero, _⟩ := mem_filter.mp member
    exact mem_Ioc.mpr ⟨Nat.pos_of_ne_zero nonzero, Nat.le_of_lt_succ (mem_range.mp small)⟩
  have upper : (model.cutoff : ℝ) ≤ exp (log width ^ (0.2 : ℝ)) := Nat.floor_le (exp_pos _).le
  have large : 1 ≤ log width := by linarith only [window.high]
  have short : model.cutoff ≤ width := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine upper.trans ((exp_le_exp.mpr ?_).trans_eq (exp_log window.positive))
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le large (by norm_num : (0.2 : ℝ) ≤ 1)
  constructor
  · have count := card_le_card inside
    rw [Nat.card_Ioc, Nat.sub_zero] at count
    exact (Nat.cast_le.mpr count).trans (upper.trans window.modulus)
  have included : model.samples ⊆ Ioc 0 width := by
    intro value member
    obtain ⟨positive, small⟩ := mem_Ioc.mp (inside member)
    exact mem_Ioc.mpr ⟨positive, small.trans short⟩
  exact (sum_le_sum_of_subset_of_nonneg (f := fun value : ℕ => (value : ℝ)⁻¹)
    included (fun _ _ _ => by positivity)).trans (segment_le width)

private theorem dense_saving : ∀ᶠ width : ℕ in atTop,
    log width ≤ buffer width ∧
      48 * buffer width ^ 4 * exp (4 * log width ^ (0.04 : ℝ)) *
        exp (-0.2 * log width ^ (0.06 : ℝ)) ≤ 1 / 2 := by
  have grows : Tendsto (fun width : ℕ => log width ^ (0.01 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.01)).comp log_budget_limit
  have tiny := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.05)).tendsto_div_nhds_zero
  filter_upwards [log_budget_limit.eventually_ge_atTop 96, grows.eventually_ge_atTop 45,
    log_budget_limit.eventually (tiny.eventually_le_const zero_lt_one)] with width high enough slow
  have large : 1 ≤ log width := by linarith only [high]
  have positive := zero_lt_one.trans_le large
  have logs : log (log width) ≤ log width ^ (0.05 : ℝ) :=
    (div_le_one (rpow_pos_of_pos positive _)).mp slow
  have fixed := (log_le_log (by norm_num : (0 : ℝ) < 96) high).trans logs
  have compare := rpow_le_rpow_of_exponent_le large (by norm_num : (0.04 : ℝ) ≤ 0.05)
  have saving : 45 * log width ^ (0.05 : ℝ) ≤ log width ^ (0.06 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right enough (rpow_nonneg positive.le _)).trans_eq ?_
    rw [← rpow_add positive, show (0.01 : ℝ) + 0.05 = 0.06 by norm_num]
  refine ⟨(log_le_iff_le_exp positive).mp logs, ?_⟩
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), buffer]
  calc
    _ = exp (log 96 + ((4 : ℕ) : ℝ) * log width ^ (0.05 : ℝ) +
        4 * log width ^ (0.04 : ℝ) + -0.2 * log width ^ (0.06 : ℝ)) := by
      rw [exp_add, exp_add, exp_add, exp_log (by norm_num : (0 : ℝ) < 96), exp_nat_mul]
      ring
    _ ≤ 1 := by
      rw [exp_le_one_iff, Nat.cast_ofNat]
      linarith only [fixed, compare, saving]

private theorem dense_total {width : ℕ} (entries : Finset ℕ) :
    (∑ value ∈ entries, densePrice width value) =
      entries.card * (6 * ((width : ℝ) / scale width ^ 4)) +
        4 * cap width * (1 + 2 * log width) * exp (-0.2 * log width ^ (0.06 : ℝ)) *
          ∑ value ∈ entries, (value : ℝ)⁻¹ := by
  unfold densePrice
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun value _ => ?_
  rw [div_eq_mul_inv]
  ring

theorem dense_fee : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ) (rate : ℝ),
      1 ≤ buffer width * (rate * log width) →
        2 * (∑ value ∈ (law data width residue).samples, densePrice width value) ≤ rate * width := by
  filter_upwards [reach, dense_saving] with width window saving data residue rate lower
  obtain ⟨count, harmonic⟩ := dense_samples window data residue
  obtain ⟨logs, small⟩ := saving
  have large : 1 ≤ log width := by linarith only [window.high]
  have positive := zero_lt_one.trans_le large
  have sizePos : 0 < scale width := by linarith only [window.large]
  have bufferPos := positive.trans_le logs
  have bufferLe : buffer width ≤ scale width :=
    (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le large
      (by norm_num : (0.05 : ℝ) ≤ 0.2))).trans window.modulus
  have logLe := logs.trans bufferLe
  have factor : 1 + 2 * log width ≤ 3 * buffer width := by linarith only [logs, large]
  have cost : (∑ value ∈ (law data width residue).samples, (value : ℝ)⁻¹) ≤
      2 * buffer width := harmonic.trans (by linarith only [large, logs])
  have capNonneg : 0 ≤ cap width := by unfold cap; positivity
  apply le_of_mul_le_mul_left _ (mul_pos bufferPos positive)
  rw [dense_total, mul_add 2, mul_add (buffer width * log width)]
  refine le_trans (b := (width : ℝ) * (1 / 2) + (width : ℝ) * (1 / 2)) (add_le_add ?_ ?_) ?_
  · calc
      _ ≤ scale width * scale width * (2 * (scale width *
          (6 * ((width : ℝ) / scale width ^ 4)))) := by gcongr
      _ = (width : ℝ) * (12 / scale width) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ sizePos).mpr
        (by linarith only [window.large])) (Nat.cast_nonneg width)
  · calc
      _ ≤ buffer width * buffer width * (2 * (4 * cap width * (3 * buffer width) *
          exp (-0.2 * log width ^ (0.06 : ℝ)) * (2 * buffer width))) := by gcongr
      _ = (width : ℝ) * (48 * buffer width ^ 4 * exp (4 * log width ^ (0.04 : ℝ)) *
          exp (-0.2 * log width ^ (0.06 : ℝ))) := by unfold cap; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg width)
  · calc
      _ = 1 * (width : ℝ) := by ring
      _ ≤ buffer width * (rate * log width) * width :=
        mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg width)
      _ = _ := by ring

end Jacobsthal.Page
