import JacobsthalBlockTotal
import JacobsthalTotalTarget

open Finset Real Filter
open scoped Classical

namespace Jacobsthal.Page.Family

variable (family : Family)

theorem total_weight : ∀ᶠ width : ℕ in atTop, ∀ (data : EndData) (residue : ℕ → ℕ),
    data.Parameters width → (family.key width).1 ∣ 2 * data.denominator →
    (1 - family.beta width) * log width ≤ 1 / 36 →
    (family.weighted data width residue).totalWeight width ≤
      (16 * exp 2 + 1) * ((1 - family.beta width) * width) := by
  filter_upwards [family.block_total, family.separation, total_budget,
    log_budget_limit.eventually_ge_atTop 1] with width bound sep fees large data residue shape divides tiny
  have positive := sub_pos.mpr (family.beta_lt width)
  let model := law data width residue
  have cost : (family.weighted data width residue).totalWeight width ≤
      2 * ∑ value ∈ model.samples, family.blockPrice data width residue value := by
    change (∑ point ∈ range width, family.roughWeight data width residue point) ≤ _
    have equality := family.rough_decomposition data width residue (fun _ => 1)
    simp only [one_mul] at equality
    rw [equality, mul_sum]
    refine sum_le_sum fun value member => ?_
    calc
      _ ≤ ∑ _side : Bool, family.blockPrice data width residue value := by
        refine sum_le_sum fun side _ => ?_
        by_cases selected : (family.profile data width residue).coefficient side value = 1
        · rw [roughBlock_sum shape.denominator_pos member selected (divisorWeight (family.key width))]
          exact bound data residue side value shape divides tiny member selected
        · have empty : roughBlock data width residue (family.profile data width residue) side value =
              ∅ := by
            refine eq_empty_iff_forall_notMem.mpr fun point listed => ?_
            obtain ⟨_, hit, sign⟩ := mem_filter.mp listed
            apply selected
            rw [← sign]
            exact hit.2.1
          rw [empty, sum_empty]
          exact family.blockPrice_nonneg ..
      _ = _ := by simp
  have included : model.samples ⊆ Ioc 0 width := fun _ member => mem_Ioc.mpr
    ⟨Nat.pos_of_ne_zero (mem_filter.mp member).2.1, sample_le_width large member⟩
  have harmonic : (∑ value ∈ model.samples, (value : ℝ)⁻¹) ≤ 1 + log width :=
    (sum_le_sum_of_subset_of_nonneg (f := fun value : ℕ => (value : ℝ)⁻¹) included
      (fun _ _ _ => by positivity)).trans (Rectangle.segment_le width)
  have second := (fees data shape).trans
    (mul_le_mul_of_nonneg_right (sep data shape divides).2 (Nat.cast_nonneg width))
  have capNonneg : 0 ≤ cap width := by unfold cap; positivity
  have feePos := roughFee_nonneg width data.low
  have err := mul_le_mul_of_nonneg_left harmonic
    (by positivity : 0 ≤ 2 * cap width * roughFee width data.low)
  have main := mul_le_mul_of_nonneg_left model.total_le
    (by positivity : 0 ≤ 16 * exp 2 * ((1 - family.beta width) * width))
  refine cost.trans ?_
  unfold blockPrice
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  dsimp only [model] at main err ⊢
  linarith only [err, main, second]

theorem total_input : family.TotalInput := by
  intro width residue data grows shape rare
  refine ⟨16 * exp 2 + 1, ?_⟩
  filter_upwards [grows.eventually family.total_weight, shape, rare.2.2,
    rare.1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 36)]
    with index estimate params occurs tiny
  exact estimate (data index) (residue index) params occurs.2.1 tiny

end Jacobsthal.Page.Family
