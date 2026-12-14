import JacobsthalBandMass

open Finset Real Filter
open scoped Topology

namespace Jacobsthal.Signed.Boundary

open Mertens

theorem slab_mass {left right : ℝ} (pos : 0 < left) (gap : left < right) :
    ∃ mass : ℝ, 0 < mass ∧ ∀ᶠ height : ℝ in atTop,
      mass ≤ ∑ prime ∈ band (left * height) (right * height), 1 / (prime : ℝ) := by
  let middle := (left + right) / 2
  have starts : left < middle := by unfold middle; linarith
  have ends : middle < right := by unfold middle; linarith
  have midPos := pos.trans starts
  have diff : 0 < log middle - log left := sub_pos.mpr (log_lt_log pos starts)
  have grows : Tendsto (fun height : ℝ ↦ left * height) atTop atTop :=
    tendsto_id.const_mul_atTop pos
  have small : Tendsto (fun height : ℝ ↦ Mertens.constant / (left * height)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grows
  refine ⟨(log middle - log left) / 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), grows.eventually_ge_atTop 1,
    small.eventually_le_const (show 0 < (log middle - log left) / 4 by positivity)]
    with height positive large tiny
  have ordered := mul_lt_mul_of_pos_right starts positive
  have nested : through (left * height) ⊆ through (middle * height) := by
    intro prime member
    obtain ⟨isPrime, below⟩ := through_mem.mp member
    exact through_mem.mpr ⟨isPrime, below.trans ordered.le⟩
  have inside : through (middle * height) \ through (left * height) ⊆
      band (left * height) (right * height) := by
    intro prime member
    obtain ⟨late, early⟩ := mem_sdiff.mp member
    obtain ⟨isPrime, below⟩ := through_mem.mp late
    have above : left * height < log prime :=
      lt_of_not_ge fun smaller ↦ early (through_mem.mpr ⟨isPrime, smaller⟩)
    exact mem_band.mpr ⟨isPrime, above.le, below.trans_lt (mul_lt_mul_of_pos_right ends positive)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun prime : ℕ ↦ 1 / (prime : ℝ))
    inside (fun _ _ _ ↦ by positivity))
  have low := (abs_le.mp (cumulative (bound := left * height) large)).2
  have high := (abs_le.mp (cumulative (bound := middle * height) (large.trans ordered.le))).1
  rw [← sum_sdiff nested, log_mul midPos.ne' positive.ne'] at high
  rw [log_mul pos.ne' positive.ne'] at low
  have smaller := div_le_div_of_nonneg_left constant_nonneg (mul_pos pos positive) ordered.le
  linarith only [low, high, smaller, tiny]

end Jacobsthal.Signed.Boundary
