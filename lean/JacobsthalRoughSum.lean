import JacobsthalRoughBijection
import JacobsthalRoughTarget

open Finset
open scoped Classical

namespace Jacobsthal.Page.Family

theorem rough_decomposition (family : Family) (data : EndData) (width : ℕ)
    (residue : ℕ → ℕ) (test : ℕ → ℝ) :
    (∑ point ∈ range width, test point * family.roughWeight data width residue point) =
      ∑ value ∈ (law data width residue).samples, ∑ side : Bool,
        ∑ point ∈ roughBlock data width residue (family.profile data width residue) side value,
          test point * divisorWeight (family.key width) (tailAt data value point) := by
  simp only [roughWeight, mul_sum, sum_filter, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun value _ => ?_
  rw [← sum_filter]
  simpa only [filter_filter, roughBlock] using
    (Finset.sum_fiberwise ((range width).filter fun point =>
      RoughAt data width residue (family.profile data width residue) value point)
      (fun point => decide (0 < data.signedValue point))
      (fun point => test point * divisorWeight (family.key width) (tailAt data value point))).symm

theorem rough_sum_bound (family : Family) (data : EndData) (width : ℕ) (residue : ℕ → ℕ)
    (prime : ℕ) (price : ℕ → ℝ) (nonneg : ∀ value, 0 ≤ price value)
    (estimate : ∀ value ∈ (law data width residue).samples, ∀ side : Bool,
      (family.profile data width residue).coefficient side value = 1 →
      let points := roughBlock data width residue (family.profile data width residue) side value
      let weight := fun point => divisorWeight (family.key width) (tailAt data value point)
      |(prime : ℝ) * (∑ point ∈ forbiddenFiber points residue prime, weight point) -
        ∑ point ∈ points, weight point| ≤ price value) :
    |(prime : ℝ) * (∑ point ∈ forbiddenFiber (range width) residue prime,
      family.roughWeight data width residue point) -
      (family.weighted data width residue).totalWeight width| ≤
        2 * ∑ value ∈ (law data width residue).samples, price value := by
  let test := fun point : ℕ => (if point % prime = residue prime % prime then (prime : ℝ) else 0) - 1
  have centered (points : Finset ℕ) (weight : ℕ → ℝ) :
      (∑ point ∈ points, test point * weight point) =
        (prime : ℝ) * (∑ point ∈ forbiddenFiber points residue prime, weight point) -
          ∑ point ∈ points, weight point := by
    simp only [test, sub_mul, one_mul, sum_sub_distrib, forbiddenFiber, sum_filter, mul_sum,
      ite_mul, mul_ite, zero_mul, mul_zero]
  change |(prime : ℝ) * (∑ point ∈ forbiddenFiber (range width) residue prime,
      family.roughWeight data width residue point) -
      ∑ point ∈ range width, family.roughWeight data width residue point| ≤ _
  rw [← centered (range width) (family.roughWeight data width residue),
    family.rough_decomposition data width residue test, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun value member => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _side : Bool, price value := by
      refine sum_le_sum fun side _ => ?_
      by_cases selected : (family.profile data width residue).coefficient side value = 1
      · rw [centered]
        exact estimate value member side selected
      · have empty : roughBlock data width residue (family.profile data width residue) side value =
            ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun point listed => ?_
          obtain ⟨_, hit, sign⟩ := mem_filter.mp listed
          apply selected
          rw [← sign]
          exact hit.2.1
        rw [empty, sum_empty, abs_zero]
        exact nonneg value
    _ = _ := by simp

end Jacobsthal.Page.Family
