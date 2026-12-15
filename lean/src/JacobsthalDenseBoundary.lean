import JacobsthalDenseWindow
import JacobsthalDenseFee

open Real Finset Jacobsthal.Rectangle H2ANT.DirichletLFunctions

namespace Jacobsthal.Page.DenseWindow

variable {data : EndData} {width value prime target : ℕ} {residue : ℕ → ℕ} {key : Source}

theorem boundary (window : DenseWindow data width) (side : Bool) (key : Source)
    (member : value ∈ (law data width residue).samples) :
    (∑ part ∈ (Nat.primesLE data.low).powersetCard (cutOrder width),
      ∑ number ∈ joint data width residue side value part, divisorWeight key number) ≤
      2 * (cap width / value * (1 + 2 * log width) * exp (-0.2 * log width ^ (0.06 : ℝ)) +
        (width : ℝ) / scale width ^ 4) := by
  let last := (Nat.primesLE data.low).powersetCard (cutOrder width)
  let amount := ⌊cap width / value⌋₊
  have positive := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
  have included : last ⊆ smallParts (Nat.primesLE data.low) width :=
    fun _ listed => mem_smallParts.mpr
      ⟨(mem_powersetCard.mp listed).1, (mem_powersetCard.mp listed).2.le⟩
  have size := (Nat.cast_le.mpr (card_le_card included)).trans window.count
  have mass (part : Finset ℕ) (listed : part ∈ last) :=
    dense_mass key part (joint data width residue side value part)
      (fun entry => (extraClass data residue side value entry).val) amount
      (fun _ present => Nat.prime_of_mem_primesLE ((mem_powersetCard.mp listed).1 present))
      (joint_cap (by linarith only [window.high]) window.shape positive)
      (fun _ hit => joint_support member hit (mem_powersetCard.mp listed).1)
  obtain ⟨top, logs, rounding⟩ := window.prefix_bounds positive
  refine (sum_le_sum mass).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · have capPos : 0 ≤ cap width := by unfold cap; positivity
    have one := log_natCast_nonneg amount
    have two := log_natCast_nonneg width
    exact mul_le_mul (mul_le_mul top logs (by positivity) (by positivity)) window.tail
      (sum_nonneg fun _ _ => by positivity) (by positivity)
  · have classes : (∑ part ∈ last, (2 : ℝ) ^ part.card) ≤ scale width * scale width := by
      refine (sum_le_sum fun part listed => (window.sizes part (included listed)).2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right size (by linarith only [window.large])
    rw [← mul_assoc] at rounding
    exact (mul_le_mul_of_nonneg_right classes (Nat.cast_nonneg _)).trans rounding

theorem sifted_gap [Fact prime.Prime] (window : DenseWindow data width) (side : Bool)
    (member : value ∈ (law data width residue).samples)
    (above : EndData.switchPoint width < prime) (below : prime ≤ data.large)
    (unit : ¬prime ∣ target) (divides : key.1 ∣ 2 * data.denominator) (real : IsReal key.2) :
    |(∑ number ∈ siftedTails data width residue side value, counted key prime target number) -
      (∑ number ∈ siftedTails data width residue side value, divisorWeight key number)| ≤
        densePrice width value := by
  have positive : 0 < scale width := by linarith only [window.large]
  have cost : ((smallParts (Nat.primesLE data.low) width).card : ℝ) *
      ((width : ℝ) / scale width ^ 5) ≤ (width : ℝ) / scale width ^ 4 := by
    refine (mul_le_mul_of_nonneg_right window.count (by positivity)).trans_eq ?_
    field_simp
  have compare := Bonferroni.compare_weights (Nat.primesLE data.low)
    (roughZone data width residue side value) (roughBad data residue side value)
    (counted key prime target) (divisorWeight key)
    (fun number _ => ite_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (divisorWeight_nonneg real number)) le_rfl)
    (fun number _ => divisorWeight_nonneg real number) window.order
    (price := (width : ℝ) / scale width ^ 5) (by positivity)
    (fun _ listed => window.local_gap side member above below unit divides listed)
  refine compare.trans ((mul_le_mul_of_nonneg_left
    (add_le_add cost (window.boundary side key member)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_)
  unfold densePrice
  ring

end Jacobsthal.Page.DenseWindow
