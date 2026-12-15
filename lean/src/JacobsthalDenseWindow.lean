import JacobsthalDenseMass
import JacobsthalDenseTail
import JacobsthalDenseSize
import JacobsthalRoughZone
import JacobsthalPeriodic

open Real Filter Finset Jacobsthal.Rectangle

namespace Jacobsthal.Page

structure DenseWindow (data : EndData) (width : ℕ) : Prop extends Reach width where
  shape : data.Parameters width
  order : 1 ≤ cutOrder width
  count : ((smallParts (Nat.primesLE data.low) width).card : ℝ) ≤ scale width
  sizes : ∀ part ∈ smallParts (Nat.primesLE data.low) width,
    (((2 * data.denominator) * ∏ prime ∈ part, prime : ℕ) : ℝ) ≤ exp (log width ^ (0.2 : ℝ)) ∧
      (2 : ℝ) ^ part.card ≤ scale width
  tail : (∑ part ∈ (Nat.primesLE data.low).powersetCard (cutOrder width),
      (4 : ℝ) ^ part.card / ((∏ prime ∈ part, prime : ℕ) : ℝ)) ≤
        exp (-0.2 * log width ^ (0.06 : ℝ))

theorem dense_windows : ∀ᶠ width : ℕ in atTop,
    ∀ data : EndData, data.Parameters width → DenseWindow data width := by
  filter_upwards [reach, dense_size, dense_tail] with width window bounds tail data shape
  obtain ⟨count, sizes⟩ := bounds.2 data shape
  exact ⟨window, shape, bounds.1, count.trans window.modulus, fun part listed =>
    ⟨(sizes part listed).1, (sizes part listed).2.trans window.modulus⟩, tail data shape⟩

namespace DenseWindow

variable {data : EndData} {width value prime target : ℕ} {residue : ℕ → ℕ}
    {key : Source} {part : Finset ℕ}

theorem prefix_bounds (window : DenseWindow data width) (pos : 0 < value) :
    let amount := ⌊cap width / value⌋₊
    (amount : ℝ) ≤ cap width / value ∧
    1 + log amount ≤ 1 + 2 * log width ∧
    scale width * (scale width * (Nat.sqrt amount : ℝ)) ≤ (width : ℝ) / scale width ^ 4 := by
  intro amount
  have capPos : 0 ≤ cap width := by unfold cap; positivity
  have top : (amount : ℝ) ≤ cap width / value := Nat.floor_le (by positivity)
  have one : 1 ≤ (value : ℝ) := by exact_mod_cast (show 1 ≤ value from pos)
  have bounded := top.trans (div_le_self capPos one)
  have large : 1 ≤ scale width := by linarith only [window.large]
  refine ⟨top, ?_, ?_⟩
  · refine add_le_add le_rfl ?_
    rcases Nat.eq_zero_or_pos amount with zero | positive
    · rw [zero, Nat.cast_zero, log_zero]
      linarith only [window.high]
    rw [log_le_iff_le_exp (Nat.cast_pos.mpr positive)]
    refine (bounded.trans window.upper).trans ?_
    have bound : scale width ≤ exp (0.01 * log width) := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ large (by norm_num : 1 ≤ 64)).trans window.small
    refine (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg width)).trans ?_
    rw [← exp_log window.toReach.positive, log_exp, ← exp_add, exp_le_exp]
    linarith only [window.high]
  · rw [le_div_iff₀ (pow_pos (zero_lt_one.trans_le large) _)]
    refine le_trans ?_ (window.toReach.root_bounds bounded).2
    calc
      _ = (Nat.sqrt amount : ℝ) * scale width ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ large (by norm_num))
        (Nat.cast_nonneg _)

theorem local_gap [Fact prime.Prime] (window : DenseWindow data width) (side : Bool)
    (member : value ∈ (law data width residue).samples)
    (above : EndData.switchPoint width < prime) (below : prime ≤ data.large)
    (unit : ¬prime ∣ target) (divides : key.1 ∣ 2 * data.denominator)
    (listed : part ∈ smallParts (Nat.primesLE data.low) width) :
    |(∑ number ∈ joint data width residue side value part, counted key prime target number) -
      (∑ number ∈ joint data width residue side value part, divisorWeight key number)| ≤
        (width : ℝ) / scale width ^ 5 := by
  have positive := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
  obtain ⟨order, bounded⟩ := rough_bounds (by linarith only [window.high]) window.shape side positive
  have factors := prime_set_product (primes := part) fun _ present =>
    Nat.prime_of_mem_primesLE ((mem_smallParts.mp listed).1 present)
  exact window.toReach.periodic _ above (below.trans_eq window.shape.large_eq) unit
    (Nat.mul_pos (Nat.mul_pos (by norm_num) window.shape.denominator_pos)
      (Nat.pos_of_ne_zero factors.1)) (window.sizes part listed).1
    (dvd_mul_of_dvd_left divides _) order bounded joint_inside
    (fun _ hit _ inside same => joint_stable hit inside same)

end DenseWindow

end Jacobsthal.Page
