import JacobsthalHyperInterval

open Finset Real

noncomputable section

namespace Jacobsthal.Rectangle

def counted (key : Page.Source) (prime residue number : ℕ) : ℝ :=
  if number ≡ residue [MOD prime] then (prime : ℝ) * Page.divisorWeight key number else 0

variable {width prime residue step lower upper : ℕ} {key : Page.Source} [Fact prime.Prime]

private theorem counted_gap (key : Page.Source) (residue : ℕ) (points : Finset ℕ) :
    (∑ number ∈ points, counted key prime residue number) -
        (∑ number ∈ points, Page.divisorWeight key number) =
      (prime : ℝ) * ∑ number ∈ points, Page.divisorWeight key number *
        delta prime residue number := by
  have pos : 0 < (prime : ℝ) := Nat.cast_pos.mpr (Fact.out : prime.Prime).pos
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun number _ => ?_
  unfold counted delta
  split <;> field_simp
  ring

theorem Reach.periodic (window : Reach width) (points : Finset ℕ)
    (above : EndData.switchPoint width < prime)
    (below : prime ≤ ⌈exp (55 / 100 * log width)⌉₊)
    (target : ¬prime ∣ residue) (pos : 0 < step)
    (small : (step : ℝ) ≤ exp (log width ^ (0.2 : ℝ))) (divides : key.1 ∣ step)
    (order : lower ≤ upper) (bounded : (upper : ℝ) ≤ Page.cap width)
    (inside : points ⊆ Ioc lower upper)
    (stable : ∀ number ∈ points, ∀ other ∈ Ioc lower upper,
      number ≡ other [MOD step] → other ∈ points) :
    |(∑ number ∈ points, counted key prime residue number) -
      (∑ number ∈ points, Page.divisorWeight key number)| ≤
        (width : ℝ) / scale width ^ 5 := by
  let term (number : ℕ) := Page.divisorWeight key number * delta prime residue number
  have lands : ∀ number ∈ points, number % step ∈ range step :=
    fun number _ => mem_range.mpr (Nat.mod_lt number pos)
  have posPrime : 0 < (prime : ℝ) := Nat.cast_pos.mpr (Fact.out : prime.Prime).pos
  have posScale : 0 < scale width := by linarith only [window.large]
  have bound : |∑ number ∈ points, term number| ≤ (step : ℝ) *
      ((width : ℝ) / prime * exp (-(3 / 8) * log width ^ (0.26 : ℝ))) := by
    rw [← sum_fiberwise_of_maps_to (g := fun number => number % step) lands term]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    conv_rhs => rw [← card_range step, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun entry listed => ?_
    let fiber := points.filter fun number => number % step = entry
    rcases fiber.eq_empty_or_nonempty with empty | present
    · change |∑ number ∈ fiber, term number| ≤ _
      rw [empty, sum_empty, abs_zero]
      positivity
    obtain ⟨first, member⟩ := present
    obtain ⟨valid, same⟩ := mem_filter.mp member
    have equal : fiber = axis lower upper step entry := by
      ext number
      rw [mem_axis, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp listed)]
      exact ⟨fun hit => ⟨(mem_Ioc.mp (inside (mem_filter.mp hit).1)).1,
        (mem_Ioc.mp (inside (mem_filter.mp hit).1)).2, (mem_filter.mp hit).2⟩,
        fun hit => mem_filter.mpr ⟨stable first valid number (mem_Ioc.mpr ⟨hit.1, hit.2.1⟩)
          (same.trans hit.2.2.symm), hit.2.2⟩⟩
    change |∑ number ∈ fiber, term number| ≤ _
    rw [equal]
    exact window.interval entry above below target pos small divides order bounded
  have factor : exp (-(3 / 8) * log width ^ (0.26 : ℝ)) = (scale width ^ 6)⁻¹ := by
    rw [scale, ← exp_nat_mul, ← exp_neg]
    congr 1
    norm_num
    ring
  rw [counted_gap, abs_mul, abs_of_pos posPrime]
  refine (mul_le_mul_of_nonneg_left bound posPrime.le).trans ?_
  rw [factor]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (small.trans window.modulus)
    (by positivity)) posPrime.le).trans_eq ?_
  field_simp

end Jacobsthal.Rectangle
