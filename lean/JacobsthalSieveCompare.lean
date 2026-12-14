import JacobsthalWeighted
import JacobsthalIntersectionSize

open Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Bonferroni

def meet (points : Finset ℕ) (hits : ℕ → ℕ → Prop) (part : Finset ℕ) :=
  points.filter fun point => ∀ prime ∈ part, hits prime point

def clear (points : Finset ℕ) (hits : ℕ → ℕ → Prop) (primes : Finset ℕ) :=
  points.filter fun point => ∀ prime ∈ primes, ¬hits prime point

theorem compare_weights (primes points : Finset ℕ) (hits : ℕ → ℕ → Prop)
    (first second : ℕ → ℝ) (nonnegFirst : ∀ point ∈ points, 0 ≤ first point)
    (nonnegSecond : ∀ point ∈ points, 0 ≤ second point) {width : ℕ}
    (positive : 1 ≤ Page.cutOrder width) {price : ℝ} (valid : 0 ≤ price)
    (estimate : ∀ part ∈ Page.smallParts primes width,
      |(∑ point ∈ meet points hits part, first point) -
        (∑ point ∈ meet points hits part, second point)| ≤ price) :
    |(∑ point ∈ clear points hits primes, first point) -
      (∑ point ∈ clear points hits primes, second point)| ≤
      2 * (((Page.smallParts primes width).card : ℝ) * price +
        ∑ part ∈ primes.powersetCard (Page.cutOrder width),
          ∑ point ∈ meet points hits part, second point) := by
  let short := primes.powerset.filter fun part => part.card < Page.cutOrder width
  let last := primes.powersetCard (Page.cutOrder width)
  let mass (weight : ℕ → ℝ) (part : Finset ℕ) := ∑ point ∈ meet points hits part, weight point
  let partialSum (weight : ℕ → ℝ) := ∑ part ∈ short, (-1 : ℝ) ^ part.card * mass weight part
  let full (weight : ℕ → ℝ) := ∑ point ∈ clear points hits primes, weight point
  let tail (weight : ℕ → ℝ) := ∑ part ∈ last, mass weight part
  let budget := ((Page.smallParts primes width).card : ℝ) * price
  have total (parts : Finset (Finset ℕ)) (inside : parts ⊆ Page.smallParts primes width) :
      (∑ part ∈ parts, |mass first part - mass second part|) ≤ budget := by
    refine (sum_le_sum fun part member => estimate part (inside member)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inside)) valid
  have middle : |partialSum first - partialSum second| ≤ budget := by
    unfold partialSum
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact total short fun _ member => Page.mem_smallParts.mpr
      ⟨mem_powerset.mp (mem_filter.mp member).1, (mem_filter.mp member).2.le⟩
  have boundary : |tail first - tail second| ≤ budget := by
    unfold tail
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (total last fun _ member =>
      Page.mem_smallParts.mpr ⟨(mem_powersetCard.mp member).1, (mem_powersetCard.mp member).2.le⟩)
  have left : |partialSum first - full first| ≤ tail first :=
    weighted primes points hits first nonnegFirst positive
  have right : |partialSum second - full second| ≤ tail second :=
    weighted primes points hits second nonnegSecond positive
  change |full first - full second| ≤ 2 * (budget + tail second)
  rw [abs_le] at left right middle boundary ⊢
  constructor <;> linarith only [left, right, middle, boundary]

end Jacobsthal.Bonferroni
