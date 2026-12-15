import JacobsthalSmallFiber
import JacobsthalFiberTarget

open Filter Finset

namespace Jacobsthal

structure EndData.WeightBounds (data : EndData) (width : ℕ) (residue : ℕ → ℕ)
    (constant : ℝ) : Prop where
  nonnegative : ∀ point ∈ range width, 0 ≤ data.weight point
  on_candidates : ∀ point ∈ data.candidates, data.weight point = 2
  total_bound : data.totalWeight width ≤ constant * data.scale
  middle_bound : ∀ prime : ℕ, prime.Prime → data.low < prime →
    EndData.switchPoint width < prime → prime ≤ data.large →
    ¬ data.numerator ≡ (data.denominator : ℤ) * residue prime [ZMOD prime] →
    ∑ point ∈ forbiddenFiber (range width) residue prime, data.weight point ≤
      (data.totalWeight width + data.scale) / prime

namespace Page.Family

def WeightInput (family : Family) : Prop :=
  ∀ (width : ℕ → ℕ) (residue : ℕ → ℕ → ℕ) (data : ℕ → EndData), Tendsto width atTop atTop →
    (∀ᶠ index in atTop, (data index).Parameters (width index)) →
    Exceptional (family.profiles width residue data) →
    ∃ (constant : ℝ) (weight : ℕ → ℕ → ℝ), ∀ᶠ index in atTop,
      ((data index).finish (width index) (residue index) (family.profiles width residue data index)
        (weight index)).WeightBounds (width index) (residue index) constant

theorem fibers_of_weights {family : Family} (input : family.WeightInput) : family.FiberInput := by
  intro width residue data grows shape rare
  obtain ⟨constant, weight, bounds⟩ := input width residue data grows shape rare
  refine ⟨max 72 constant, weight, le_max_of_le_left (by norm_num), ?_⟩
  filter_upwards [shape, rare.2.2, bounds, grows.eventually family.small_fiber]
    with index params occurs bound small
  let profile := family.profiles width residue data index
  have positive : 0 ≤ profile.rate := sub_nonneg.mpr (family.beta_lt (width index)).le
  have scale := mul_nonneg positive (Nat.cast_nonneg (width index))
  refine ⟨?_, bound.nonnegative, bound.on_candidates, bound.total_bound.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) scale), bound.middle_bound⟩
  intro prime primality above close different
  exact (small (data index) (residue index) params occurs.1 occurs.2.1 prime primality above close
    different).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) scale) (Nat.cast_nonneg _))

theorem target_of_weight_input {family : Family} (input : family.WeightInput) : Target :=
  target_of_fiber_input (fibers_of_weights input)

end Page.Family

theorem target_of_weights (input : ∀ family : Page.Family, family.WeightInput) : Target := by
  obtain ⟨family⟩ := Page.exists_family
  exact Page.Family.target_of_weight_input (input family)

end Jacobsthal
