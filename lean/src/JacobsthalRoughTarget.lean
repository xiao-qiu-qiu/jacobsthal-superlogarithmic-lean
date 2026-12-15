import JacobsthalRoughPoint
import JacobsthalWeightTarget

open Filter Finset

namespace Jacobsthal
namespace Page.Family

noncomputable def weighted (family : Family) (data : EndData) (width : ℕ) (residue : ℕ → ℕ) :=
  data.finish width residue (family.profile data width residue)
    (family.roughWeight data width residue)

structure Distribution (family : Family) (data : EndData) (width : ℕ) (residue : ℕ → ℕ)
    (constant : ℝ) : Prop where
  total : (family.weighted data width residue).totalWeight width ≤
    constant * ((family.profile data width residue).rate * width)
  middle : ∀ prime : ℕ, prime.Prime → data.low < prime → EndData.switchPoint width < prime →
    prime ≤ data.large → ¬ data.numerator ≡ (data.denominator : ℤ) * residue prime [ZMOD prime] →
    ∑ point ∈ forbiddenFiber (range width) residue prime,
      family.roughWeight data width residue point ≤
      ((family.weighted data width residue).totalWeight width +
        (family.profile data width residue).rate * width) / prime

def RoughInput (family : Family) : Prop :=
  ∀ (width : ℕ → ℕ) (residue : ℕ → ℕ → ℕ) (data : ℕ → EndData), Tendsto width atTop atTop →
    (∀ᶠ index in atTop, (data index).Parameters (width index)) →
    Exceptional (family.profiles width residue data) →
    ∃ constant : ℝ, ∀ᶠ index in atTop,
      family.Distribution (data index) (width index) (residue index) constant

theorem weights_of_rough {family : Family} (input : family.RoughInput) : family.WeightInput := by
  intro width residue data grows shape rare
  obtain ⟨constant, estimates⟩ := input width residue data grows shape rare
  refine ⟨constant, fun index => family.roughWeight (data index) (width index) (residue index), ?_⟩
  filter_upwards [grows.eventually windows, shape, rare.2.2, estimates]
    with index window params occurs bounds
  exact ⟨fun point _ => family.rough_nonneg (width := width index) occurs.1
      (data index) (residue index) point,
    fun _ member => family.rough_two window params occurs.2.1 occurs.2.2 member,
    bounds.total, bounds.middle⟩

theorem target_of_distribution {family : Family} (input : family.RoughInput) : Target :=
  target_of_weight_input (weights_of_rough input)

end Page.Family

theorem target_of_rough (input : ∀ family : Page.Family, family.RoughInput) : Target := by
  obtain ⟨family⟩ := Page.exists_family
  exact Page.Family.target_of_distribution (input family)

end Jacobsthal
