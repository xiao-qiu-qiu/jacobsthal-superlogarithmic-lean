import JacobsthalMassFormulas

open Filter

namespace Jacobsthal
namespace Page.Family

def FiberInput (family : Family) : Prop :=
  ∀ (width : ℕ → ℕ) (residue : ℕ → ℕ → ℕ) (data : ℕ → EndData), Tendsto width atTop atTop →
    (∀ᶠ index in atTop, (data index).Parameters (width index)) →
    Exceptional (family.profiles width residue data) →
    ∃ (constant : ℝ) (weight : ℕ → ℕ → ℝ), 0 ≤ constant ∧ ∀ᶠ index in atTop,
      ((data index).finish (width index) (residue index) (family.profiles width residue data index)
        (weight index)).SplitFibers (width index) (residue index) constant

theorem target_of_fiber_input {family : Family} (input : family.FiberInput) : Target := by
  apply target (family := family)
  intro width residue data grows shape
  exact ⟨family.blocks residue grows shape, family.positive_blocks grows shape,
    input width residue data grows shape⟩

end Page.Family

theorem target_of_fibers (input : ∀ family : Page.Family, family.FiberInput) : Target := by
  obtain ⟨family⟩ := Page.exists_family
  exact Page.Family.target_of_fiber_input (input family)

end Jacobsthal
