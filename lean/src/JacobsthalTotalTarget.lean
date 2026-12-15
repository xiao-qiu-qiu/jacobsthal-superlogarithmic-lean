import JacobsthalRoughFiber

open Filter

namespace Jacobsthal
namespace Page.Family

def TotalInput (family : Family) : Prop :=
  ∀ (width : ℕ → ℕ) (residue : ℕ → ℕ → ℕ) (data : ℕ → EndData), Tendsto width atTop atTop →
    (∀ᶠ index in atTop, (data index).Parameters (width index)) →
    Exceptional (family.profiles width residue data) →
    ∃ constant : ℝ, ∀ᶠ index in atTop,
      (family.weighted (data index) (width index) (residue index)).totalWeight (width index) ≤
        constant * ((family.profile (data index) (width index) (residue index)).rate * width index)

theorem rough_of_total {family : Family} (input : family.TotalInput) : family.RoughInput := by
  intro width residue data grows shape rare
  obtain ⟨constant, estimates⟩ := input width residue data grows shape rare
  refine ⟨constant, ?_⟩
  filter_upwards [estimates, grows.eventually family.rough_fiber, rare.2.2, shape]
    with index total bound occurs params
  refine ⟨total, ?_⟩
  intro prime primality large above below different
  have gap := (abs_le.mp (bound (data index) (residue index) params occurs.1 occurs.2.1
    prime primality large above below different)).2
  rw [le_div_iff₀ (Nat.cast_pos.mpr primality.pos), mul_comm]
  exact (sub_le_iff_le_add.mp gap).trans_eq (add_comm _ _)

theorem target_of_total {family : Family} (input : family.TotalInput) : Target :=
  target_of_distribution (rough_of_total input)

end Page.Family

theorem target_of_total (input : ∀ family : Page.Family, family.TotalInput) : Target := by
  obtain ⟨family⟩ := Page.exists_family
  exact Page.Family.target_of_total (input family)

end Jacobsthal
