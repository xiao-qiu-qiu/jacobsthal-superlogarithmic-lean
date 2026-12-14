import JacobsthalScaled

open Finset Real
open scoped Classical

namespace Jacobsthal.Page

theorem sum_fiber {data : EndData} {width prime : ℕ} {residue : ℕ → ℕ}
    {profile : Character.Profile} {price : ℝ}
    (params : data.LayerParams width residue profile.law) (nonnegative : 0 ≤ price)
    (bound : ∀ side, ∀ value ∈ profile.law.samples, profile.coefficient side value = 1 →
      ((forbiddenFiber (data.block width residue side value) residue prime).card : ℝ) ≤
        price * profile.law.allowance (log width ^ (0.2 : ℝ)) value) :
    ((forbiddenFiber (data.positive width residue profile) residue prime).card : ℝ) ≤
      6 * price := by
  let keys := (univ : Finset Bool) ×ˢ profile.law.samples
  let chosen := keys.filter fun key => profile.coefficient key.1 key.2 = 1
  let pieces (key : Bool × ℕ) := forbiddenFiber (data.block width residue key.1 key.2) residue prime
  let bill (key : Bool × ℕ) := price * profile.law.allowance (log width ^ (0.2 : ℝ)) key.2
  have cover : forbiddenFiber (data.positive width residue profile) residue prime ⊆
      chosen.biUnion pieces := by
    intro point present
    obtain ⟨listed, hit⟩ := mem_filter.mp present
    obtain ⟨inside, sifted, value, tail, split, selected⟩ := mem_filter.mp listed
    refine mem_biUnion.mpr ⟨(decide (0 < data.signedValue point), value), ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, params.smooth_mem sifted split⟩, selected⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨inside, sifted, rfl, tail, split⟩, hit⟩
  have count := (card_le_card cover).trans card_biUnion_le
  have level := rpow_nonneg (log_nonneg params.large) (0.2 : ℝ)
  calc
    _ ≤ ∑ key ∈ chosen, ((pieces key).card : ℝ) := by exact_mod_cast count
    _ ≤ ∑ key ∈ chosen, bill key := by
      refine sum_le_sum fun key member => ?_
      obtain ⟨listed, selected⟩ := mem_filter.mp member
      exact bound key.1 key.2 (mem_product.mp listed).2 selected
    _ ≤ ∑ key ∈ keys, bill key := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun key _ _ => ?_
      have mass := profile.law.mass_nonneg key.2
      unfold bill Character.Law.allowance
      positivity
    _ ≤ 6 * price := by
      have total := mul_le_mul_of_nonneg_left (profile.law.allowance_sum level params.cutoff)
        nonnegative
      unfold keys
      rw [sum_product, Fintype.sum_bool]
      simp only [bill, ← mul_sum]
      linarith only [total]

end Jacobsthal.Page
