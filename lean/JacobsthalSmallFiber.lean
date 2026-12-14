import JacobsthalFiberBlock
import JacobsthalFiberSum

open Filter Real

namespace Jacobsthal.Page

theorem Window.two_low {data : EndData} {width : ℕ} (window : Window width)
    (shape : data.Parameters width) : 2 ≤ data.low := by
  rw [shape.low_eq]
  apply Nat.le_floor
  have lower := one_le_rpow (by linarith only [window.large] : 1 ≤ log width)
    (by norm_num : (0 : ℝ) ≤ 0.1)
  rw [Nat.cast_ofNat]
  linarith only [lower, add_one_le_exp (log width ^ (0.1 : ℝ))]

theorem Family.small_fiber (family : Family) : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ), data.Parameters width →
      let profile := family.profile data width residue
      0 < profile.conductor → profile.conductor ∣ 2 * data.denominator →
      ∀ prime : ℕ, prime.Prime → data.low < prime → prime ≤ EndData.switchPoint width →
      ¬ data.numerator ≡ (data.denominator : ℤ) * residue prime [ZMOD prime] →
      ((forbiddenFiber (data.positive width residue profile) residue prime).card : ℝ) ≤
        72 * (profile.rate * width) / prime := by
  filter_upwards [windows, family.fiber_block] with width window block
  intro data residue shape profile present divides prime primality above small different
  have params : data.LayerParams width residue profile.law :=
    family.params residue shape (by linarith only [window.large])
  have test : FiberPrime data residue prime :=
    ⟨primality, above, different, window.two_low shape, shape.denominator_low, shape.denominator_pos⟩
  have positive : 0 < profile.rate := sub_pos.mpr (family.beta_lt width)
  have price : 0 ≤ 12 * (profile.rate * width) / prime := by positivity
  refine (sum_fiber (profile := profile) params price ?_).trans_eq (by ring)
  intro side value member chosen
  exact block data residue side value prime shape member test small present divides chosen

end Jacobsthal.Page
