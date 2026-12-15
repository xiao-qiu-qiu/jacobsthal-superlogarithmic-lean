import JacobsthalRoughSum
import JacobsthalDenseBoundary

open Finset Filter Real Jacobsthal.Rectangle

namespace Jacobsthal.Page.Family

variable (family : Family) {data : EndData} {width value prime : ℕ} {residue : ℕ → ℕ}
    {side : Bool}

theorem rough_block_gap (window : DenseWindow data width) (test : FiberPrime data residue prime)
    (above : EndData.switchPoint width < prime) (below : prime ≤ data.large)
    (present : 0 < (family.key width).1) (divides : (family.key width).1 ∣ 2 * data.denominator)
    (member : value ∈ (law data width residue).samples)
    (selected : (family.profile data width residue).coefficient side value = 1) :
    let points := roughBlock data width residue (family.profile data width residue) side value
    let weight := fun point => divisorWeight (family.key width) (tailAt data value point)
    |(prime : ℝ) * (∑ point ∈ forbiddenFiber points residue prime, weight point) -
      ∑ point ∈ points, weight point| ≤ densePrice width value := by
  intro points weight
  let : Fact prime.Prime := ⟨test.isPrime⟩
  let target := (extraClass data residue side value prime).val
  have unit : ¬prime ∣ target := by
    rw [← ZMod.natCast_eq_zero_iff, show (target : ZMod prime) =
      extraClass data residue side value prime from ZMod.natCast_zmod_val _]
    exact (test.unit side member).ne_zero
  have equal : (prime : ℝ) * (∑ point ∈ forbiddenFiber points residue prime, weight point) =
      ∑ point ∈ points, counted (family.key width) prime target (tailAt data value point) := by
    rw [forbiddenFiber, sum_filter, mul_sum]
    refine sum_congr rfl fun point listed => ?_
    have hit := test.hit_iff member (roughBlock_identity member listed)
    have equivalence : point % prime = residue prime % prime ↔
        tailAt data value point ≡ target [MOD prime] := by
      rw [hit, ← ZMod.natCast_eq_natCast_iff]
      exact iff_of_eq (congrArg ((tailAt data value point : ZMod prime) = ·)
        (ZMod.natCast_zmod_val _).symm)
    simp only [weight, counted, mul_ite, mul_zero, equivalence]
  obtain ⟨_, _, _, _, real, _⟩ := family.marked_of_positive present
  rw [equal, roughBlock_sum test.positive member selected (counted (family.key width) prime target)]
  unfold weight points
  rw [roughBlock_sum test.positive member selected (divisorWeight (family.key width))]
  exact window.sifted_gap side member above below unit divides real

theorem rough_fiber : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ), data.Parameters width →
      let profile := family.profile data width residue
      0 < profile.conductor → profile.conductor ∣ 2 * data.denominator →
      ∀ prime : ℕ, prime.Prime → data.low < prime → EndData.switchPoint width < prime →
      prime ≤ data.large → ¬ data.numerator ≡ (data.denominator : ℤ) * residue prime [ZMOD prime] →
      |(prime : ℝ) * (∑ point ∈ forbiddenFiber (range width) residue prime,
        family.roughWeight data width residue point) -
        (family.weighted data width residue).totalWeight width| ≤ profile.rate * width := by
  filter_upwards [dense_windows, windows, family.buffer_bound, dense_fee]
    with width dense window lower fee data residue shape profile present divides
      prime primality large above below different
  have test : FiberPrime data residue prime :=
    ⟨primality, large, different, window.two_low shape, shape.denominator_low, shape.denominator_pos⟩
  have nonneg (value : ℕ) : 0 ≤ densePrice width value := by
    have high := log_natCast_nonneg width
    unfold densePrice cap scale
    positivity
  refine (family.rough_sum_bound data width residue prime (densePrice width) nonneg ?_).trans
    (fee data residue profile.rate (lower data residue shape present divides))
  exact fun _ member _ selected =>
    family.rough_block_gap (dense data shape) test above below present divides member selected

end Jacobsthal.Page.Family
