import JacobsthalTwistModel
import JacobsthalLargeInterval

open Real Finset Filter

namespace Jacobsthal.Page.Family

variable (family : Family)

theorem twist_bound : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value factor : ℕ) (left right : ℝ),
    data.Parameters width → (family.key width).1 ∣ 2 * data.denominator →
    value ∈ (law data width residue).samples → CoFactor (family.key width) data.low factor →
    (law data width residue).mass value ≠ 0 →
    (family.profile data width residue).coefficient side value = 1 →
    bigCut width ≤ left → left ≤ right → right ≤ bigSize width value factor →
    right - left ≤ 2 * ((width : ℝ) / value / factor) * data.denominator →
    (∑ number ∈ twistClear data width residue side value factor left right, log number) ≤
      2 * ((1 - family.beta width) * width * (law data width residue).mass value / factor) *
        log (bigSize width value factor) +
      5 * (bigSize width value factor * exp (-0.2 * log width ^ (0.06 : ℝ))) := by
  filter_upwards [windows, family.twist_model_error, massTail_small]
    with width window estimate tail data residue side value factor left right shape divides
      member fact nonzero selected above order below spanBound
  let size := bigSize width value factor
  let price := exp (-0.2 * log width ^ (0.06 : ℝ))
  let model := family.twistModel data width residue side value left right
  have params : data.LayerParams width residue (law data width residue) :=
    family.params residue shape (by linarith only [window.large])
  have pos := shape.denominator_pos
  have present := Nat.pos_of_dvd_of_pos divides (Nat.mul_pos (by norm_num) pos)
  obtain ⟨_, _, _, _, _, _, half, small, _⟩ := family.marked_of_positive present
  have one : 1 ≤ left := (one_le_exp_iff.mpr
    (rpow_nonneg (log_natCast_nonneg width) (0.9 : ℝ))).trans above
  have sizePos : 0 < size := zero_lt_one.trans_le (one.trans (order.trans below))
  have lower := estimate data residue side value factor left right size shape fact member above order below
  have lowCost : size * exp (-2 * log width ^ (0.06 : ℝ)) ≤ size * price :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by norm_num) (rpow_nonneg (log_natCast_nonneg _) _))) sizePos.le
  have highCost :
      2 * (∑ part ∈ (active data width residue value).powerset with cutOrder width ≤ part.card,
        |model part|) ≤ 4 * (size * price) := by
    have mass := (local_tail (value := value) (residue := residue) (width := width)
      family pos (cutOrder width)).trans (tail data residue value shape)
    have length : right - left ≤ size := (sub_le_self _ (zero_le_one.trans one)).trans below
    have cost := mul_le_mul length mass
      (sum_nonneg fun _ _ => by unfold localWeight; positivity) sizePos.le
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun part listed =>
      family.twist_model_bound side params member (mem_powerset.mp (mem_filter.mp listed).1)
        one order present) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [← mul_sum]
    change (right - left) * _ ≤ size * price at cost
    linarith only [cost]
  have comparison := twist_truncated side data width value factor residue left right window.order model
  unfold model at comparison highCost
  rw [family.twist_model_sum params member nonzero selected] at comparison
  have error := (abs_le.mp (comparison.trans (add_le_add (lower.trans lowCost) highCost))).2
  have rate := sub_nonneg.mpr small.le
  have massPos := (law data width residue).mass_nonneg value
  have factorPos := fact.pos
  have valPos := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
  have loss := slope_loss (show 0 < family.beta width by linarith only [half]) small.le one order
  have limit := mul_le_mul spanBound (mul_le_mul_of_nonneg_left
    (log_le_log (zero_lt_one.trans_le (one.trans order)) below) rate)
    (mul_nonneg rate (log_nonneg (one.trans order))) (by positivity)
  have main := mul_le_mul_of_nonneg_left (loss.trans limit)
    (by positivity : 0 ≤ (law data width residue).mass value * value / data.denominator)
  refine (sub_le_iff_le_add.mp error).trans ?_
  rw [add_comm]
  refine add_le_add (main.trans_eq ?_) ?_
  · field_simp
  · change size * price + 4 * (size * price) ≤ 5 * (size * price)
    linarith

end Jacobsthal.Page.Family
