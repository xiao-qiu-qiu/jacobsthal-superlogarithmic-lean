import JacobsthalTwistSieve
import JacobsthalBigRegion

open Real Finset Filter H2ANT.PrimeDistribution
open scoped Classical

noncomputable section

namespace Jacobsthal.Page.Family

variable (family : Family) {data : EndData} {width value factor : ℕ} {residue : ℕ → ℕ}
    {part : Finset ℕ} {left right : ℝ} {side : Bool}

def twistModel (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool)
    (value : ℕ) (left right : ℝ) (part : Finset ℕ) :=
  family.mainTerm width (intersectionMod data part) (representative data residue side value part) right -
    family.mainTerm width (intersectionMod data part) (representative data residue side value part) left

theorem twist_model_eq (side : Bool) (width value : ℕ) (residue : ℕ → ℕ)
    (left right : ℝ) (part : Finset ℕ) (pos : 0 < data.denominator) :
    family.twistModel data width residue side value left right part =
      localWeight data part * (right - left -
        family.symbol width (intersectionMod data part) (representative data residue side value part) *
          (exceptionalTerm (family.beta width) right - exceptionalTerm (family.beta width) left)) /
        data.denominator.totient := by
  have positive : (data.denominator.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr pos).ne'
  unfold twistModel mainTerm localWeight
  rw [div_mul_eq_mul_div, ← sub_div, div_right_comm, mul_div_cancel_left₀ _ positive]
  ring

theorem twist_model_bound (side : Bool) (params : data.LayerParams width residue (law data width residue))
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value) (above : 1 ≤ left) (order : left ≤ right)
    (positive : 0 < (family.key width).1) :
    |family.twistModel data width residue side value left right part| ≤
      2 * (right - left) * localWeight data part := by
  have pos := params.geometry.denominator_pos
  obtain ⟨_, _, _, _, _, _, half, small, _⟩ := family.marked_of_positive positive
  have beta : 0 ≤ family.beta width := by linarith only [half]
  obtain ⟨ratio, limits, jump⟩ := exceptional_ratio beta small.le above order
  have lower := mul_nonneg (sub_nonneg.mpr order) limits.1
  have upper := mul_le_of_le_one_right (sub_nonneg.mpr order) limits.2
  have scalar : 0 ≤ localWeight data part := by unfold localWeight; positivity
  have totient : (1 : ℝ) ≤ data.denominator.totient := by
    exact_mod_cast (Nat.totient_pos.mpr pos)
  rw [family.twist_model_eq side width value residue left right part pos, abs_div, abs_mul,
    abs_of_nonneg scalar, abs_of_nonneg (Nat.cast_nonneg data.denominator.totient : (0 : ℝ) ≤ _)]
  refine (div_le_self (mul_nonneg scalar (abs_nonneg _)) totient).trans ?_
  rw [mul_comm (2 * _)]
  apply mul_le_mul_of_nonneg_left _ scalar
  rw [family.symbol_eq side pos params.reduced member inside, jump, abs_le]
  split
  · split <;> constructor <;> linarith only [order, lower, upper]
  · constructor <;> linarith only [order]

theorem twist_model_sum (params : data.LayerParams width residue (law data width residue))
    (member : value ∈ (law data width residue).samples)
    (nonzero : (law data width residue).mass value ≠ 0)
    (selected : (family.profile data width residue).coefficient side value = 1) (left right : ℝ) :
    (∑ part ∈ (active data width residue value).powerset, (-1 : ℝ) ^ part.card *
      family.twistModel data width residue side value left right part) =
    (law data width residue).mass value * value / data.denominator * (right - left -
      (exceptionalTerm (family.beta width) right - exceptionalTerm (family.beta width) left)) := by
  have pos := params.geometry.denominator_pos
  let jump := exceptionalTerm (family.beta width) right - exceptionalTerm (family.beta width) left
  let sign (part : Finset ℕ) := family.symbol width (intersectionMod data part)
    (representative data residue side value part)
  have piece (part : Finset ℕ) :
      (-1 : ℝ) ^ part.card * family.twistModel data width residue side value left right part =
        ((-1 : ℝ) ^ part.card * localWeight data part * (right - left) -
          (-1 : ℝ) ^ part.card * localWeight data part * sign part * jump) /
            data.denominator.totient := by
    rw [family.twist_model_eq side width value residue left right part pos]
    unfold jump sign
    ring
  simp_rw [piece]
  rw [← sum_div, sum_sub_distrib, ← sum_mul, ← sum_mul, ordinary_sum family pos member]
  unfold sign
  rw [family.character_sum side pos params.reduced member nonzero, selected]
  have positive := Nat.cast_ne_zero (R := ℝ) |>.mpr (Nat.totient_pos.mpr pos).ne'
  unfold volume jump
  apply (div_eq_iff positive).mpr
  ring

theorem twist_model_error :
    ∀ᶠ width : ℕ in atTop, ∀ (data : EndData) (residue : ℕ → ℕ) (side : Bool)
      (value factor : ℕ) (left right size : ℝ),
      data.Parameters width → CoFactor (family.key width) data.low factor →
      value ∈ (law data width residue).samples → bigCut width ≤ left → left ≤ right → right ≤ size →
      2 * (∑ part ∈ smallParts (active data width residue value) width,
        |twistActual data residue side value factor left right part -
          family.twistModel data width residue side value left right part|) ≤
        size * exp (-2 * log width ^ (0.06 : ℝ)) := by
  obtain ⟨speed, constant, speedPos, pos, bound⟩ := family.theta_estimate
  filter_upwards [windows, big_region speedPos pos family.speed_pos]
    with width window region data residue side value factor left right size shape fact member
      above order below
  have params : data.LayerParams width residue (law data width residue) :=
    family.params residue shape (by linarith only [window.large])
  have one : 1 ≤ left := (one_le_exp_iff.mpr
    (rpow_nonneg (log_natCast_nonneg width) (0.9 : ℝ))).trans above
  obtain ⟨large, valid, cost, _⟩ := region size (above.trans (order.trans below))
  obtain ⟨count, sizes⟩ := window.count data residue value shape
  have single (part : Finset ℕ) (listed : part ∈ smallParts (active data width residue value) width) :
      |twistActual data residue side value factor left right part -
        family.twistModel data width residue side value left right part| ≤
          2 * (constant * remainder speed size) := by
    have inside := (mem_smallParts.mp listed).1
    let : NeZero (intersectionMod data part) := ⟨(intersectionMod_pos shape.denominator_pos inside).ne'⟩
    have unit := twist_unit side fact params member inside
    have lower := bound large valid (sizes part listed) unit one (order.trans below)
    have upper := bound large valid (sizes part listed) unit (one.trans order) below
    unfold mainTerm at lower upper
    rw [family.twist_symbol side fact params member inside] at lower upper
    rw [twist_actual side fact params member inside order, twistModel, sub_sub_sub_comm, two_mul]
    exact (abs_sub _ _).trans (add_le_add upper lower)
  have nonneg : 0 ≤ constant * remainder speed size :=
    mul_nonneg pos.le (mul_nonneg ((exp_pos _).le.trans large) (exp_pos _).le)
  refine le_trans ?_ cost
  refine (mul_le_mul_of_nonneg_left (sum_le_sum single) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right count nonneg]

end Jacobsthal.Page.Family
