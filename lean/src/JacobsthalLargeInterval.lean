import JacobsthalLargeCost
import JacobsthalRoughEdges

open Finset Real

noncomputable section

namespace Jacobsthal.Page

def bigLeft (data : EndData) (width : ℕ) (side : Bool) (value factor : ℕ) :=
  max (bigCut width) ((roughLower data width side value : ℝ) / factor)

def bigRight (data : EndData) (width : ℕ) (side : Bool) (value factor : ℕ) :=
  (roughUpper data width side value : ℝ) / factor

def bigSize (width value factor : ℕ) := cap width / value / factor

variable {data : EndData} {width value factor number : ℕ} {side : Bool}

theorem big_inside (positive : 0 < factor)
    (zone : number ∈ Ioc (roughLower data width side value) (roughUpper data width side value))
    (divides : factor ∣ number) (huge : bigCut width < ((number / factor : ℕ) : ℝ)) :
    bigLeft data width side value factor < ((number / factor : ℕ) : ℝ) ∧
      ((number / factor : ℕ) : ℝ) ≤ bigRight data width side value factor := by
  obtain ⟨lower, upper⟩ := mem_Ioc.mp zone
  have realPos : 0 < (factor : ℝ) := Nat.cast_pos.mpr positive
  refine ⟨max_lt huge ?_, ?_⟩
  · rw [Nat.cast_div divides realPos.ne', div_lt_div_iff_of_pos_right realPos]
    exact Nat.cast_lt.mpr lower
  · rw [bigRight, Nat.cast_div divides realPos.ne', div_le_div_iff_of_pos_right realPos]
    exact Nat.cast_le.mpr upper

private theorem rough_gap (data : EndData) (width : ℕ) (side : Bool) (value : ℕ) :
    (roughUpper data width side value : ℝ) - roughLower data width side value ≤
      (width : ℝ) * data.denominator / value + 1 := by
  let bottom := exp (90 / 100 * log width)
  have lower : max bottom (data.plateLeft width side value - shift side value) <
      (roughLower data width side value : ℝ) + 1 := Nat.lt_floor_add_one _
  have upper : (roughUpper data width side value : ℝ) ≤
      max bottom (data.plateRight width side value - shift side value) :=
    Nat.floor_le ((exp_pos _).le.trans (le_max_left _ _))
  have diff : data.plateRight width side value - data.plateLeft width side value =
      (width : ℝ) * data.denominator / value := by
    cases side <;> simp only [EndData.plateLeft, EndData.plateRight, Bool.false_eq_true, ↓reduceIte]
      <;> ring
  obtain ⟨first, second⟩ := max_lt_iff.mp lower
  rcases le_max_iff.mp upper with clipped | full
  · linarith only [first, clipped, show 0 ≤ (width : ℝ) * data.denominator / value by positivity]
  · linarith only [second, full, diff]

theorem big_interval (large : 1 ≤ log width) (shape : data.Parameters width)
    (pos : 0 < value) (small : value ≤ width) (positive : 0 < factor)
    (nonempty : bigLeft data width side value factor < bigRight data width side value factor) :
    bigRight data width side value factor ≤ bigSize width value factor ∧
      bigRight data width side value factor - bigLeft data width side value factor ≤
        2 * ((width : ℝ) / value / factor) * data.denominator := by
  have realPos : 0 < (factor : ℝ) := Nat.cast_pos.mpr positive
  have lower : (roughLower data width side value : ℝ) / factor ≤
      bigLeft data width side value factor := le_max_right _ _
  have ordered : roughLower data width side value < roughUpper data width side value :=
    Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right realPos).mp (lower.trans_lt nonempty))
  have zone := mem_Ioc.mpr ⟨ordered, le_rfl⟩
  have plate := ((rough_edge_iff shape.denominator_pos pos).mp zone).2
  refine ⟨div_le_div_of_nonneg_right (rough_tail_cap large shape pos plate) realPos.le, ?_⟩
  have one : 1 ≤ (data.denominator : ℝ) :=
    by exact_mod_cast (show 1 ≤ data.denominator from shape.denominator_pos)
  have absorbs : 1 ≤ (width : ℝ) * data.denominator / value :=
    (one_le_div (Nat.cast_pos.mpr pos)).mpr ((Nat.cast_le.mpr small).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) one))
  refine (sub_le_sub le_rfl lower).trans ?_
  rw [bigRight, ← sub_div]
  refine (div_le_div_of_nonneg_right (rough_gap data width side value) realPos.le).trans ?_
  calc
    _ ≤ ((width : ℝ) * data.denominator / value + (width : ℝ) * data.denominator / value) / factor :=
      div_le_div_of_nonneg_right (add_le_add le_rfl absorbs) realPos.le
    _ = _ := by ring

end Jacobsthal.Page
