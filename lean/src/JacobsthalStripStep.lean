import JacobsthalStrip
import JacobsthalStripBudget

open Finset Real

noncomputable section

namespace Jacobsthal.Rectangle

def boxCost (prime amount limit : ℕ) :=
  ((limit : ℝ) / prime + 1) * cost prime + 2 * (amount : ℝ) / prime / prime

def stripCost (prime amount limit mesh : ℕ) :=
  ((mesh : ℝ) + 1) * boxCost prime amount limit + (amount : ℝ) / mesh / prime

theorem cost_nonneg (prime : ℕ) : 0 ≤ cost prime := by unfold cost; positivity

theorem boxCost_nonneg (prime amount limit : ℕ) : 0 ≤ boxCost prime amount limit := by
  have price := cost_nonneg prime
  unfold boxCost
  positivity

theorem stripCost_nonneg (prime amount limit mesh : ℕ) :
    0 ≤ stripCost prime amount limit mesh := by
  have price := boxCost_nonneg prime amount limit
  unfold stripCost
  positivity

variable {top base limit mesh amount prime residue step : ℕ}

theorem boxCost_bound (within : top ≤ limit) {height : ℕ}
    (product : (top : ℝ) * height ≤ 2 * amount) :
    ((top : ℝ) / prime + 1) * cost prime + ((top : ℝ) / prime) * ((height : ℝ) / prime) ≤
      boxCost prime amount limit := by
  refine add_le_add (mul_le_mul_of_nonneg_right (add_le_add
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr within) (Nat.cast_nonneg _)) le_rfl)
    (cost_nonneg _)) ?_
  rw [div_mul_div_comm, ← div_div]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right product (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem strip_product (fine : 0 < mesh)
    (near : (top : ℝ) ≤ ((base : ℝ) + 1) * (1 + 1 / (mesh : ℝ))) {height : ℕ}
    (bounded : height ≤ amount / (base + 1)) :
    (top : ℝ) * height ≤ 2 * amount := by
  have one : 1 ≤ (mesh : ℝ) := by exact_mod_cast (show 1 ≤ mesh from fine)
  have extra := div_le_self (by norm_num : (0 : ℝ) ≤ 1) one
  have level : (height : ℝ) * ((base : ℝ) + 1) ≤ amount := by
    exact_mod_cast (Nat.le_div_iff_mul_le (Nat.succ_pos base)).mp bounded
  have upper : (top : ℝ) ≤ ((base : ℝ) + 1) * 2 :=
    near.trans (mul_le_mul_of_nonneg_left (by linarith only [extra]) (by positivity))
  linarith only [level, mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg height)]

theorem strip_gap (amount prime : ℕ) (lower : base < top) (fine : 0 < mesh)
    (near : (top : ℝ) ≤ ((base : ℝ) + 1) * (1 + 1 / (mesh : ℝ))) :
    ((top : ℝ) - base) * (((amount / (base + 1) : ℕ) : ℝ) - ((amount / top : ℕ) : ℝ)) / prime ≤
      (amount : ℝ) / mesh / prime * segment base top + ((top : ℝ) - base) / prime := by
  have positive : 0 < (top : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le base).trans_lt lower)
  have width : 0 ≤ (top : ℝ) - base := sub_nonneg.mpr (Nat.cast_le.mpr lower.le)
  have widthBound := mul_le_mul_of_nonneg_left (level_gap amount lower fine near) width
  have loss := mul_le_mul_of_nonneg_right (segment_width lower)
    (by positivity : 0 ≤ (amount : ℝ) / mesh / top)
  rw [mul_assoc, mul_div_cancel₀ _ positive.ne'] at loss
  refine (div_le_div_of_nonneg_right widthBound (Nat.cast_nonneg prime)).trans ?_
  rw [mul_add, mul_one, add_div, div_mul_eq_mul_div, mul_comm ((amount : ℝ) / mesh)]
  exact add_le_add (div_le_div_of_nonneg_right loss (Nat.cast_nonneg _)) le_rfl

theorem strip_step [Fact prime.Prime] (first second amount : ℕ)
    (target : ¬prime ∣ residue) (stride : ¬prime ∣ step)
    (pos : 0 < top) (fine : 0 < mesh) (within : top ≤ limit) :
    let base := cutBack top mesh
    |∑ entry ∈ axis base top step first, rowSum prime residue step second entry (amount / entry)| ≤
      stripCost prime amount limit mesh * segment base top + ((top : ℝ) - base) / prime := by
  intro base
  obtain ⟨lower, near, _⟩ := cutBack_bounds pos fine
  have boxes (height : ℕ) (short : height ≤ amount / (base + 1)) :=
    (axis_box base top first second height target stride).trans
      (boxCost_bound within (strip_product fine near short))
  have firstBound := row_sandwich prime residue step first second amount lower boxes
  have last := strip_gap amount prime lower fine near
  have count := mul_le_mul_of_nonneg_left (segment_charge pos fine)
    (boxCost_nonneg prime amount limit)
  unfold stripCost base
  linarith only [firstBound, last, count]

end Jacobsthal.Rectangle
