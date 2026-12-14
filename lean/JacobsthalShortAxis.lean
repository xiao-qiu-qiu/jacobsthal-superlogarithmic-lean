import Mathlib

namespace Jacobsthal.Rectangle

def cutBack (top mesh : ℕ) := top - (top / (mesh + 1) + 1)

theorem cutBack_bounds {top mesh : ℕ} (pos : 0 < top) (fine : 0 < mesh) :
    let base := cutBack top mesh
    base < top ∧ (top : ℝ) ≤ ((base : ℝ) + 1) * (1 + 1 / (mesh : ℝ)) ∧
      (top : ℝ) ≤ ((mesh : ℝ) + 1) * (top - (base : ℝ)) := by
  have fits : top / (mesh + 1) + 1 ≤ top := Nat.div_lt_self pos (by omega)
  have identity : (cutBack top mesh : ℝ) =
      (top : ℝ) - (((top / (mesh + 1) : ℕ) : ℝ) + 1) := by
    rw [cutBack, Nat.cast_sub fits, Nat.cast_add, Nat.cast_one]
  have below : ((top / (mesh + 1) : ℕ) : ℝ) * ((mesh : ℝ) + 1) ≤ top := by
    exact_mod_cast Nat.div_mul_le_self top (mesh + 1)
  have above : (top : ℝ) < ((mesh : ℝ) + 1) * (((top / (mesh + 1) : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ top (Nat.succ_pos mesh)
  refine ⟨Nat.sub_lt pos (Nat.succ_pos _), ?_, ?_⟩
  · rw [identity, mul_add, mul_one, ← mul_div_assoc, mul_one, ← sub_le_iff_le_add',
      le_div_iff₀ (Nat.cast_pos.mpr fine)]
    linarith only [below]
  · rw [identity, sub_sub_cancel]
    exact above.le

theorem level_gap {base top mesh : ℕ} (amount : ℕ) (lower : base < top) (fine : 0 < mesh)
    (near : (top : ℝ) ≤ ((base : ℝ) + 1) * (1 + 1 / (mesh : ℝ))) :
    ((amount / (base + 1) : ℕ) : ℝ) - ((amount / top : ℕ) : ℝ) ≤
      (amount : ℝ) / mesh / top + 1 := by
  have topPos := (Nat.zero_le base).trans_lt lower
  have first : ((amount / (base + 1) : ℕ) : ℝ) * ((base : ℝ) + 1) ≤ amount := by
    exact_mod_cast Nat.div_mul_le_self amount (base + 1)
  have last : (amount : ℝ) < (top : ℝ) * (((amount / top : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ amount topPos
  have bound : ((amount / (base + 1) : ℕ) : ℝ) * top ≤
      (amount : ℝ) * (1 + 1 / (mesh : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left near (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right first (by positivity)
  rw [mul_add, mul_one, ← mul_div_assoc, mul_one] at bound
  rw [← sub_le_iff_le_add, le_div_iff₀ (Nat.cast_pos.mpr topPos)]
  linarith only [bound, last]

end Jacobsthal.Rectangle
