import JacobsthalStripStep
import JacobsthalHyperSplit

open Finset Real

namespace Jacobsthal.Rectangle

variable {prime residue step limit mesh top : ℕ} [Fact prime.Prime]

theorem partial_bound (first second amount : ℕ) (target : ¬prime ∣ residue)
    (stride : ¬prime ∣ step) (fine : 0 < mesh) (within : top ≤ limit) :
    |partialHyper prime residue step first second amount top| ≤
      stripCost prime amount limit mesh * segment 0 top + (top : ℝ) / prime := by
  induction top using Nat.strong_induction_on with
  | ind top prior =>
    rcases Nat.eq_zero_or_pos top with zero | pos
    · simp [zero, partialHyper, axis, segment]
    let base := cutBack top mesh
    have lower : base < top := (cutBack_bounds pos fine).1
    have split : partialHyper prime residue step first second amount top =
        partialHyper prime residue step first second amount base +
          ∑ entry ∈ axis base top step first, rowSum prime residue step second entry (amount / entry) := by
      unfold partialHyper axis
      simp only [sum_filter]
      exact (sum_Ioc_consecutive _ (Nat.zero_le base) lower.le).symm
    have earlier := prior base lower (lower.le.trans within)
    have latest := strip_step first second amount target stride pos fine within
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add earlier latest).trans_eq ?_)
    rw [← segment_add lower.le]
    unfold base
    ring

theorem hyper_bound (first second amount : ℕ) (target : ¬prime ∣ residue)
    (stride : ¬prime ∣ step) (fine : 0 < mesh)
    (within : Nat.sqrt amount ≤ limit) :
    |hyper prime residue step first second amount| ≤
      2 * (stripCost prime amount limit mesh * (1 + log (Nat.sqrt amount)) +
        (limit : ℝ) / prime) + boxCost prime amount limit := by
  let root := Nat.sqrt amount
  have estimate (left right : ℕ) :
      |partialHyper prime residue step left right amount root| ≤
      stripCost prime amount limit mesh * (1 + log root) + (limit : ℝ) / prime :=
    (partial_bound left right amount target stride fine within).trans (add_le_add
      (mul_le_mul_of_nonneg_left (segment_le root) (stripCost_nonneg ..))
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr within) (Nat.cast_nonneg _)))
  have square : (root : ℝ) * root ≤ 2 * amount := by
    have valid : (root : ℝ) * root ≤ amount := by exact_mod_cast Nat.sqrt_le amount
    linarith only [valid, Nat.cast_nonneg (α := ℝ) amount]
  have box := (axis_box 0 root first second root target stride).trans
    (boxCost_bound within square)
  rw [hyper_split, two_mul]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (estimate first second) (estimate second first))) box)

end Jacobsthal.Rectangle
