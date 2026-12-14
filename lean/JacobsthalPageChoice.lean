import JacobsthalPage

open H2ANT.DirichletLFunctions Real

noncomputable section

namespace Jacobsthal.Page

variable {limit radius beta : ℝ} {key : Source}

theorem Marked.page_interval (marked : Marked limit radius key beta)
    (large : 2 ≤ limit) (positive : 0 < radius) {width : ℝ} (small : radius ≤ width) :
    beta ∈ Set.Icc (1 - width / log (limit + 2)) 1 := by
  obtain ⟨_, _, _, _, _, _, _, upper, inside, _⟩ := marked
  simp only [strip, Complex.ofReal_im, abs_zero, zero_add, Complex.ofReal_re] at inside
  have order := log_le_log (show 0 < limit + 2 by linarith)
    (show limit + 2 ≤ (limit + 2) * 2 by linarith)
  have lower := div_le_div₀ (positive.trans_le small).le small
    (log_pos (show 1 < limit + 2 by linarith)) order
  exact ⟨(sub_le_sub_left lower 1).trans inside, upper.le⟩

theorem Selection.zero_iff (picked : Selection limit radius key beta) {modulus : ℕ} [NeZero modulus]
    (bounded : (modulus : ℝ) ≤ limit) {chi : DirichletCharacter ℂ modulus} (nonprincipal : chi ≠ 1)
    {point : ℂ} (inside : strip limit radius point) :
    DirichletCharacter.LFunction chi point = 0 ↔ source chi = key ∧ point = (beta : ℂ) := by
  constructor
  · intro zero
    obtain ⟨same, real, _⟩ := picked.locate bounded nonprincipal inside zero
    exact ⟨same, real⟩
  · rintro ⟨rfl, rfl⟩
    rcases picked.choice with empty | present
    · exact (chi.conductor_ne_zero empty.1).elim
    · exact present.lift

theorem universal_gap : ∃ gap : ℝ, 0 < gap ∧
    ∀ {limit radius : ℝ} {key : Source} {beta : ℝ}, Selection limit radius key beta →
      0 < key.1 → gap / √(key.1 : ℝ) ≤ 1 - beta := by
  obtain ⟨gap, positive, estimate⟩ := siegel_zero_bound (1 / 2) (by norm_num)
  refine ⟨gap, positive, ?_⟩
  intro limit radius key beta picked high
  rcases picked.choice with empty | marked
  · exact (high.ne' empty.1).elim
  obtain ⟨inst, large, _, _, real, nonprincipal, _, _, _, zero⟩ := marked
  have upper := estimate large real nonprincipal beta zero
  rw [rpow_neg (Nat.cast_nonneg _), ← sqrt_eq_rpow, ← div_eq_mul_inv] at upper
  linarith only [upper]

theorem choose : ∃ radius : ℝ, 0 < radius ∧ radius ≤ 1 / 4 ∧
    ∀ limit : ℝ, 2 ≤ limit → ∃ key : Source, ∃ beta : ℝ, Selection limit radius key beta := by
  obtain ⟨wide, widePos, region⟩ := zeroFreeRegion
  obtain ⟨width, _, widthPos, _, page⟩ := page_theorem
  let radius := min wide (min width (1 / 4))
  have positive : 0 < radius := lt_min widePos (lt_min widthPos (by norm_num))
  have smaller : radius ≤ wide := min_le_left ..
  have fits : radius ≤ width := (min_le_right ..).trans (min_le_left ..)
  have small : radius ≤ 1 / 4 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨radius, positive, small, ?_⟩
  intro limit large
  obtain ⟨uniqueKey, onlyKey⟩ := page limit large
  have same {key : Source} {beta : ℝ} (marked : Marked limit radius key beta) :
      key = uniqueKey := by
    have inside := marked.page_interval large positive fits
    obtain ⟨inst, low, bound, primitive, real, nonprincipal, _, _, _, zero⟩ := marked
    by_contra different
    exact (onlyKey low bound primitive real nonprincipal different).1 beta inside zero
  by_cases present : ∃ key : Source, ∃ beta : ℝ, Marked limit radius key beta
  · obtain ⟨key, beta, marked⟩ := present
    refine ⟨key, beta, Or.inr marked, ?_⟩
    intro modulus inst bounded chi nonprincipal point inside zero
    obtain ⟨other, real, simple⟩ := descend large positive small smaller region bounded
      nonprincipal inside zero
    have equal : source chi = key := (same other).trans (same marked).symm
    rw [equal] at other
    have exactBeta := marked.unique other positive smaller region
    exact ⟨equal, real.trans (congrArg Complex.ofReal exactBeta), simple⟩
  · refine ⟨⟨0, 1⟩, 0, Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro modulus inst bounded chi nonprincipal point inside zero
    exact (present ⟨_, _, (descend large positive small smaller region bounded
      nonprincipal inside zero).1⟩).elim

end Jacobsthal.Page
