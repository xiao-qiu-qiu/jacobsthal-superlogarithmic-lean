import EffectiveLayer
import EffectiveEnd

open Filter Real
open scoped Classical

namespace Jacobsthal.Page

private theorem strip.enlarge {limit radius wide : ℝ} {point : ℂ} (large : 2 ≤ limit)
    (order : radius ≤ wide) (inside : strip limit radius point) : strip limit wide point := by
  have high : 1 < (limit + 2) * (|point.im| + 2) := by
    nlinarith only [large, abs_nonneg point.im]
  exact (sub_le_sub_left (div_le_div_of_nonneg_right order (log_pos high).le) 1).trans inside

theorem Selection.narrow {limit wide radius : ℝ} {key : Source} {beta : ℝ}
    (original : Selection limit wide key beta) (large : 2 ≤ limit) (order : radius ≤ wide) :
    ∃ next : Source, ∃ value : ℝ, Selection limit radius next value := by
  by_cases keep : strip limit radius (beta : ℂ)
  · refine ⟨key, beta, ?_, ?_⟩
    case refine_2 =>
      intro modulus inst bound chi nonprincipal point inside zero
      exact original.locate bound nonprincipal (inside.enlarge large order) zero
    rcases original.choice with empty | marked
    · exact Or.inl empty
    obtain ⟨inst, big, bounded, primitive, real, nonprincipal, half, below, _, zero⟩ := marked
    exact Or.inr ⟨inst, big, bounded, primitive, real, nonprincipal, half, below, keep, zero⟩
  · refine ⟨⟨0, 1⟩, 0, Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro modulus inst bound chi nonprincipal point inside zero
    have equal := (original.locate bound nonprincipal (inside.enlarge large order) zero).2.1
    exact (keep (equal ▸ inside)).elim

theorem rational_families : ∀ᶠ index : ℕ in atTop,
    ∃ family : Family, family.radius = speed index := by
  obtain ⟨wide, pos, small, select⟩ := choose
  filter_upwards [speed_limit.eventually_le_const pos] with index low
  have pick (width : ℕ) : ∃ key : Source, ∃ beta : ℝ,
      Selection (limitAt width) (speed index) key beta := by
    have large : 2 ≤ limitAt width := le_max_left _ _
    obtain ⟨_, _, original⟩ := select _ large
    exact original.narrow large low
  choose key beta selected using pick
  exact ⟨⟨speed index, speed_pos index, low.trans small, key, beta, selected⟩, rfl⟩

theorem Selection.same_of_positive {limit radius : ℝ} {key next : Source} {beta other : ℝ}
    (first : Selection limit radius key beta) (second : Selection limit radius next other)
    (positive : 0 < key.1) : key = next ∧ beta = other := by
  rcases first.choice with empty | mark
  · exact (positive.ne' empty.1).elim
  obtain ⟨inst, _, bound, _, _, nonprincipal, _, _, inside, zero⟩ := mark
  have left := first.locate bound nonprincipal inside zero
  have right := second.locate bound nonprincipal inside zero
  exact ⟨left.1.symm.trans right.1, Complex.ofReal_injective right.2.1⟩

namespace Family

theorem profile_unique {first second : Family} (same : first.radius = second.radius)
    (data : EndData) (width : ℕ) (residue : ℕ → ℕ)
    (positive : 0 < (first.key width).1) :
    first.profile data width residue = second.profile data width residue := by
  have pick := first.picked width
  rw [same] at pick
  obtain ⟨key, value⟩ := pick.same_of_positive (second.picked width) positive
  simp only [profile, key, value]
  congr 1
  exact congrArg (fun chosen : Source => fun side value =>
    decide (chosen.2 (argument chosen data residue side value) = 1)) key

theorem LayerAt.transfer {first second : Family} {width : ℕ} (estimate : first.LayerAt width)
    (same : first.radius = second.radius) : second.LayerAt width := by
  intro data residue shape sparse
  have bound := estimate data residue shape sparse
  rw [← profile_unique same data width residue bound.1]
  exact bound

theorem EndAt.transfer {first second : Family} {width : ℕ} (estimate : first.EndAt width)
    (same : first.radius = second.radius) : second.EndAt width := by
  intro data primes residue shape valid rho ratio tail profile present
  have equal : profile = first.profile data width residue :=
    profile_unique same.symm data width residue present
  rw [equal] at present ⊢
  exact estimate data primes residue shape valid rho ratio tail present

theorem uniform_estimates (family : Family) :
    ∃ layer fibers : ℕ, ∀ other : Family, family.radius = other.radius →
      (∀ width ≥ layer, other.LayerAt width) ∧ (∀ width ≥ fibers, other.EndAt width) := by
  obtain ⟨layer, early⟩ := eventually_atTop.mp family.fixed_layer
  obtain ⟨fibers, late⟩ := eventually_atTop.mp family.fixed_end
  exact ⟨layer, fibers, fun _ same => ⟨fun width high => (early width high).transfer same,
    fun width high => (late width high).transfer same⟩⟩

end Family

end Jacobsthal.Page
