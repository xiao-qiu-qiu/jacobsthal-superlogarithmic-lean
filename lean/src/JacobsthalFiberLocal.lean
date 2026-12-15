import JacobsthalFiberWeight
import JacobsthalFiberDecay

open Real Finset Filter
open scoped Classical

namespace Jacobsthal.Page

variable (family : Family)

theorem Family.fiber_local :
    ∃ speed constant : ℝ, 0 < speed ∧ 0 < constant ∧ ∀ᶠ width : ℕ in atTop,
      ∀ (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value prime : ℕ),
        data.Parameters width → value ∈ (law data width residue).samples →
        FiberPrime data residue prime → prime ≤ EndData.switchPoint width →
        (family.key width).1 ∣ 2 * data.denominator →
        ∀ part ∈ smallParts (active data width residue value) width,
        |fiberActual data width residue side value prime part -
          family.piece data width residue side value part| ≤
          2 * (constant * remainder speed (cap width)) * prime.totient := by
  obtain ⟨speed, constant, positive, pos, estimate⟩ := family.theta_estimate
  refine ⟨speed, constant, positive, pos, ?_⟩
  filter_upwards [windows, window_region family.speed_pos, fiber_size]
    with width window region size
  intro data residue side value prime shape member test small divides part listed
  have inside := (mem_smallParts.mp listed).1
  obtain ⟨number, coprime, first, last⟩ := test.join side shape.reduced member inside
  have bounded := size data residue value prime shape small part listed
  let valid : NeZero (intersectionMod data part * prime) :=
    ⟨(Nat.mul_pos (intersectionMod_pos test.positive inside) test.isPrime.pos).ne'⟩
  obtain ⟨left, right⟩ := window.edges shape side (Nat.pos_of_ne_zero (mem_filter.mp member).2.1)
  have order := edge_order data width side value
  have lower := estimate window.size region bounded coprime left (order.trans right)
  have upper := estimate window.size region bounded coprime (left.trans order) right
  have price := (abs_sub _ _).trans (add_le_add upper lower)
  rw [← two_mul, sub_sub_sub_comm] at price
  rw [test.actual_eq window member inside first last, family.piece_eq test.positive,
    ← test.lift_main family divides inside first, ← test.lift_main family divides inside first,
    ← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg prime.totient : (0 : ℝ) ≤ _),
    mul_comm _ (prime.totient : ℝ)]
  exact mul_le_mul_of_nonneg_left price (Nat.cast_nonneg _)

theorem Family.fiber_low_error : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value prime : ℕ),
      data.Parameters width → value ∈ (law data width residue).samples →
      FiberPrime data residue prime → prime ≤ EndData.switchPoint width →
      (family.key width).1 ∣ 2 * data.denominator →
      2 * (∑ part ∈ smallParts (active data width residue value) width,
        |fiberActual data width residue side value prime part -
          family.piece data width residue side value part|) ≤ (width : ℝ) * flatError width := by
  obtain ⟨speed, constant, positive, pos, estimate⟩ := family.fiber_local
  filter_upwards [windows, estimate, analytic_fiber_decay positive pos]
    with width window price decay
  intro data residue side value prime shape member test small divides
  have count := (window.count data residue value shape).1
  have nonneg : 0 ≤ constant * remainder speed (cap width) :=
    mul_nonneg pos.le (mul_nonneg ((exp_pos _).le.trans window.size) (exp_pos _).le)
  have bounded : (prime.totient : ℝ) ≤ exp (log width ^ (0.3 : ℝ)) := by
    apply (Nat.le_floor_iff (exp_pos _).le).mp
    rw [EndData.switchPoint, show (0.30 : ℝ) = 0.3 by norm_num] at small
    exact (Nat.totient_le prime).trans small
  refine le_trans ?_ decay
  refine (mul_le_mul_of_nonneg_left (sum_le_sum
    (price data residue side value prime shape member test small divides))
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have product := mul_le_mul count bounded (Nat.cast_nonneg _) (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_right product nonneg]

end Jacobsthal.Page
