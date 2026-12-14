import JacobsthalComplete
import JacobsthalSavings
import JacobsthalIntervals

open Filter Real
open scoped Topology

namespace Jacobsthal

theorem h2 : Target := target_of_total (fun family => family.total_input)

theorem superlog (power : ℝ) :
    Tendsto (fun budget : ℕ ↦ (jacobsthal budget : ℝ) * (log budget) ^ power / (budget : ℝ) ^ 2)
      atTop (𝓝 0) :=
  h2.superlog power

theorem interval_saving : ∃ rate constant : ℝ, 0 < rate ∧ 0 < constant ∧
    ∀ᶠ budget : ℕ in atTop, ∀ modulus : ℕ, modulus ≠ 0 → modulus.primeFactors.card ≤ budget →
      ∀ start : ℤ, ∃ point : ℕ,
        (point : ℝ) < constant * ((budget : ℝ) ^ 2 * exp (-rate * log (log budget) ^ 2)) ∧
          Int.gcd (start + point) modulus = 1 := by
  obtain ⟨rate, constant, positive, factor, bound⟩ := h2
  refine ⟨rate, constant, positive, factor, ?_⟩
  filter_upwards [bound] with budget estimate modulus nonzero size start
  obtain ⟨point, small, coprime⟩ :=
    (everyInterval_iff nonzero).mpr (jacobsthal_spec budget modulus nonzero size) start
  exact ⟨point, (Nat.cast_lt.mpr small).trans_le estimate, coprime⟩

end Jacobsthal
