import JacobsthalRoughZone

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

def roughBlock (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (profile : Character.Profile)
    (side : Bool) (value : ℕ) :=
  (range width).filter fun point =>
    RoughAt data width residue profile value point ∧ decide (0 < data.signedValue point) = side

variable {data : EndData} {width value tail point : ℕ} {residue : ℕ → ℕ}
    {profile : Character.Profile} {side : Bool}

private theorem rough_signed_split (pos : 0 < value) (high : 0 < tail) :
    ((data.signedValue point).natAbs = value * tail ∧ decide (0 < data.signedValue point) = side) ↔
      data.signedValue point = oriented side ((value : ℤ) * tail) := by
  have product := Nat.mul_pos pos high
  rw [← Int.natCast_mul]
  cases side <;> simp only [oriented, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    decide_eq_false_iff_not] <;> omega

theorem roughBlock_identity (member : value ∈ (law data width residue).samples)
    (listed : point ∈ roughBlock data width residue profile side value) :
    data.signedValue point = oriented side ((value : ℤ) * tailAt data value point) := by
  obtain ⟨_, hit, sign⟩ := mem_filter.mp listed
  have high : 0 < tailAt data value point := Nat.cast_pos.mp ((exp_pos _).trans hit.2.2.2.1)
  exact (rough_signed_split (Nat.pos_of_ne_zero (mem_filter.mp member).2.1) high).mp
    ⟨hit.2.2.1, sign⟩

theorem roughBlock_sum (positive : 0 < data.denominator)
    (member : value ∈ (law data width residue).samples)
    (selected : profile.coefficient side value = 1) (weight : ℕ → ℝ) :
    (∑ point ∈ roughBlock data width residue profile side value, weight (tailAt data value point)) =
      ∑ tail ∈ siftedTails data width residue side value, weight tail := by
  have pos := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
  refine sum_bij (fun point _ => tailAt data value point) ?_ ?_ ?_ ?_
  · intro point listed
    have identity := roughBlock_identity member listed
    obtain ⟨inside, hit, _⟩ := mem_filter.mp listed
    refine (mem_siftedTails positive pos).mpr
      ⟨hit.2.2.2.1, ⟨point, mem_range.mp inside, identity⟩, ?_⟩
    intro prime included bad
    obtain ⟨small, primality⟩ := Nat.mem_primesLE.mp included
    rcases (roughBad_iff positive identity).mp bad with divides | equal
    · exact hit.2.2.2.2 prime primality small divides
    · exact hit.1 prime primality small equal
  · intro left first right second same
    apply signed_injective positive
    change tailAt data value left = tailAt data value right at same
    rw [roughBlock_identity member first, roughBlock_identity member second, same]
  · intro tail listed
    obtain ⟨large, ⟨point, inside, identity⟩, clean⟩ := (mem_siftedTails positive pos).mp listed
    have high : 0 < tail := Nat.cast_pos.mp ((exp_pos _).trans large)
    obtain ⟨absolute, sign⟩ := (rough_signed_split pos high).mpr identity
    have equal : tailAt data value point = tail := by
      rw [tailAt, absolute, Nat.mul_div_cancel_left _ pos]
    have avoids (prime : ℕ) (primality : prime.Prime) (small : prime ≤ data.low) :
        ¬prime ∣ tail ∧ point % prime ≠ residue prime % prime := by
      have clearPrime := clean prime (Nat.mem_primesLE.mpr ⟨small, primality⟩)
      rw [roughBad_iff positive identity] at clearPrime
      exact not_or.mp clearPrime
    refine ⟨point, mem_filter.mpr ⟨mem_range.mpr inside, ?_, sign⟩, equal⟩
    unfold RoughAt
    rw [equal, sign]
    exact ⟨fun prime primality small => (avoids prime primality small).2,
      selected, absolute, large, fun prime primality small => (avoids prime primality small).1⟩
  · intro point _
    rfl

end Jacobsthal.Page
