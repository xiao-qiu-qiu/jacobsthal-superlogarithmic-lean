import JacobsthalRoughEdges
import JacobsthalRoughCongruence
import JacobsthalSieveCompare
import JacobsthalRoughWeight

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

def roughZone (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool) (value : ℕ) :=
  (Ioc (roughLower data width side value) (roughUpper data width side value)).filter fun tail : ℕ =>
    (value : ℤ) * tail ≡ oriented side (data.signedValue (base data residue).val)
      [ZMOD data.denominator]

def siftedTails (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool) (value : ℕ) :=
  Bonferroni.clear (roughZone data width residue side value)
    (roughBad data residue side value) (Nat.primesLE data.low)

def joint (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool) (value : ℕ)
    (part : Finset ℕ) :=
  Bonferroni.meet (roughZone data width residue side value) (roughBad data residue side value) part

variable {data : EndData} {width value tail other : ℕ} {residue : ℕ → ℕ} {side : Bool}
    {part : Finset ℕ}

theorem mem_siftedTails (positive : 0 < data.denominator) (pos : 0 < value) :
    tail ∈ siftedTails data width residue side value ↔
      exp (90 / 100 * log width) < (tail : ℝ) ∧
      (∃ point : ℕ, point < width ∧ data.signedValue point = oriented side ((value : ℤ) * tail)) ∧
      ∀ prime ∈ Nat.primesLE data.low, ¬roughBad data residue side value prime tail := by
  rw [siftedTails, Bonferroni.clear, mem_filter, roughZone, mem_filter, rough_edge_iff positive pos,
    ← point_iff (residue := residue) positive pos]
  simp only [and_assoc]

theorem joint_inside :
    joint data width residue side value part ⊆
      Ioc (roughLower data width side value) (roughUpper data width side value) :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem joint_stable (member : tail ∈ joint data width residue side value part)
    (within : other ∈ Ioc (roughLower data width side value) (roughUpper data width side value))
    (same : tail ≡ other [MOD 2 * data.denominator * ∏ prime ∈ part, prime]) :
    other ∈ joint data width residue side value part := by
  have baseDiv : data.denominator ∣ 2 * data.denominator * ∏ prime ∈ part, prime :=
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨zone, bad⟩ := mem_filter.mp member
  have first := (Int.natCast_modEq_iff.mpr (same.of_dvd baseDiv).symm).mul_left (value : ℤ)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨within, first.trans (mem_filter.mp zone).2⟩, ?_⟩
  intro prime listed
  exact roughBad_transfer (same.of_dvd (Nat.mul_dvd_mul (dvd_mul_left _ _)
    (dvd_prod_of_mem (fun entry => entry) listed))) (bad prime listed)

theorem joint_support (member : value ∈ (law data width residue).samples)
    (listed : tail ∈ joint data width residue side value part)
    (subset : part ⊆ Nat.primesLE data.low) (prime : ℕ) (belongs : prime ∈ part) :
    prime ∣ tail ∨ tail ≡ (extraClass data residue side value prime).val [MOD prime] :=
  roughBad_class (Nat.prime_of_mem_primesLE (subset belongs)) member
    ((mem_filter.mp listed).2 prime belongs)

theorem joint_cap (large : 1 ≤ log width) (shape : data.Parameters width) (pos : 0 < value) :
    joint data width residue side value part ⊆ Ioc 0 ⌊cap width / value⌋₊ := by
  intro number listed
  obtain ⟨above, plate⟩ := (rough_edge_iff shape.denominator_pos pos).mp (joint_inside listed)
  exact mem_Ioc.mpr ⟨Nat.cast_pos.mp ((exp_pos _).trans above),
    Nat.le_floor (rough_tail_cap large shape pos plate)⟩

end Jacobsthal.Page
