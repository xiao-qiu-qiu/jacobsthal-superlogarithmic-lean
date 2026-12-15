import JacobsthalLargeInterval
import JacobsthalTwistSieve
import JacobsthalZeroMass

open Finset Real
open scoped Classical

namespace Jacobsthal.Page

variable {data : EndData} {width value factor : ℕ} {residue : ℕ → ℕ} {side : Bool}

theorem large_injection (params : data.LayerParams width residue (law data width residue))
    (member : value ∈ (law data width residue).samples) (positive : 0 < factor) :
    (largeFactors (siftedTails data width residue side value) width factor).card ≤
      (twistClear data width residue side value factor (bigLeft data width side value factor)
        (bigRight data width side value factor)).card := by
  have denPos := params.geometry.denominator_pos
  have valPos := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
  refine card_le_card_of_injOn (fun number : ℕ => number / factor) ?_ ?_
  · intro number listed
    obtain ⟨sifted, divides, primality, huge⟩ := mem_filter.mp listed
    have zone : number ∈ Ioc (roughLower data width side value) (roughUpper data width side value) :=
      (mem_filter.mp (mem_filter.mp sifted).1).1
    obtain ⟨lower, upper⟩ := big_inside positive zone divides huge
    obtain ⟨_, ⟨point, _, identity⟩, clean⟩ := (mem_siftedTails denPos valPos).mp sifted
    have hits (part : Finset ℕ) (inside : part ⊆ active data width residue value) :
        intersectionMod data part ∣ displacement data residue side value factor (number / factor) ↔
          ∀ prime ∈ part, point % prime = residue prime % prime := by
      rw [displacement_iff denPos member inside, Nat.mul_div_cancel' divides,
        hit_iff params member inside identity]
    have baseDiv := (hits ∅ (empty_subset _)).mpr (by simp)
    rw [intersectionMod, prod_empty, mul_one] at baseDiv
    have nonneg : 0 ≤ bigLeft data width side value factor :=
      (exp_pos _).le.trans (le_max_left _ _)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt nonneg).mpr lower,
      Nat.le_floor upper⟩, primality, baseDiv⟩, ?_⟩
    intro prime included bad
    have single := hits {prime} (singleton_subset_iff.mpr included)
    rw [intersectionMod, prod_singleton] at single
    have equal := single.mp bad prime (mem_singleton_self prime)
    exact clean prime (Nat.mem_primesLE.mpr ⟨active_small params included, active_prime included⟩)
      ((roughBad_iff denPos identity).mpr (Or.inr equal))
  · intro first firstMem second secondMem same
    exact (Nat.mul_div_cancel' (mem_filter.mp firstMem).2.1).symm.trans
      ((congrArg (factor * ·) same).trans (Nat.mul_div_cancel' (mem_filter.mp secondMem).2.1))

theorem sifted_mass_ne (params : data.LayerParams width residue (law data width residue))
    (member : value ∈ (law data width residue).samples)
    (nonempty : (siftedTails data width residue side value).Nonempty) :
    (law data width residue).mass value ≠ 0 := by
  intro zero
  obtain ⟨two, odd⟩ := zero_mass member zero
  obtain ⟨primality, small, free, different⟩ := (params.pool 2).mp two
  obtain ⟨tail, listed⟩ := nonempty
  have denPos := params.geometry.denominator_pos
  have valPos := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
  obtain ⟨_, ⟨point, _, identity⟩, clean⟩ := (mem_siftedTails denPos valPos).mp listed
  have avoids := clean 2 (Nat.mem_primesLE.mpr ⟨small, primality⟩)
  rw [roughBad_iff denPos identity] at avoids
  have distinct : ¬ (data.denominator : ℤ) * point ≡
      (data.denominator : ℤ) * residue 2 [ZMOD (2 : ℕ)] := by
    intro same
    rw [← Int.natCast_mul, ← Int.natCast_mul] at same
    exact avoids (Or.inr (Nat.ModEq.cancel_left_of_coprime
      (primality.coprime_iff_not_dvd.mpr free) (Int.natCast_modEq_iff.mp same)))
  have aligned : data.numerator ≡ (data.denominator : ℤ) * point [ZMOD (2 : ℕ)] := by
    unfold Int.ModEq at different distinct ⊢
    omega
  have divides : 2 ∣ (data.signedValue point).natAbs :=
    Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp aligned)
  have absolute : (data.signedValue point).natAbs = value * tail := by
    rw [identity]
    cases side <;> simp [oriented, Int.natAbs_mul]
  rw [absolute] at divides
  exact avoids (Or.inl ((primality.dvd_mul.mp divides).resolve_left odd))

end Jacobsthal.Page
