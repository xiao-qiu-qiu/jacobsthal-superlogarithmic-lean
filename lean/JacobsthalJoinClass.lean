import JacobsthalFiberCRT
import JacobsthalBlockModel

open Finset
open scoped Classical

namespace Jacobsthal.Page.FiberPrime

variable {data : EndData} {width value prime number : ℕ} {residue : ℕ → ℕ}
    {side : Bool} {part : Finset ℕ}

theorem join (test : FiberPrime data residue prime) (side : Bool)
    (reduced : Nat.Coprime data.denominator data.numerator.natAbs)
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value) :
    ∃ number : ℕ, Nat.Coprime number (intersectionMod data part * prime) ∧
      number ≡ representative data residue side value part [MOD intersectionMod data part] ∧
      (number : ZMod prime) = extraClass data residue side value prime := by
  let valid : NeZero prime := ⟨test.isPrime.ne_zero⟩
  obtain ⟨entry, first, second⟩ := Nat.chineseRemainder (test.coprime inside)
    (representative data residue side value part) (extraClass data residue side value prime).val
  have last : (entry : ZMod prime) = extraClass data residue side value prime :=
    (ZMod.natCast_eq_natCast_iff .. |>.mpr second).trans (ZMod.natCast_zmod_val _)
  refine ⟨entry, Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩, first, last⟩
  · rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff ..).mpr first,
      representative_hit side test.positive inside]
    exact intersection_unit side test.positive reduced member inside
  · rw [← ZMod.isUnit_iff_coprime, last]
    exact test.unit side member

theorem lift_symbol (test : FiberPrime data residue prime) (family : Family)
    (divides : (family.key width).1 ∣ 2 * data.denominator)
    (first : number ≡ representative data residue side value part [MOD intersectionMod data part]) :
    family.symbol width (intersectionMod data part * prime) number =
      family.symbol width (intersectionMod data part) (representative data residue side value part) := by
  have two : Nat.Coprime 2 prime := (test.isPrime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by norm_num) test.odd)).symm
  have coprime := Nat.Coprime.coprime_dvd_left divides
    (Nat.coprime_mul_iff_left.mpr ⟨two, test.denominator_coprime⟩)
  have criterion : (family.key width).1 ∣ intersectionMod data part * prime ↔
      (family.key width).1 ∣ intersectionMod data part :=
    ⟨coprime.dvd_of_dvd_mul_right, fun hit => dvd_mul_of_dvd_left hit _⟩
  unfold Family.symbol
  simp only [criterion]
  split
  · rename_i hit
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr (first.of_dvd hit)]
  · rfl

theorem lift_main (test : FiberPrime data residue prime) (family : Family)
    (divides : (family.key width).1 ∣ 2 * data.denominator)
    (inside : part ⊆ active data width residue value)
    (first : number ≡ representative data residue side value part [MOD intersectionMod data part])
    (endpoint : ℝ) :
    (prime.totient : ℝ) * family.mainTerm width (intersectionMod data part * prime) number endpoint =
      family.mainTerm width (intersectionMod data part)
        (representative data residue side value part) endpoint := by
  have nonzero : (prime.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr test.isPrime.pos).ne'
  rw [Family.mainTerm, Family.mainTerm, test.lift_symbol family divides first,
    Nat.totient_mul (test.coprime inside), Nat.cast_mul, ← div_div, mul_div_cancel₀ _ nonzero]

end Jacobsthal.Page.FiberPrime
