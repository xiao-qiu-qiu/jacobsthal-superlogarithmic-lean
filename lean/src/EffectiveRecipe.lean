import EffectiveCenter

namespace Jacobsthal.Effective.Recipe

open Signed.Boundary

def mass (left right : ℚ) := (right - left) / (2 * (left + right))

def suffix (tol : ℚ) : ℕ → ℚ → ℚ
  | 0, _ => 1
  | count + 1, cap =>
    let middle := (1 - tol + cap) / 2
    suffix tol count middle * mass middle cap

def count (lower : ℚ) : ℕ := 2 * ⌈1 / lower⌉₊ + 1

def supply (lower : ℚ) : ℚ := suffix (0.1 / ((count lower : ℚ) + 2.5)) (count lower) 1

def slope : ℚ := 2 * (2000000000 / (supply 0.25 * mass 0.25 0.28))

def interior : ℚ := supply (1 / (4 * slope)) / 200000000

def chance (delta : ℚ) := mass (0.25 + delta / 2) (0.25 + delta) / 2

def trim : ℚ :=
  let share := chance (1 / 64000 / 80)
  min (share / 2) (min (1 / 64000 / 4) (interior * (share / 2) * (1 / 64000 / 2)))

def sync (epsilon : ℚ) : ℚ :=
  min (1 / 2) (min (epsilon / 4)
    (epsilon / 4 * (mass 0.154 0.156 / 200000000 * mass 0.157 0.160)))

def panel : ℚ := 2 / mass 0.27 0.28 / mass 0.361 0.364

def tolerance : ℚ :=
  (0.05 * 0.0000001 / (2 * panel)) * sync trim / 96

def depth : ℕ := ⌈1 / tolerance⌉₊

theorem cast_ceil (value : ℚ) : ⌈(value : ℝ)⌉₊ = ⌈value⌉₊ := by
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by exact_mod_cast Nat.le_ceil value)
  · have high := Nat.le_ceil (value : ℝ)
    exact Nat.ceil_le.mpr (by exact_mod_cast high)

theorem cast_mass (left right : ℚ) :
    (mass left right : ℝ) = slabRate left right := by
  unfold mass slabRate
  push_cast
  rfl

theorem cast_suffix (tol : ℚ) (amount : ℕ) (cap : ℚ) :
    (suffix tol amount cap : ℝ) = suffixRate tol amount cap := by
  induction amount generalizing cap with
  | zero => simp [suffix, suffixRate]
  | succ amount previous =>
    rw [suffix, suffixRate]
    rw [Rat.cast_mul, previous, cast_mass]
    push_cast
    rfl

theorem count_eq (lower : ℚ) : count lower = touchCount lower := by
  rw [count, touchCount, ← cast_ceil (1 / lower)]
  push_cast
  rfl

theorem cast_supply (lower : ℚ) : (supply lower : ℝ) = touchRate lower := by
  rw [supply, cast_suffix, touchRate, touchDenom, count_eq]
  push_cast
  rfl

theorem cast_slope : (slope : ℝ) = touchSlope := by
  unfold slope touchSlope touchFloor
  simp only [Rat.cast_mul, Rat.cast_div, cast_supply, cast_mass, Rat.cast_ofScientific]
  push_cast
  rfl

theorem cast_interior : (interior : ℝ) = interiorRate := by
  rw [interior, Rat.cast_div, cast_supply, interiorRate]
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_mul, cast_slope, Rat.cast_ofNat]

theorem cast_chance (delta : ℚ) : (chance delta : ℝ) = interiorChance delta := by
  rw [chance, Rat.cast_div, cast_mass, interiorChance, rootChance]
  push_cast
  rfl

theorem cast_trim : (trim : ℝ) = trimTolerance := by
  unfold trim trimTolerance
  simp only [Rat.cast_min, Rat.cast_div, Rat.cast_mul, cast_chance, cast_interior,
    Rat.cast_one, Rat.cast_ofNat]

theorem cast_sync (epsilon : ℚ) : (sync epsilon : ℝ) = syncRate epsilon := by
  unfold sync syncRate bridgeRate bridgeLawRate
  simp only [Rat.cast_min, Rat.cast_div, Rat.cast_mul, cast_mass, Rat.cast_ofScientific,
    Rat.cast_one, Rat.cast_ofNat]

theorem cast_panel : (panel : ℝ) = absolutePanel := by
  unfold panel absolutePanel
  simp only [Rat.cast_div, cast_mass, Rat.cast_ofScientific, Rat.cast_ofNat]

theorem cast_tolerance : (tolerance : ℝ) = rootTolerance trimTolerance := by
  unfold tolerance rootTolerance absoluteRoute
  simp only [Rat.cast_div, Rat.cast_mul, cast_panel, cast_sync, cast_trim,
    Rat.cast_ofScientific, Rat.cast_ofNat]

theorem depth_eq : depth = ⌈1 / rootTolerance trimTolerance⌉₊ := by
  rw [depth, ← cast_ceil (1 / tolerance), Rat.cast_div, Rat.cast_one, cast_tolerance]

end Jacobsthal.Effective.Recipe
