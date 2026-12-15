import Mathlib

open Polynomial
open scoped Polynomial.Bivariate

namespace Jacobsthal.Grid

theorem resultant_nonzero {first second : ℝ[X][Y]} (irreducible : Irreducible first)
    (positive : 0 < first.natDegree) (separate : ¬ first ∣ second) :
    Polynomial.resultant first second ≠ 0 := by
  let embedding := algebraMap ℝ[X] (FractionRing ℝ[X])
  have injective : Function.Injective embedding :=
    IsFractionRing.injective ℝ[X] (FractionRing ℝ[X])
  have prim := irreducible.isPrimitive positive.ne'
  have mapped : Irreducible (first.map embedding) :=
    (prim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing ℝ[X])).mp irreducible
  have apart : ¬ first.map embedding ∣ second.map embedding := by
    intro divides
    exact separate ((prim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing ℝ[X])).mpr divides)
  have coprime : IsCoprime (first.map embedding) (second.map embedding) :=
    mapped.coprime_iff_not_dvd.mpr apart
  intro zero
  apply Polynomial.resultant_ne_zero _ _ coprime
  rw [natDegree_map_eq_of_injective injective first, natDegree_map_eq_of_injective injective second,
    resultant_map_map, zero, embedding.map_zero]

end Jacobsthal.Grid
