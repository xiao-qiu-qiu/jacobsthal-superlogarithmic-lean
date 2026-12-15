import JacobsthalIntersection
import JacobsthalRadical

open Finset

namespace Jacobsthal.Rectangle

theorem two_classes (part : Finset ℕ) (candidate : ℕ → ℕ)
    (valid : ∀ prime ∈ part, Nat.Prime prime) :
    ∃ entries : Finset ℕ, entries.card ≤ 2 ^ part.card ∧
      ∀ number : ℕ, (∀ prime ∈ part, prime ∣ number ∨ number ≡ candidate prime [MOD prime]) →
        ∃ entry ∈ entries, number ≡ entry [MOD ∏ prime ∈ part, prime] := by
  have coprime : ∀ first ∈ part, ∀ second ∈ part, first ≠ second → first.Coprime second :=
    fun first left second right => (Nat.coprime_primes (valid first left) (valid second right)).mpr
  have pairwise : part.toList.Pairwise Nat.Coprime :=
    part.nodup_toList.pairwise_of_forall_ne (by simpa only [mem_toList] using coprime)
  let labels (zeros : Finset ℕ) (prime : ℕ) := if prime ∈ zeros then 0 else candidate prime
  let solve (zeros : Finset ℕ) := Nat.chineseRemainderOfFinset (labels zeros) id part
    (fun prime listed => (valid prime listed).ne_zero) coprime
  let representative (zeros : Finset ℕ) := (solve zeros).val
  refine ⟨part.powerset.image representative, card_image_le.trans_eq (card_powerset part), ?_⟩
  intro number hits
  let zeros := part.filter fun prime => prime ∣ number
  have included : zeros ∈ part.powerset := mem_powerset.mpr (filter_subset _ _)
  refine ⟨representative zeros, mem_image_of_mem representative included, ?_⟩
  have combined := Nat.modEq_list_map_prod_iff (a := number) (b := representative zeros)
    (s := id) pairwise
  rw [prod_map_toList] at combined
  simp only [mem_toList, id_eq] at combined
  apply combined.mpr
  intro prime listed
  have localHit : number ≡ labels zeros prime [MOD prime] := by
    by_cases divides : prime ∣ number
    · simp only [labels, ite_eq_left (show prime ∈ zeros from mem_filter.mpr ⟨listed, divides⟩)]
      exact (Nat.modEq_zero_iff_dvd).mpr divides
    · have absent : prime ∉ zeros := fun present => divides (mem_filter.mp present).2
      simp only [labels, ite_eq_right absent]
      exact (hits prime listed).resolve_left divides
  exact localHit.trans ((solve zeros).property prime listed).symm

theorem part_divisors (part : Finset ℕ) (valid : ∀ prime ∈ part, Nat.Prime prime) :
    (∏ prime ∈ part, prime).divisors.card ≤ 2 ^ part.card := by
  obtain ⟨nonzero, factors⟩ := prime_set_product valid
  have square := Nat.squarefree_prod_primeFactors (∏ prime ∈ part, prime)
  rw [factors] at square
  let product (subset : Finset ℕ) := ∏ prime ∈ subset, prime
  have included : (∏ prime ∈ part, prime).divisors ⊆ part.powerset.image product := by
    intro divisor member
    have divides := (Nat.mem_divisors.mp member).1
    have support : divisor.primeFactors ⊆ part := factors ▸ Nat.primeFactors_mono divides nonzero
    exact mem_image.mpr ⟨divisor.primeFactors, mem_powerset.mpr support,
      Nat.prod_primeFactors_of_squarefree (square.squarefree_of_dvd divides)⟩
  exact (card_le_card included).trans (card_image_le.trans_eq (card_powerset part))

end Jacobsthal.Rectangle
