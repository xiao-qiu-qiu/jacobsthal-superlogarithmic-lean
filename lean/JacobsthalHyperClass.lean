import JacobsthalDivisorWeight
import JacobsthalDivisorSwap
import JacobsthalAxisClass
import JacobsthalStripTotal

open Real Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Rectangle

def classWeight (key : Page.Source) (step entry left right : ℕ) : ℝ :=
  if left * right ≡ entry [MOD step] then (key.2 (left : ZMod key.1)).re else 0

def weightedGap (key : Page.Source) (prime residue step entry amount : ℕ) : ℝ :=
  ∑ number ∈ axis 0 amount step entry,
    Page.divisorWeight key number * delta prime residue number

variable {key : Page.Source} {step prime residue mesh limit : ℕ}

theorem class_stable (divides : key.1 ∣ step) (entry left right first second : ℕ)
    (one : left ≡ first [MOD step]) (two : right ≡ second [MOD step]) :
    classWeight key step entry left right = classWeight key step entry first second := by
  have same : left * right ≡ entry [MOD step] ↔ first * second ≡ entry [MOD step] :=
    ⟨fun hit => (one.mul two).symm.trans hit, fun hit => (one.mul two).trans hit⟩
  simp only [classWeight, same, (ZMod.natCast_eq_natCast_iff ..).mpr (one.of_dvd divides)]

theorem class_le (key : Page.Source) (step entry first second : ℕ) :
    |classWeight key step entry first second| ≤ 1 := by
  unfold classWeight
  split
  · exact (Complex.abs_re_le_norm _).trans (key.2.norm_le_one first)
  · norm_num

theorem gap_expansion (prime residue entry amount : ℕ) (pos : 0 < step)
    (divides : key.1 ∣ step) :
    weightedGap key prime residue step entry amount =
      ∑ first ∈ range step, ∑ second ∈ range step,
        classWeight key step entry first second * hyper prime residue step first second amount := by
  let weight (divisor number : ℕ) :=
    (if number ≡ entry [MOD step] then (key.2 (divisor : ZMod key.1)).re else 0) *
      delta prime residue number
  rw [← partition_hyper prime residue step amount pos (classWeight key step entry)
    (class_stable divides entry)]
  refine Eq.trans ?_ (divisor_swap amount weight)
  rw [weightedGap, axis, sum_filter]
  refine sum_congr rfl fun number _ => ?_
  by_cases hit : number ≡ entry [MOD step]
  · simp only [weight, ite_eq_left hit, Page.divisorWeight, sum_mul]
  · simp only [weight, ite_eq_right hit, zero_mul, sum_const_zero]

def hyperCost (prime amount limit mesh : ℕ) :=
  2 * (stripCost prime amount limit mesh * (1 + log (Nat.sqrt amount)) +
    (limit : ℝ) / prime) + boxCost prime amount limit

theorem gap_bound [Fact prime.Prime] (entry amount : ℕ) (target : ¬prime ∣ residue)
    (stride : ¬prime ∣ step) (divides : key.1 ∣ step) (fine : 0 < mesh)
    (within : Nat.sqrt amount ≤ limit) :
    |weightedGap key prime residue step entry amount| ≤
      (step : ℝ) ^ 2 * hyperCost prime amount limit mesh := by
  have pos : 0 < step := Nat.pos_of_ne_zero fun zero => stride (by simp [zero])
  rw [gap_expansion prime residue entry amount pos divides]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ _first ∈ range step, ∑ _second ∈ range step, hyperCost prime amount limit mesh) ?_ ?_)
  · refine sum_le_sum fun first _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun second _ => ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (class_le ..)).trans
      (hyper_bound first second amount target stride fine within)
  · rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, sq, mul_assoc]

end Jacobsthal.Rectangle
