import JacobsthalFourier

open Finset Jacobsthal.Completion Jacobsthal.Fourier

noncomputable section

namespace Jacobsthal.Rectangle

variable {prime : ℕ} [Fact prime.Prime]

def tail (start step : ZMod prime) (length : ℕ) : Finset (ZMod prime) :=
  progression start step (length % prime)

theorem tail_card (start : ZMod prime) {step : ZMod prime} (nonzero : step ≠ 0) (length : ℕ) :
    (tail start step length).card = length % prime :=
  progression_card start nonzero (Nat.mod_lt _ (Fact.out : prime.Prime).pos).le

theorem tail_shape (start : ZMod prime) {step : ZMod prime} (nonzero : step ≠ 0) (length : ℕ) :
    IsProgression (tail start step length) :=
  ⟨start, step, length % prime, nonzero, (Nat.mod_lt _ (Fact.out : prime.Prime).pos).le, rfl⟩

theorem full (start : ZMod prime) {step : ZMod prime} (nonzero : step ≠ 0) :
    progression start step prime = univ := by
  apply eq_univ_of_card
  rw [progression_card start nonzero le_rfl, ZMod.card]

theorem sum_periods (start : ZMod prime) {step : ZMod prime} (nonzero : step ≠ 0)
    (length : ℕ) (weight : ZMod prime → ℕ) :
    (∑ index ∈ range length, weight (start + (index : ZMod prime) * step)) =
      length / prime * (∑ point, weight point) + ∑ point ∈ tail start step length, weight point := by
  have periods (count : ℕ) :
      (∑ index ∈ range (prime * count), weight (start + (index : ZMod prime) * step)) =
        count * ∑ point, weight point := by
    induction count with
    | zero => simp
    | succ count previous =>
      rw [Nat.mul_succ, sum_range_add, previous, Nat.succ_mul]
      congr 1
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rw [← full start nonzero, progression, sum_image (injective_progression start nonzero le_rfl)]
  conv_lhs =>
    arg 1
    rw [← Nat.div_add_mod length prime]
  rw [sum_range_add, periods, tail, progression,
    sum_image (injective_progression start nonzero (Nat.mod_lt _ (Fact.out : prime.Prime).pos).le)]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

def row (residue start step : ZMod prime) (length : ℕ) (point : ZMod prime) : ℕ :=
  ∑ index ∈ range length, if point * (start + (index : ZMod prime) * step) = residue then 1 else 0

theorem row_unit (residue start : ZMod prime) {step : ZMod prime} (nonzero : step ≠ 0)
    (length : ℕ) (unit : (ZMod prime)ˣ) :
    row residue start step length unit.val = length / prime +
      (if residue / unit.val ∈ tail start step length then 1 else 0) := by
  have equation (point : ZMod prime) : unit.val * point = residue ↔ point = residue / unit.val := by
    rw [eq_div_iff unit.ne_zero, mul_comm]
  unfold row
  simp_rw [equation]
  rw [sum_periods start nonzero length (fun point => if point = residue / unit.val then 1 else 0)]
  simp only [sum_ite_eq', mem_univ, ite_true, mul_one]

theorem block_count {residue step : ZMod prime} (target : residue ≠ 0) (nonzero : step ≠ 0)
    (start : ZMod prime) (length : ℕ) (horizontal : Finset (ZMod prime)) :
    (∑ point ∈ horizontal, row residue start step length point) =
      periodicHits residue horizontal (tail start step length) (length / prime) := by
  have atZero : row residue start step length 0 = 0 := by simp [row, target.symm]
  have erased : (∑ point ∈ horizontal.erase 0, row residue start step length point) =
      ∑ point ∈ horizontal, row residue start step length point := by
    refine sum_subset (erase_subset _ _) fun point listed outside => ?_
    have zero : point = 0 := by_contra fun different => outside (mem_erase.mpr ⟨different, listed⟩)
    exact zero ▸ atZero
  rw [← erased]
  unfold periodicHits
  rw [← sum_filter]
  symm
  refine sum_bij (fun unit _ => unit.val) ?_ ?_ ?_ ?_
  · exact fun unit member => mem_erase.mpr ⟨unit.ne_zero, (mem_filter.mp member).2⟩
  · exact fun _ _ _ _ equality => Units.ext equality
  · intro point member
    obtain ⟨pointNZ, listed⟩ := mem_erase.mp member
    exact ⟨Units.mk0 point pointNZ, mem_filter.mpr ⟨mem_univ _, listed⟩, rfl⟩
  · exact fun unit _ => (row_unit residue start nonzero length unit).symm

def tally (residue first second step : ZMod prime) (width height : ℕ) : ℕ :=
  ∑ index ∈ range width, row residue second step height (first + (index : ZMod prime) * step)

theorem tally_eq {residue step : ZMod prime} (target : residue ≠ 0) (nonzero : step ≠ 0)
    (first second : ZMod prime) (width height : ℕ) :
    tally residue first second step width height =
      width / prime * periodicHits residue univ (tail second step height) (height / prime) +
      periodicHits residue (tail first step width) (tail second step height) (height / prime) := by
  rw [tally, sum_periods first nonzero width (row residue second step height),
    block_count target nonzero, block_count target nonzero]

def zeroCount (first step : ZMod prime) (width : ℕ) : ℕ :=
  ((range width).filter fun index : ℕ => first + (index : ZMod prime) * step = 0).card

theorem zero_count_eq (first : ZMod prime) {step : ZMod prime} (nonzero : step ≠ 0) (width : ℕ) :
    zeroCount first step width =
      width / prime + if 0 ∈ tail first step width then 1 else 0 := by
  rw [zeroCount, card_filter, sum_periods first nonzero width (fun point => if point = 0 then 1 else 0)]
  simp only [sum_ite_eq', mem_univ, ite_true, mul_one]

def cost (modulus : ℕ) : ℝ := 8 * (modulus : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log modulus) ^ 2

theorem length_split (modulus length : ℕ) :
    (↑(length / modulus) : ℝ) * modulus + ↑(length % modulus) = length := by
  exact_mod_cast (show length / modulus * modulus + length % modulus = length by
    rw [Nat.mul_comm, Nat.div_add_mod])

theorem periodic_estimate {residue step : ZMod prime} (target : residue ≠ 0) (nonzero : step ≠ 0)
    (second : ZMod prime) (height : ℕ) {horizontal : Finset (ZMod prime)}
    (shape : IsProgression horizontal) :
    |(periodicHits residue horizontal (tail second step height) (height / prime) : ℝ) -
      (horizontal.card : ℝ) * height / prime| ≤
      cost prime + (if 0 ∈ horizontal then (↑(height / prime) : ℝ) else 0) := by
  have bound := periodic_bound target horizontal (tail second step height) (height / prime)
  rw [tail_card second nonzero, length_split] at bound
  refine bound.trans (add_le_add ?_ le_rfl)
  have logarithm : 0 ≤ Real.log (prime : ℝ) := Real.log_nonneg
    (by exact_mod_cast (Fact.out : prime.Prime).pos)
  have positive : 0 ≤ oneNorm (indicator (tail second step height)) := sum_nonneg fun _ _ => norm_nonneg _
  unfold cost
  refine (mul_le_mul (mul_le_mul_of_nonneg_left shape.bound (by positivity))
    (tail_shape second nonzero height).bound positive (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem tally_bound {residue step : ZMod prime} (target : residue ≠ 0) (nonzero : step ≠ 0)
    (first second : ZMod prime) (width height : ℕ) :
    |(tally residue first second step width height : ℝ) - (width : ℝ) * height / prime| ≤
      (↑(width / prime) + 1 : ℝ) * cost prime + (zeroCount first step width : ℝ) * ↑(height / prime) := by
  have univShape : IsProgression (univ : Finset (ZMod prime)) :=
    ⟨first, step, prime, nonzero, le_rfl, (full first nonzero).symm⟩
  have complete := periodic_estimate target nonzero second height univShape
  rw [card_univ, ZMod.card, ite_eq_left (mem_univ _)] at complete
  have remainder := periodic_estimate target nonzero second height (tail_shape first nonzero width)
  rw [tail_card first nonzero] at remainder
  let vertical := tail second step height
  let horizontal := tail first step width
  let completeError := (periodicHits residue univ vertical (height / prime) : ℝ) - (prime : ℝ) * height / prime
  let tailError := (periodicHits residue horizontal vertical (height / prime) : ℝ) -
    (↑(width % prime) : ℝ) * height / prime
  have splitError : (tally residue first second step width height : ℝ) - (width : ℝ) * height / prime =
      (↑(width / prime) : ℝ) * completeError + tailError := by
    rw [tally_eq target nonzero, Nat.cast_add, Nat.cast_mul]
    dsimp [completeError, tailError, vertical, horizontal]
    linear_combination -(height : ℝ) / prime * (length_split prime width).symm
  rw [splitError]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, Nat.abs_cast]
  refine (add_le_add (mul_le_mul_of_nonneg_left complete (Nat.cast_nonneg _)) remainder).trans ?_
  rw [zero_count_eq first nonzero, Nat.cast_add]
  split <;> norm_num <;> exact le_of_eq (by ring)

def matchingPairs (modulus first second step residue width height : ℕ) : Finset (ℕ × ℕ) :=
  (range width ×ˢ range height).filter fun pair =>
    (first + pair.1 * step) * (second + pair.2 * step) ≡ residue [MOD modulus]

theorem matches_card (modulus : ℕ) [Fact modulus.Prime] (first second step residue width height : ℕ) :
    (matchingPairs modulus first second step residue width height).card =
      tally (residue : ZMod modulus) first second step width height := by
  rw [matchingPairs, card_filter, sum_product, tally]
  simp only [row, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_add]

theorem zero_count_bound {first step width span : ℕ} (stride : ¬prime ∣ step)
    (inside : ∀ index < width, 0 < first + index * step ∧ first + index * step ≤ span) :
    zeroCount (first : ZMod prime) step width ≤ span / prime := by
  have stepPositive : 0 < step := Nat.pos_of_ne_zero fun zero => stride (by simp [zero])
  let zeros := (range width).filter fun index : ℕ =>
    (first : ZMod prime) + (index : ZMod prime) * step = 0
  have divides (index : ℕ) (member : index ∈ zeros) : prime ∣ first + index * step := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul]
    exact (mem_filter.mp member).2
  have estimate : zeros.card ≤ (Icc 1 (span / prime)).card := by
    refine card_le_card_of_injOn (fun index => (first + index * step) / prime) ?_ ?_
    · intro index member
      obtain ⟨positive, bounded⟩ := inside index (mem_range.mp (mem_filter.mp member).1)
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd positive (divides index member))
        (Fact.out : prime.Prime).pos, Nat.div_le_div_right bounded⟩
    · intro left leftMem right rightMem equal
      have products := congrArg (· * prime) equal
      dsimp only at products
      rw [Nat.div_mul_cancel (divides left leftMem), Nat.div_mul_cancel (divides right rightMem)] at products
      exact Nat.eq_of_mul_eq_mul_right stepPositive (Nat.add_left_cancel products)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel, zeros, zeroCount] using estimate

theorem integer_rectangle {first step residue width span : ℕ} (second height : ℕ)
    (target : ¬prime ∣ residue) (stride : ¬prime ∣ step)
    (inside : ∀ index < width, 0 < first + index * step ∧ first + index * step ≤ span) :
    |((matchingPairs prime first second step residue width height).card : ℝ) - (width : ℝ) * height / prime| ≤
      ((width : ℝ) / prime + 1) * (8 * (prime : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log prime) ^ 2) +
      ((span : ℝ) / prime) * ((height : ℝ) / prime) := by
  have residueNZ := (ZMod.natCast_eq_zero_iff residue prime).not.mpr target
  have stepNZ := (ZMod.natCast_eq_zero_iff step prime).not.mpr stride
  rw [matches_card]
  refine (tally_bound residueNZ stepNZ first second width height).trans (add_le_add ?_ ?_)
  · unfold cost
    exact mul_le_mul_of_nonneg_right (add_le_add Nat.cast_div_le le_rfl) (by positivity)
  · have zeros : (zeroCount (first : ZMod prime) step width : ℝ) ≤ (↑(span / prime) : ℝ) := by
      exact_mod_cast zero_count_bound stride inside
    exact mul_le_mul (zeros.trans Nat.cast_div_le) Nat.cast_div_le (by positivity) (by positivity)

end Jacobsthal.Rectangle
