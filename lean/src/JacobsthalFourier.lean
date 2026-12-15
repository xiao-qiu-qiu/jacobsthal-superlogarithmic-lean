import JacobsthalCompletion

open Finset Jacobsthal.Completion

noncomputable section

namespace Jacobsthal.Fourier

variable {prime : ℕ} [Fact prime.Prime]

def progression (start step : ZMod prime) (count : ℕ) : Finset (ZMod prime) :=
  (range count).image fun index : ℕ => start + (index : ZMod prime) * step

theorem injective_progression (start : ZMod prime) {step : ZMod prime} {count : ℕ}
    (nonzero : step ≠ 0) (short : count ≤ prime) :
    Set.InjOn (fun index : ℕ => start + (index : ZMod prime) * step) ↑(range count) := by
  intro first firstMember second secondMember equal
  have same : (first : ZMod prime) = second := mul_right_cancel₀ nonzero (add_left_cancel equal)
  have values := congrArg ZMod.val same
  rwa [ZMod.val_natCast_of_lt ((mem_range.mp firstMember).trans_le short),
    ZMod.val_natCast_of_lt ((mem_range.mp secondMember).trans_le short)] at values

theorem progression_card (start : ZMod prime) {step : ZMod prime} {count : ℕ}
    (nonzero : step ≠ 0) (short : count ≤ prime) :
    (progression start step count).card = count := by
  rw [progression, card_image_of_injOn (injective_progression start nonzero short), card_range]

theorem coefficient_indicator (points : Finset (ZMod prime)) (frequency : ZMod prime) :
    coefficient (indicator points) frequency =
      (∑ point ∈ points, ZMod.stdAddChar (-(point * frequency))) / (prime : ℂ) := by
  simp only [coefficient, ZMod.dft_apply, smul_eq_mul, indicator, mul_ite, mul_one, mul_zero,
    sum_ite_mem_eq]

def geometric (count : ℕ) (shift : ZMod prime) : ℂ :=
  ∑ index ∈ range count, ZMod.stdAddChar shift ^ index

theorem coefficient_formula (start : ZMod prime) {step : ZMod prime} {count : ℕ}
    (nonzero : step ≠ 0) (short : count ≤ prime) (frequency : ZMod prime) :
    ‖coefficient (indicator (progression start step count)) frequency‖ =
      ‖geometric count (-step * frequency)‖ / (prime : ℝ) := by
  rw [coefficient_indicator, progression, sum_image (injective_progression start nonzero short)]
  have phase (index : ℕ) :
      ZMod.stdAddChar (-((start + (index : ZMod prime) * step) * frequency)) =
        ZMod.stdAddChar (-(start * frequency)) * ZMod.stdAddChar (-step * frequency) ^ index := by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
    congr 1
    ring
  simp_rw [phase]
  rw [← mul_sum, norm_div, norm_mul, AddChar.norm_apply, one_mul, Complex.norm_natCast, geometric]

theorem chord_bound (shift : ZMod prime) (near : 2 * shift.val ≤ prime) :
    4 * (shift.val : ℝ) / prime ≤ ‖ZMod.stdAddChar shift - 1‖ := by
  have primePositive : (0 : ℝ) < prime := by exact_mod_cast (Fact.out : prime.Prime).pos
  have piPositive := Real.pi_pos
  let angle := Real.pi * (shift.val : ℝ) / prime
  have rewriteCharacter : ZMod.stdAddChar shift = Complex.exp (Complex.I * ((2 * angle : ℝ) : ℂ)) := by
    have evaluated := ZMod.stdAddChar_coe (N := prime) (shift.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at evaluated
    rw [evaluated]
    congr 1
    unfold angle
    push_cast
    ring
  have nonnegative : 0 ≤ angle := by unfold angle; positivity
  have nearReal : 2 * (shift.val : ℝ) ≤ prime := by exact_mod_cast near
  have half : angle ≤ Real.pi / 2 := by
    apply (div_le_iff₀ primePositive).mpr
    nlinarith [mul_le_mul_of_nonneg_left nearReal piPositive.le]
  rw [rewriteCharacter, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.norm_eq_abs]
  calc
    _ = 2 * (2 / Real.pi * angle) := by unfold angle; field_simp; ring
    _ ≤ 2 * Real.sin angle := by gcongr; exact Real.mul_le_sin nonnegative half
    _ ≤ _ := le_abs_self _

def reciprocal (shift : ZMod prime) : ℝ := 1 / ((shift.val : ℝ) + 1)

theorem geometric_near (count : ℕ) (shift : ZMod prime) (nonzero : shift ≠ 0)
    (near : 2 * shift.val ≤ prime) :
    ‖geometric count shift‖ / (prime : ℝ) ≤ reciprocal shift := by
  have primePositive : (0 : ℝ) < prime := by exact_mod_cast (Fact.out : prime.Prime).pos
  have lower : (1 : ℝ) ≤ shift.val := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero shift).mpr nonzero)
  have bound : ‖geometric count shift‖ * ‖ZMod.stdAddChar shift - 1‖ ≤ 2 := by
    rw [← norm_mul, geometric, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, AddChar.norm_apply, one_pow, norm_one]
    norm_num
  have combined := (mul_le_mul_of_nonneg_left (chord_bound shift near) (norm_nonneg _)).trans bound
  rw [← mul_div_assoc, div_le_iff₀ primePositive] at combined
  rw [reciprocal, div_le_div_iff₀ primePositive (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left lower (norm_nonneg (geometric count shift))]

theorem geometric_neg (count : ℕ) (shift : ZMod prime) :
    ‖geometric count (-shift)‖ = ‖geometric count shift‖ := by
  simp only [geometric, AddChar.map_neg_eq_conj, ← map_pow, ← map_sum, Complex.norm_conj]

theorem geometric_bound {count : ℕ} (short : count ≤ prime) (shift : ZMod prime) :
    ‖geometric count shift‖ / (prime : ℝ) ≤ reciprocal shift + reciprocal (-shift) := by
  have nonnegative (point : ZMod prime) : 0 ≤ reciprocal point := by unfold reciprocal; positivity
  by_cases zero : shift = 0
  · subst shift
    refine (le_add_of_le_of_nonneg ?_ (nonnegative _))
    have positive : (0 : ℝ) < prime := by exact_mod_cast (Fact.out : prime.Prime).pos
    simp only [geometric, AddChar.map_zero_eq_one, one_pow, sum_const, card_range, nsmul_eq_mul,
      mul_one, Complex.norm_natCast, reciprocal, ZMod.val_zero, Nat.cast_zero, zero_add, div_one]
    exact (div_le_one positive).mpr (by exact_mod_cast short)
  by_cases near : 2 * shift.val ≤ prime
  · exact le_add_of_le_of_nonneg (geometric_near count shift zero near) (nonnegative _)
  · have opposite : 2 * (-shift).val ≤ prime := by
      have : NeZero shift := ⟨zero⟩
      rw [ZMod.val_neg_of_ne_zero]
      omega
    rw [← geometric_neg count shift]
    exact le_add_of_nonneg_of_le (nonnegative _) (geometric_near count (-shift) (neg_ne_zero.mpr zero) opposite)

theorem reciprocal_sum (modulus : ℕ) [Fact modulus.Prime] :
    ∑ shift : ZMod modulus, reciprocal shift = (harmonic modulus : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  refine sum_bij' (fun shift _ => shift.val) (fun index _ => (index : ZMod modulus)) ?_ ?_ ?_ ?_ ?_
  · exact fun shift _ => mem_range.mpr (ZMod.val_lt shift)
  · exact fun _ _ => mem_univ _
  · exact fun shift _ => ZMod.natCast_zmod_val shift
  · exact fun _ member => ZMod.val_natCast_of_lt (mem_range.mp member)
  · intro shift _
    simp [reciprocal]

theorem oneNorm_progression (start : ZMod prime) {step : ZMod prime} {count : ℕ}
    (nonzero : step ≠ 0) (short : count ≤ prime) :
    oneNorm (indicator (progression start step count)) ≤ 2 * (1 + Real.log prime) := by
  calc
    _ = ∑ shift : ZMod prime, ‖geometric count shift‖ / (prime : ℝ) := by
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (-step) (neg_ne_zero.mpr nonzero)) _ _ ?_
      exact fun frequency => coefficient_formula start nonzero short frequency
    _ ≤ ∑ shift : ZMod prime, (reciprocal shift + reciprocal (-shift)) :=
      sum_le_sum fun shift _ => geometric_bound short shift
    _ = 2 * (harmonic prime : ℝ) := by
      have permuted : (∑ shift : ZMod prime, reciprocal (-shift)) = ∑ shift : ZMod prime, reciprocal shift :=
        Equiv.sum_comp (Equiv.neg (ZMod prime)) reciprocal
      rw [sum_add_distrib, permuted, reciprocal_sum, two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log prime) (by norm_num)

theorem oneNorm_erase (points : Finset (ZMod prime)) (point : ZMod prime) :
    oneNorm (indicator (points.erase point)) ≤ oneNorm (indicator points) + 1 := by
  by_cases member : point ∈ points
  · have positive : (prime : ℝ) ≠ 0 := NeZero.ne _
    have total : (∑ _frequency : ZMod prime, 1 / (prime : ℝ)) = 1 := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one_div, div_self positive]
    calc
      _ ≤ ∑ frequency, (‖coefficient (indicator points) frequency‖ + 1 / (prime : ℝ)) := by
        refine sum_le_sum fun frequency _ => ?_
        have erased : coefficient (indicator (points.erase point)) frequency =
            coefficient (indicator points) frequency - ZMod.stdAddChar (-(point * frequency)) / (prime : ℂ) := by
          rw [coefficient_indicator, coefficient_indicator, ← sub_div,
            ← sum_erase_add points (fun value => ZMod.stdAddChar (-(value * frequency))) member, add_sub_cancel_right]
        rw [erased]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_div, AddChar.norm_apply, Complex.norm_natCast]
      _ = _ := by rw [sum_add_distrib, total]; rfl
  · rw [erase_eq_of_notMem member]
    exact le_add_of_nonneg_right zero_le_one

theorem oneNorm_erase_zero (start : ZMod prime) {step : ZMod prime} {count : ℕ}
    (nonzero : step ≠ 0) (short : count ≤ prime) :
    oneNorm (indicator ((progression start step count).erase 0)) ≤ 3 * (1 + Real.log prime) := by
  have positive : (1 : ℝ) ≤ prime := by exact_mod_cast (Fact.out : prime.Prime).pos
  refine (oneNorm_erase _ _).trans ?_
  linarith [oneNorm_progression start nonzero short, Real.log_nonneg positive]

def IsProgression (points : Finset (ZMod prime)) : Prop :=
  ∃ (start step : ZMod prime) (count : ℕ), step ≠ 0 ∧ count ≤ prime ∧ points = progression start step count

theorem IsProgression.bound {points : Finset (ZMod prime)} (shape : IsProgression points) :
    oneNorm (indicator points) ≤ 2 * (1 + Real.log prime) := by
  obtain ⟨start, step, count, nonzero, short, rfl⟩ := shape
  exact oneNorm_progression start nonzero short

theorem progression_blocks {residue : ZMod prime} (nonzero : residue ≠ 0)
    (blocks : Finset ℕ) (horizontal : ℕ → Finset (ZMod prime)) (vertical : Finset (ZMod prime))
    (periods : ℕ) (shortAxis : ∀ block ∈ blocks, IsProgression (horizontal block))
    (longAxis : IsProgression vertical) :
    |(∑ block ∈ blocks, (periodicHits residue (horizontal block) vertical periods : ℝ)) -
      (∑ block ∈ blocks, ((horizontal block).card : ℝ)) * ((periods : ℝ) * prime + vertical.card) / prime| ≤
      (blocks.card : ℝ) * (8 * (prime : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log prime) ^ 2) +
      ((blocks.filter fun block => 0 ∈ horizontal block).card : ℝ) * periods := by
  have logarithm : 0 ≤ Real.log (prime : ℝ) := Real.log_nonneg
    (by exact_mod_cast (Fact.out : prime.Prime).pos)
  refine (blocks_bound nonzero blocks horizontal vertical periods
    (fun block member => (shortAxis block member).bound)).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) le_rfl
  exact (mul_le_mul_of_nonneg_left longAxis.bound (by positivity)).trans (le_of_eq (by ring))

end Jacobsthal.Fourier
