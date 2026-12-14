import JacobsthalTouchSupply
import JacobsthalAccessScale
import JacobsthalSkip

open Real Filter Finset
open scoped Classical

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

theorem touch_floor :
    ∃ eta mass : ℝ, 0 < eta ∧ 0 < mass ∧ ∀ᶠ width : ℕ in atTop, ∀ bottom : ℝ,
      0 < bottom → bottom ≤ eta * log width → ∀ table, mass ≤ returnMass bottom width table := by
  obtain ⟨eta, rate, tiny, positive, supply⟩ := touch_supply (by norm_num : (0 : ℝ) < 0.25)
  obtain ⟨amount, enough, many⟩ := slab_mass (by norm_num : (0 : ℝ) < 0.25)
    (by norm_num : (0.25 : ℝ) < 0.28)
  refine ⟨eta, rate * amount, tiny, mul_pos positive enough, ?_⟩
  filter_upwards [supply, log_budget_limit.eventually many, log_budget_limit.eventually_gt_atTop 0]
    with width lower plentiful high bottom above small table
  let primes := band (0.25 * log width) (0.28 * log width)
  have inside (prime : ℕ) (member : prime ∈ primes) :
      prime.Prime ∧ 0.25 * log width ≤ log prime ∧ 3 * log prime < log width := by
    obtain ⟨isPrime, start, finish⟩ := mem_band.mp member
    exact ⟨isPrime, start, by linarith only [high, finish]⟩
  refine (mul_le_mul_of_nonneg_left plentiful positive.le).trans
    ((lower bottom above small table primes inside).trans ?_)
  rw [returnMass, total_sum, total_sum]
  apply sum_le_sum
  intro index _
  exact mul_le_mul_of_nonneg_left (by unfold hitPay; split <;> norm_num) (density_nonneg _ _)

theorem touch_normalize {bottom : ℝ} {width : ℕ} {table : ℕ → ℕ}
    (positive : 0 < returnMass bottom width table) (primes : Finset ℕ) :
    total width bottom (root width table) (hitPay primes) =
      (returnLaw positive).prob (fun index => touches primes (endpoint index).frame.divisor) *
        returnMass bottom width table := by
  rw [total_sum, Paths.Law.prob, sum_mul]
  apply sum_congr rfl
  intro index _
  by_cases hit : touches primes (endpoint index).frame.divisor <;>
    simp [hitPay, hit, returnLaw, positive.ne']

structure AccessRow (primes : Finset ℕ) (slope upper rate bottom : ℝ) (width : ℕ)
    (table : ℕ → ℕ) (positive : 0 < returnMass bottom width table) : Prop where
  shrink : ∀ index : Slots width bottom table,
    0 < log (cutWidth width (endpoint index)) ∧
    log (cutWidth width (endpoint index)) ≤ 0.61 * log width
  skip : ∀ prime ∈ primes, 4 * slope * (log prime / log width) < 1 →
    (returnLaw positive).prob (fun index =>
      upper * log (cutWidth width (endpoint index)) < log prime) ≤ slope / 2 * (log prime / log width)
  hit : rate * reciprocalMass (testBand primes slope upper (log width)) ≤
    (returnLaw positive).prob (fun index => touches primes (endpoint index).frame.divisor)

theorem access_rows {coeff : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3) :
    ∃ slope rate : ℝ, 0 < slope ∧ 0 < rate ∧ ∀ᶠ rootSize : ℕ in atTop,
      1 ≤ log rootSize ^ (0.1 : ℝ) ∧ targetHeight rootSize < log rootSize ^ (0.1 : ℝ) ∧
      ∀ width : ℕ, log rootSize ^ (0.1 : ℝ) ≤ log width → ∀ upper : ℝ,
      0.25 ≤ upper → upper < 1 / 3 → ∀ primes : Finset ℕ,
      (∀ prime ∈ primes, Nat.Prime prime ∧ log rootSize ^ (0.1 : ℝ) ≤ log prime) →
      ∀ table, ∀ positive : 0 < returnMass (relativeCut coeff (targetHeight rootSize) width) width table,
        AccessRow primes slope upper rate (relativeCut coeff (targetHeight rootSize) width)
          width table positive := by
  obtain ⟨eta, mass, tiny, massPos, floors⟩ := touch_floor
  let slope := 2 * (2000000000 / mass)
  have slopePos : 0 < slope := by unfold slope; positivity
  obtain ⟨limit, rate, small, ratePos, supply⟩ := touch_supply (by positivity : 0 < 1 / (4 * slope))
  refine ⟨slope, rate / 200000000, slopePos, by positivity, ?_⟩
  filter_upwards [access_scale pos third (lt_min tiny small), access_wide floors,
    access_wide supply, access_wide (mass_ceiling pos third), access_wide (skip_bound pos third)]
    with rootSize scale lower plenty ceiling skipping
  obtain ⟨large, room, gap, relative⟩ := scale
  have one := large.trans gap.le
  refine ⟨one, gap, ?_⟩
  intro width wide upper low high primes valid table positive
  let base := targetHeight rootSize
  let bottom := relativeCut coeff base width
  have active := gap.le.trans wide
  have height := zero_lt_one.trans_le (one.trans wide)
  obtain ⟨_, cover, fits⟩ := relative_bounds pos third large active
  have big := room.trans cover
  have above : 0 < bottom := (by norm_num : (0 : ℝ) < 16).trans_le big
  have use := relative width wide
  have floorBound := lower width wide bottom above (use.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) height.le)) table
  constructor
  · intro index
    obtain ⟨leaf, stop⟩ := (valid_root table above fits).leaf (List.get_mem _ index)
    exact ⟨(half_pos above).trans_le (cut_lower big fits index),
      (leaf.cut_height big).trans ((leaf.shrink stop).2.trans
        (mul_le_mul_of_nonneg_right (by norm_num) height.le))⟩
  · intro prime present _
    have tick := one.trans (valid prime present).2
    have bound := skipping width wide base large room active table positive upper (log prime) low tick
    refine le_trans ((le_div_iff₀ positive).mpr bound) ?_
    exact (div_le_div_of_nonneg_left (by positivity) massPos floorBound).trans_eq
      (by unfold slope; ring)
  · let targets := testBand primes slope upper (log width)
    have test (prime : ℕ) (member : prime ∈ targets) :
        prime.Prime ∧ 1 / (4 * slope) * log width ≤ log prime ∧ 3 * log prime < log width := by
      obtain ⟨present, eligible, within⟩ := mem_filter.mp member
      refine ⟨(valid prime present).1, ?_, ?_⟩
      · rw [← le_div_iff₀ height, div_le_iff₀ (by positivity : 0 < 4 * slope), mul_comm]
        exact eligible
      · linarith only [within, mul_lt_mul_of_pos_right high height]
    have gain := plenty width wide bottom above (use.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) height.le)) table targets test
    rw [touch_normalize positive] at gain
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 200000000)]
    refine gain.trans (mul_le_mul ((returnLaw positive).mono ?_)
      (ceiling width wide base large active table) positive.le ((returnLaw positive).prob_nonneg _))
    rintro index ⟨prime, member, divides⟩
    exact ⟨prime, (mem_filter.mp member).1, divides⟩

end Jacobsthal.Signed.Boundary
