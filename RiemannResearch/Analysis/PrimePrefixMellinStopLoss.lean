import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.Analysis.ActualZeroCollisionDensity
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.MontgomeryAdjacentWidthAverage
import RiemannResearch.Analysis.HMHStrictStopLoss
import RiemannResearch.Analysis.MontgomeryDistinctWindowPacking
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryMacroscopicGap
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.RH.ParetoResidueMovingSineLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stop loss for signed prime-prefix gaps and the auxiliary Pareto Mellin pair kernel

The inverse of the right-continuous signed Landau prefix supplies the anchors
and the prefix supplies the clipped counts. At any growing unfolded strike
of vanishing physical width, the strict stop-loss deficit divided by the strike
recovers the ordered tie excess in physical count units. The cumulative
comparison with the square-period Mellin pair kernel uses the strike log log T.
The analytic input is the short-window second moment of Goldston, Lee, Schettler
and Suriajaya, Part I, Propositions 1 and 2, https://arxiv.org/abs/2503.15449.
The sharp one-sided lower estimate for the arithmetic stop loss is open.

The fixed-width corollary uses the published simple-critical proportion in
Pratt, Robles, Zaharescu and Zeindler, Section 8,
https://doi.org/10.1007/s40687-019-0199-8.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroCollisionCertificate PrimeCountingWindow
open OrdinateCollisionCertificate RiemannResearch.RH.Pareto.ResidueMellin

/-- Strict forward gaps counted from the decoded label heights. Subtracting
the whole inclusive rank at an anchor removes every label at that height. -/
def primeStrictPairMass (T u : ℝ) : ℝ :=
  (∑ j ∈ Finset.range ⌊primePrefix 1 T⌋₊,
    let t := primeLabelHeight 1 T j
    primePrefix 1 (min T (t + u / unfoldingScale T)) - primePrefix 1 t) /
      unfoldedCutoff T

theorem primeStrictPairMass_eq {T u : ℝ} (hT : 1 < T) (hu : 0 < u) :
    primeStrictPairMass T u = positiveGapMass T u := by
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  let H := u / unfoldingScale T
  have hH : 0 < H := div_pos hu hL
  have hrow := positiveGapMass_eq_ordinate_window_counts hT hH
  rw [show H * unfoldingScale T = u from div_mul_cancel₀ _ hL.ne'] at hrow
  rw [hrow, primeStrictPairMass]
  simp only [primePrefix_eq_count zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty,
    Nat.floor_natCast]
  rw [← cutoffOrdinate_sum T (fun t => (Ncount t (min T (t + H)) : ℝ))]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [primeLabelHeight_eq_cutoffOrdinate zero_lt_one
    ActualZeroReciprocalConstant.cutoff_one_empty hj']
  obtain ⟨ht, htT⟩ := cutoffOrdinate_bounds hj'
  have he := Ncount_add (a := 0) (b := cutoffOrdinate T j)
    (c := min T (cutoffOrdinate T j + H)) ht.le
    (le_min htT (le_add_of_nonneg_right hH.le))
  change (Ncount 0 (min T (cutoffOrdinate T j + H)) : ℝ) -
    (Ncount 0 (cutoffOrdinate T j) : ℝ) = _
  rw [he, Nat.cast_add]
  ring

/-- The sum of (q - x)₊ over strictly positive unfolded gaps, in units of
the physical count main term. The integral is evaluated from the signed prefix. -/
def primeStrictStopLoss (T q : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..q, primeStrictPairMass T u

theorem primeStrictStopLoss_eq_integral {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    primeStrictStopLoss T q = ∫ u in (0 : ℝ)..q, positiveGapMass T u := by
  simp only [primeStrictStopLoss, intervalIntegral.integral_of_le hq]
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu => primeStrictPairMass_eq hT hu.1

theorem primeStrictStopLoss_eq_payoff {T q : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 ≤ q) : primeStrictStopLoss T q = HMHStrictStopLoss.strictPayoff T q :=
  (primeStrictStopLoss_eq_integral hT hq).trans
    (HMHStrictStopLoss.strictPayoff_eq_integral hT hN q).symm

/-- A finite identity retaining every equal-height collision separately. -/
theorem primeStrictStopLoss_triangle {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    unfoldedWindowEnergy T q = q * ((actualCollision T : ℝ) / unfoldedCutoff T) +
      2 * primeStrictStopLoss T q := by
  rw [primeStrictStopLoss_eq_integral hT hq]
  exact physicalTriangle_eq_collision_add_positive_gaps hT hq

/-- The strict stop-loss at strike five retains at least 1.07511457 in the
lower limit, from the independently published PRZZ proportion. -/
theorem primeStrictStopLoss_five_of_przz
    (hs : ∀ ε > (0 : ℝ), ∃ H : ℝ, ∀ T ≥ H,
      (407511457 / 1000000000 - ε) * (Ncount 0 T : ℝ) ≤ (N0simple 0 T : ℝ))
    {z : ℝ} (hz : z < 107511457 / 100000000) :
    ∀ᶠ T : ℝ in atTop, z < primeStrictStopLoss T 5 := by
  let a : ℝ := 407511457 / 1000000000
  let b : ℝ := ((z + 3)/10 + a)/2
  have hd : CumulativeDistinctCriticalProportion a := by
    intro ε hε
    obtain ⟨H, hH⟩ := hs ε hε
    exact ⟨H, fun T hT => (hH T hT).trans (by exact_mod_cast (trivial_chain₀ 0 T).1)⟩
  have hba : b < a := by dsimp [a, b]; linarith only [hz]
  have hbz : z < 10*b - 3 := by dsimp [a, b]; linarith only [hz]
  filter_upwards [eventually_distinct_scaled_gt hd.distinct_ordinates hba,
    eventually_integrated_gap_distinct_lattice_lower 5 2,
    eventually_gt_atTop (1 : ℝ)] with T hfrac hpack hT
  have hp := hpack 5 ⟨by norm_num, le_rfl⟩
  rw [mul_div_assoc] at hp
  norm_num only [Nat.cast_ofNat] at hp
  rw [primeStrictStopLoss_eq_integral hT (by norm_num : (0 : ℝ) ≤ 5)]
  linarith only [hfrac, hp, hbz]

/-- Dividing the strict stop-loss lower bound by its strike gives the
positive-gap mass bound. The physical count includes all occurrence pairs. -/
theorem primeStrictPairMass_five_of_przz
    (hs : ∀ ε > (0 : ℝ), ∃ H : ℝ, ∀ T ≥ H,
      (407511457 / 1000000000 - ε) * (Ncount 0 T : ℝ) ≤ (N0simple 0 T : ℝ))
    {z : ℝ} (hz : z < 215022914 / 1000000000) :
    ∀ᶠ T : ℝ in atTop, z < primeStrictPairMass T 5 := by
  have hz' : 5*z < 107511457 / 100000000 := by linarith only [hz]
  filter_upwards [primeStrictStopLoss_five_of_przz hs hz',
    eventually_gt_atTop (1 : ℝ)] with T hsT hT
  rw [primeStrictStopLoss_eq_integral hT (by norm_num : (0 : ℝ) ≤ 5)] at hsT
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 5)
    (positiveGapMass_mono hT).intervalIntegrable
    (intervalIntegrable_const (c := positiveGapMass T 5) (μ := volume))
    (fun u hu => positiveGapMass_mono hT hu.2)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
  rw [primeStrictPairMass_eq hT (by norm_num : (0 : ℝ) < 5)]
  linarith only [hm, hsT]

/-- Signed mean of the prime-contour count minus the finite Mellin
cumulative pair density. The unfolded width and model rank are prescribed. -/
def primeMellinGapAverage (T : ℝ) : ℝ :=
  let q := Real.log (Real.log T)
  let m := ⌊T⌋₊
  (∫ u in (0 : ℝ)..q, primeStrictPairMass T u -
    ∫ x in (0 : ℝ)..u, squarePeriodPair m ((m : ℝ) + 1) x) / q

/-- The actual-to-model average at one explicit width has a signed
order-one term. The excess counts ordered pairs of distinct tied labels. -/
theorem primeMellinGapAverage_excess (hG : GLSSPhysicalUnitTriangle) :
    Tendsto (fun T : ℝ => 2 * primeMellinGapAverage T +
      (occurrenceExcess (copyOrdinate T) : ℝ) / unfoldedCutoff T) atTop (𝓝 0) := by
  let q := fun T : ℝ => Real.log (Real.log T)
  let m := fun T : ℝ => ⌊T⌋₊
  let c := fun T : ℝ => (m T : ℝ) + 1
  have hq : Tendsto q atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_atTop
  have hratio : Tendsto (fun T : ℝ => q T / Real.log T) atTop (𝓝 0) := by
    simpa only [q, Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp Real.tendsto_log_atTop
  have hsmall : Tendsto (fun T : ℝ => q T / (Real.log T / (2 * Real.pi))) atTop (𝓝 0) := by
    have h := hratio.mul_const (2 * Real.pi)
    rw [zero_mul] at h
    apply h.congr
    intro T
    rw [div_div_eq_mul_div]
    ring
  have hmodel : Tendsto (fun T : ℝ => q T / Real.log ((m T : ℝ) + 1)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hratio
    · filter_upwards [hq.eventually_ge_atTop 0, eventually_gt_atTop (1 : ℝ)] with T hqt ht
      exact div_nonneg hqt (Real.log_nonneg (ht.le.trans (Nat.lt_floor_add_one T).le))
    · filter_upwards [hq.eventually_ge_atTop 0, eventually_gt_atTop (1 : ℝ)] with T hqt ht
      exact div_le_div_of_nonneg_left hqt (Real.log_pos ht)
        (Real.log_le_log (zero_lt_one.trans ht) (Nat.lt_floor_add_one T).le)
  have hc : ∀ᶠ T : ℝ in atTop, (m T : ℝ) + 1 ≤ c T ∧ c T ≤ 2 * ((m T : ℝ) + 1) :=
    Eventually.of_forall fun T => ⟨le_rfl, by
      dsimp only [c]
      linarith [Nat.cast_nonneg (α := ℝ) (m T)]⟩
  have hcal := widthAverage_collision_centered_tendsto hG hq hsmall m c hm hmodel hc
  have hN : Tendsto (fun T : ℝ => 1 - (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 0) := by
    simpa only [sub_self, unfoldedCutoff] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_count_div_mainTerm
  have h := (hcal.const_mul 2).add hN
  rw [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hq.eventually_ge_atTop 0] with T hT hqt
  have he : primeMellinGapAverage T =
      (∫ u in (0 : ℝ)..(q T), movingPairDiscrepancy T (m T) (c T) u) / q T := by
    change (∫ u in (0 : ℝ)..(q T), primeStrictPairMass T u -
      ∫ x in (0 : ℝ)..u, squarePeriodPair (m T) (c T) x) / q T = _
    apply congrArg (fun v : ℝ => v / q T)
    simp only [intervalIntegral.integral_of_le hqt]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    exact congrArg (fun v : ℝ => v - ∫ x in (0 : ℝ)..u, squarePeriodPair (m T) (c T) x)
      (primeStrictPairMass_eq hT hu.1)
  change 2 * ((∫ u in (0 : ℝ)..(q T), movingPairDiscrepancy T (m T) (c T) u) / q T -
    (1 - (actualCollision T : ℝ) / unfoldedCutoff T) / 2) +
      (1 - (Ncount 0 T : ℝ) / unfoldedCutoff T) = _
  rw [he, actualCollision, occurrenceCollision_eq_card_add_excess, card_copies,
    Nat.cast_add, add_div]
  ring

/-- At the prescribed width the upper side follows from nonnegativity of
the tie excess. -/
theorem eventually_primeMellinGapAverage_le (hG : GLSSPhysicalUnitTriangle)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop, primeMellinGapAverage T ≤ ε := by
  filter_upwards [(primeMellinGapAverage_excess hG).eventually_lt_const hε,
    eventually_gt_atTop (1 : ℝ)] with T hc hT
  have hD : 0 ≤ unfoldedCutoff T := (div_pos
    (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity : 0 < 2 * Real.pi)).le
  have hE := div_nonneg (Nat.cast_nonneg (α := ℝ) (occurrenceExcess (copyOrdinate T))) hD
  change 2 * primeMellinGapAverage T + _ < ε at hc
  linarith only [hc, hE, hε]

/-- The lower sign of the average controls the exceptional proportion
quantitatively, including both analytic multiplicities and reflected pairs. -/
theorem simpleCriticalDeficit_le_primeMellinGapAverage (hG : GLSSPhysicalUnitTriangle)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ((Ncount 0 T : ℝ) - (simpleCriticalCount T : ℝ)) / unfoldedCutoff T ≤
      -2 * primeMellinGapAverage T + ε := by
  filter_upwards [(primeMellinGapAverage_excess hG).eventually_lt_const hε,
    eventually_gt_atTop (1 : ℝ)] with T hc hT
  have hfin := twice_count_le_simpleCriticalCount_add_collision T
  rw [actualCollision, occurrenceCollision_eq_card_add_excess, card_copies] at hfin
  have hreal : 2 * (Ncount 0 T : ℝ) ≤ (simpleCriticalCount T : ℝ) +
      ((Ncount 0 T : ℝ) + (occurrenceExcess (copyOrdinate T) : ℝ)) := by exact_mod_cast hfin
  have hD : 0 ≤ unfoldedCutoff T := (div_pos
    (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity : 0 < 2 * Real.pi)).le
  have hle := div_le_div_of_nonneg_right (by linarith only [hreal] :
    (Ncount 0 T : ℝ) - (simpleCriticalCount T : ℝ) ≤ (occurrenceExcess (copyOrdinate T) : ℝ)) hD
  change 2 * primeMellinGapAverage T + _ < ε at hc
  linarith only [hc, hle]

/-- A one-sided lower bound for the decoded arithmetic average at the
single width log log T is equivalent to the GLSS count conclusions. -/
theorem glss_counts_iff_primeMellinGapAverage_lower (hG : GLSSPhysicalUnitTriangle) :
    GLSSCountAsymptotics ↔ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, -ε ≤ primeMellinGapAverage T := by
  let e := fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ)
  let n := fun T : ℝ => (Ncount 0 T : ℝ)
  have hn : Tendsto (fun T => n T / unfoldedCutoff T) atTop (𝓝 1) := tendsto_count_div_mainTerm
  have hND : ∀ᶠ T : ℝ in atTop, n T ≠ 0 ∧ unfoldedCutoff T ≠ 0 := by
    filter_upwards [eventually_count_pos, eventually_gt_atTop (1 : ℝ)] with T hc ht
    exact ⟨(Nat.cast_pos.mpr hc).ne', (div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht))
      (by positivity : 0 < 2 * Real.pi)).ne'⟩
  have hcal := primeMellinGapAverage_excess hG
  constructor
  · intro hg
    have he := (horizontalMultiplicity_iff_excess_ratio.mp hg.horizontal).mul hn
    rw [zero_mul] at he
    have heD : Tendsto (fun T => e T / unfoldedCutoff T) atTop (𝓝 0) := he.congr' (by
      filter_upwards [hND] with T ht
      change e T / n T * (n T / unfoldedCutoff T) = _
      field_simp [ht.1, ht.2])
    have h := hcal.sub heD
    rw [sub_self] at h
    intro ε hε
    filter_upwards [h.eventually_const_lt (neg_lt_zero.mpr hε)] with T ht
    change -ε < (2 * primeMellinGapAverage T + e T / unfoldedCutoff T) -
      e T / unfoldedCutoff T at ht
    linarith only [ht, hε]
  · intro hl
    have ha : Tendsto primeMellinGapAverage atTop (𝓝 0) := by
      apply tendsto_order.2
      constructor
      · intro b hb
        filter_upwards [hl (-b / 2) (by linarith)] with T h
        linarith
      · intro b hb
        filter_upwards [eventually_primeMellinGapAverage_le hG (ε := b/2) (by linarith)] with T h
        linarith
    have he := hcal.sub (ha.const_mul 2)
    simp only [mul_zero, sub_zero] at he
    have heD : Tendsto (fun T => e T / unfoldedCutoff T) atTop (𝓝 0) := he.congr fun T => by
      change (2 * primeMellinGapAverage T + e T / unfoldedCutoff T) -
        2 * primeMellinGapAverage T = _
      ring
    have h := heD.div hn one_ne_zero
    rw [zero_div] at h
    apply glss_counts_of_horizontal_multiplicity
    apply horizontalMultiplicity_iff_excess_ratio.mpr
    apply h.congr'
    filter_upwards [hND] with T ht
    change (e T / unfoldedCutoff T) / (n T / unfoldedCutoff T) = e T / n T
    field_simp [ht.1, ht.2]

/-- The GLSS remainder is sublinear at every growing unfolded width occupying
a vanishing physical interval. -/
private theorem sublinear_triangle_remainder (hG : GLSSPhysicalUnitTriangle)
    {q : ℝ → ℝ} (hq : Tendsto q atTop atTop)
    (hs : Tendsto (fun T : ℝ => q T / unfoldingScale T) atTop (𝓝 0)) :
    Tendsto (fun T => (unfoldedWindowEnergy T (q T) - (q T)^2) / q T) atTop (𝓝 0) := by
  obtain ⟨A, hA, htri⟩ := hG
  have hshift : Tendsto (fun T => 2 + q T) atTop atTop :=
    tendsto_atTop_add_const_left atTop 2 hq
  have hl : Tendsto (fun T => Real.log (2 + q T) / q T) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.log x / (x + -2)) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero
    apply (h.comp hshift).congr
    intro T
    change Real.log (2 + q T)/(2 + q T + -2) = Real.log (2 + q T)/q T
    rw [show 2 + q T + -2 = q T by ring]
  have hi : Tendsto (fun T => (q T)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hq
  have hb := ((hs.const_mul A).add (hl.const_mul (A + (Real.pi^2)⁻¹))).add (hi.const_mul A)
  simp only [mul_zero, add_zero] at hb
  apply squeeze_zero_norm' _ hb
  filter_upwards [htri, hq.eventually_ge_atTop 1, hs.eventually_lt_const zero_lt_one,
    eventually_gt_atTop (1 : ℝ)] with T hr hv hsT ht
  let v := q T
  let L := unfoldingScale T
  let g := Real.log (2 + v)
  have hp : 0 < v := zero_lt_one.trans_le hv
  have hL : 0 < L := div_pos (Real.log_pos ht) (by positivity)
  have hvL : v ≤ L := (div_lt_one hL).mp hsT |>.le
  have hg : 0 ≤ g := Real.log_nonneg (by dsimp [v]; linarith only [hv])
  have hr' : |unfoldedWindowEnergy T v - v^2 - g / Real.pi^2| ≤
      A * (v^2 / L + Real.sqrt g) := hr v hv hvL
  have hroot : Real.sqrt g ≤ g + 1 := by
    nlinarith only [Real.sq_sqrt hg, sq_nonneg (Real.sqrt g - 1), hg]
  have ha : |unfoldedWindowEnergy T v - v^2| ≤ A * (v^2 / L + g + 1) + g/Real.pi^2 := by
    calc
      _ = |(unfoldedWindowEnergy T v - v^2 - g/Real.pi^2) + g/Real.pi^2| := by ring_nf
      _ ≤ |unfoldedWindowEnergy T v - v^2 - g/Real.pi^2| + |g/Real.pi^2| :=
        abs_add_le _ _
      _ ≤ A * (v^2 / L + g + 1) + g/Real.pi^2 := by
        rw [abs_of_nonneg (div_nonneg hg (sq_nonneg _))]
        have hvroot : v^2 / L + Real.sqrt g ≤ v^2 / L + g + 1 := by
          rw [add_assoc]
          exact add_le_add le_rfl hroot
        exact add_le_add (hr'.trans (mul_le_mul_of_nonneg_left hvroot hA)) le_rfl
  change ‖(unfoldedWindowEnergy T v - v^2)/v‖ ≤
    A*(v/L) + (A+(Real.pi^2)⁻¹)*(g/v) + A*v⁻¹
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
  apply (div_le_div_of_nonneg_right ha hp.le).trans
  apply le_of_eq
  field_simp [hp.ne', hL.ne', Real.pi_ne_zero]
  ring

/-- For every growing strike of vanishing physical width, the loss relative
to (q²-q)/2, in units of q/2, recovers the ordered tie excess. -/
theorem primeStrictStopLoss_moving_deficit (hG : GLSSPhysicalUnitTriangle)
    {q : ℝ → ℝ} (hq : Tendsto q atTop atTop)
    (hs : Tendsto (fun T => q T / unfoldingScale T) atTop (𝓝 0)) :
    Tendsto (fun T => ((q T)^2 - q T - 2*primeStrictStopLoss T (q T)) / q T -
      (occurrenceExcess (copyOrdinate T) : ℝ) / unfoldedCutoff T) atTop (𝓝 0) := by
  have hN := tendsto_count_div_mainTerm.sub_const 1
  have h := hN.sub (sublinear_triangle_remainder hG hq hs)
  simp only [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hq.eventually_gt_atTop 0] with T hT hp
  change (Ncount 0 T : ℝ) / unfoldedCutoff T - 1 -
    (unfoldedWindowEnergy T (q T) - (q T)^2) / q T =
      ((q T)^2 - q T - 2*primeStrictStopLoss T (q T)) / q T -
        (occurrenceExcess (copyOrdinate T) : ℝ) / unfoldedCutoff T
  rw [primeStrictStopLoss_triangle hT hp.le, actualCollision,
    occurrenceCollision_eq_card_add_excess, card_copies, Nat.cast_add, add_div]
  have hD : 0 < unfoldedCutoff T := div_pos
    (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  field_simp [hp.ne', hD.ne']
  ring

/-- The strictly positive payoff attains the leading quadratic term for
every such strike, with no hypothesis on ties or on pair correlation. -/
theorem primeStrictStopLoss_leading (hG : GLSSPhysicalUnitTriangle)
    {q : ℝ → ℝ} (hq : Tendsto q atTop atTop)
    (hs : Tendsto (fun T => q T / unfoldingScale T) atTop (𝓝 0)) :
    Tendsto (fun T => 2*primeStrictStopLoss T (q T) / (q T)^2) atTop (𝓝 1) := by
  obtain ⟨B, hB⟩ := eventually_collision_bounded_of_GLSS hG
  have hi : Tendsto (fun T => (q T)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hq
  have hC : Tendsto (fun T => ((actualCollision T : ℝ) / unfoldedCutoff T) / q T)
      atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa only [mul_zero] using hi.const_mul B)
    · filter_upwards [eventually_gt_atTop (1 : ℝ), hq.eventually_gt_atTop 0] with T ht hqt
      have hD : 0 < unfoldedCutoff T := div_pos (mul_pos (zero_lt_one.trans ht)
        (Real.log_pos ht)) (by positivity)
      exact div_nonneg (div_nonneg (Nat.cast_nonneg _) hD.le) hqt.le
    · filter_upwards [hB, hq.eventually_gt_atTop 0] with T hb hqt
      simpa only [div_eq_mul_inv, unfoldedCutoff] using div_le_div_of_nonneg_right hb hqt.le
  have h := (((sublinear_triangle_remainder hG hq hs).div_atTop hq).sub hC).add_const 1
  simp only [sub_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hq.eventually_gt_atTop 0] with T ht hp
  rw [primeStrictStopLoss_triangle ht hp.le]
  have hD : 0 < unfoldedCutoff T := div_pos
    (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  field_simp [hp.ne', hD.ne']
  ring

/-- The sharp linear term at any one admissible moving strike is equivalent
to the GLSS count conclusions. -/
theorem glss_counts_iff_moving_stopLoss_lower (hG : GLSSPhysicalUnitTriangle)
    {q : ℝ → ℝ} (hq : Tendsto q atTop atTop)
    (hs : Tendsto (fun T => q T / unfoldingScale T) atTop (𝓝 0)) :
    GLSSCountAsymptotics ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      (q T)^2 - (1+ε)*q T ≤ 2*primeStrictStopLoss T (q T) := by
  have hadd := (primeMellinGapAverage_excess hG).add (primeStrictStopLoss_moving_deficit hG hq hs)
  rw [zero_add] at hadd
  rw [glss_counts_iff_primeMellinGapAverage_lower hG]
  constructor
  · intro hl ε hε
    filter_upwards [hadd.eventually_lt_const (half_pos hε), hl (ε/4) (by positivity),
      hq.eventually_gt_atTop 0] with T hsum hlow hp
    let e := (occurrenceExcess (copyOrdinate T) : ℝ) / unfoldedCutoff T
    change (2 * primeMellinGapAverage T + e) +
      (((q T)^2 - q T - 2*primeStrictStopLoss T (q T))/q T - e) < ε/2 at hsum
    have hraw : ((q T)^2 - q T - 2*primeStrictStopLoss T (q T))/q T ≤ ε := by
      linarith only [hsum, hlow]
    have hmul := (div_le_iff₀ hp).mp hraw
    linarith only [hmul]
  · intro hl ε hε
    filter_upwards [hadd.eventually_const_lt (neg_lt_zero.mpr hε), hl ε hε,
      hq.eventually_gt_atTop 0] with T hsum hlow hp
    let e := (occurrenceExcess (copyOrdinate T) : ℝ) / unfoldedCutoff T
    change -ε < (2 * primeMellinGapAverage T + e) +
      (((q T)^2 - q T - 2*primeStrictStopLoss T (q T))/q T - e) at hsum
    have hx : ((q T)^2 - q T - 2*primeStrictStopLoss T (q T))/q T ≤ ε := by
      apply (div_le_iff₀ hp).2
      linarith only [hlow]
    linarith only [hsum, hx]

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.primeStrictStopLoss_five_of_przz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeStrictStopLoss_five_of_przz

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.primeStrictStopLoss_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeStrictStopLoss_leading

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.primeStrictStopLoss_moving_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeStrictStopLoss_moving_deficit

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.glss_counts_iff_moving_stopLoss_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glss_counts_iff_moving_stopLoss_lower

end RiemannResearch.Analysis.MontgomeryPositiveGap
