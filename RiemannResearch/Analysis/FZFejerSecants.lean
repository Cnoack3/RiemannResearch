import RiemannResearch.Analysis.FZDyadicFejer
import RiemannResearch.Analysis.FZCappedFejer
import RiemannResearch.Analysis.FZCappedUpper
import RiemannResearch.Analysis.FZCappedResonance
import RiemannResearch.Analysis.BandSpectral
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.ZeroSumFilterBand
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import Mathlib.Tactic

/-!
# Recovering the full spectral upper estimates from dyadic loss

Take secants before using the asymptotic estimates. This also handles
intervals crossing one, where a pointwise asymptotic would not by itself
exclude concentration. All intervals below have fixed endpoints.
-/

noncomputable section
open Filter Set MeasureTheory
namespace RiemannResearch.Analysis.AnnularPairs
open MontgomeryPrimeTrace MontgomeryPositiveGap

theorem tentPower_integral (T : ℝ) {r : ℝ} (hr : 0 < r) :
    tentPower T r = ∫ x in (0:ℝ)..r, (r-x) * foldedZeroPower T x := by
  rw [tentPower, fejerPairs_eq T hr, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hr.le] at hx
  change r^2 * (fejerWeight r x * foldedZeroPower T x) = (r-x) * foldedZeroPower T x
  simp only [fejerWeight, abs_of_nonneg hx.1,
    max_eq_right (sub_nonneg.mpr ((div_le_one hr).mpr hx.2))]
  field_simp

/-- The exact remainder is supported in the interval between the radii. -/
theorem tentPower_increment (T : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tentPower T b - tentPower T a =
      (b-a) * (∫ x in (0:ℝ)..a, foldedZeroPower T x) +
      ∫ x in a..b, (b-x) * foldedZeroPower T x := by
  have hf := folded_continuous T
  have hi (r : ℝ) : Continuous (fun x => (r-x) * foldedZeroPower T x) :=
    (continuous_const.sub continuous_id).mul hf
  rw [tentPower_integral T hb, tentPower_integral T ha,
    ← intervalIntegral.integral_add_adjacent_intervals ((hi b).intervalIntegrable 0 a)
      ((hi b).intervalIntegrable a b), add_sub_right_comm,
    ← intervalIntegral.integral_sub ((hi b).intervalIntegrable _ _)
      ((hi a).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  ring

private theorem fold_nonneg {T : ℝ} (ht : 1 < T) (x : ℝ) : 0 ≤ foldedZeroPower T x := by
  rw [fold_power]
  exact div_nonneg (by positivity) (flatBandMass_pos ht).le

theorem tentPower_secants {T a b : ℝ} (ht : 1 < T) (ha : 0 < a) (hab : a ≤ b) :
    (b-a) * (∫ x in (0:ℝ)..a, foldedZeroPower T x) ≤ tentPower T b - tentPower T a ∧
    tentPower T b - tentPower T a ≤ (b-a) * (∫ x in (0:ℝ)..b, foldedZeroPower T x) := by
  have hb := ha.trans_le hab
  constructor
  · rw [tentPower_increment T ha hb]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab fun x hx =>
      mul_nonneg (sub_nonneg.mpr hx.2) (fold_nonneg ht x))
  · have hn : (∫ x in b..a, (a-x) * foldedZeroPower T x) ≥ 0 := by
      rw [intervalIntegral.integral_symm]
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg hab fun x hx =>
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.1) (fold_nonneg ht x))
    linarith only [tentPower_increment T hb ha,hn]

private theorem model_floor {a d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 4) (ha : 1 - d ≤ a) :
    a^2 + 1/3 - d^2 ≤ tentModel a := by
  unfold tentModel
  split_ifs with ha'
  · have hc := pow_le_pow_left₀ (sub_nonneg.mpr ha'.le) (show 1-a ≤ d by linarith) 3
    linarith only [hc, mul_nonneg (sq_nonneg d) (show 0 ≤ 3-d by linarith)]
  · linarith only [sq_nonneg d]

/-- Includes a left endpoint just below one. The constants are independent of
the two fixed endpoints, though the threshold in height can depend on both. -/
theorem dyadic_band (hRH : RiemannHypothesis) (h : DyadicLossLower)
    {a b d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 4) (ha : 1 - d ≤ a) (hb : 1 ≤ b) :
    ∀ᶠ T : ℝ in atTop, (∫ x in a..b, foldedZeroPower T x) ≤ 2*(b-a) + 7*d := by
  have he := pow_pos hd 2
  filter_upwards [dyadic_tent_upper hRH h (by linarith : 0 < b+d) he,
    dyadic_tent_lower h (by linarith : 1 / 2 ≤ b) he,
    dyadic_tent_upper hRH h (by linarith : 0 < a-d) he,
    dyadic_tent_lower h (by linarith : 1 / 2 ≤ a) he,
    eventually_gt_atTop (1:ℝ)] with T hbu hbl hau hal ht
  have hu := (tentPower_secants ht (by linarith : 0 < b) (by linarith : b ≤ b+d)).1
  have hl := (tentPower_secants ht (by linarith : 0 < a-d) (by linarith : a-d ≤ a)).2
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((folded_continuous T).intervalIntegrable 0 a) ((folded_continuous T).intervalIntegrable a b)
  rw [tentModel,if_neg (not_lt.mpr hb)] at hbl
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith only [hbu,hbl,hau,hal,hu,hl,congrArg (fun x : ℝ => d*x) hi,
    tentModel_upper (b+d),tentModel_upper (a-d),model_floor hd hd' ha]

theorem edge_of_dyadic (hRH : RiemannHypothesis) (h : DyadicLossLower) :
    EdgeUpper := by
  intro ε he
  let d := min (ε/9) (1/4)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 / 4 := min_le_right _ _
  refine ⟨1-d,by linarith,by linarith,?_⟩
  filter_upwards [dyadic_band hRH h hd hd' le_rfl le_rfl] with T ht
  linarith only [ht,show d ≤ ε/9 from min_le_left _ _]

theorem high_of_dyadic (hRH : RiemannHypothesis) (h : DyadicLossLower) :
    HighZeroPowerUpper := by
  intro B _ a b ha hab _ ε he
  let d := min (ε/7) (1/4)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 / 4 := min_le_right _ _
  filter_upwards [dyadic_band hRH h hd hd' (by linarith : 1 - d ≤ a)
    (ha.trans hab.le)] with T ht
  rw [initialSpectralAtom, if_neg (by linarith : a ≠ 0),
    intervalIntegral.integral_const, smul_eq_mul]
  linarith only [ht,show d ≤ ε/7 from min_le_left _ _]

/-- Conditional on the dyadic lower estimate alone beyond RH. -/
theorem positiveGapPCC_of_dyadic (hRH : RiemannHypothesis) (h : DyadicLossLower) :
    PositiveGapPCC :=
  positiveGapPCC_of_sineWindowMoment (zeroSumFilterBandUpper_iff_sineWindowMoment.mp
    (zeroSumFilterBandUpper_of_spectralIntervals (low_of_edge hRH (edge_of_dyadic hRH h))
      (high_of_dyadic hRH h)))

/-- info: 'RiemannResearch.Analysis.AnnularPairs.positiveGapPCC_of_dyadic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_of_dyadic

end RiemannResearch.Analysis.AnnularPairs
