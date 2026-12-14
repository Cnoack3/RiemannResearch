import RiemannResearch.Analysis.CriticalProportionClosedWindow
import RiemannResearch.Analysis.PRZZStopLossCertificate
import RiemannResearch.Analysis.InclusiveCriticalLineDensity
import RiemannResearch.Analysis.ActualZeroCriticalLineTailFraction
import RiemannResearch.Analysis.UniformStopLossTransfer
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical-line proportion and a sharper energy and transfer certificate

Lamzouri, Theorem 1.1, https://arxiv.org/abs/2609.02882, motivates
the cumulative proportion used below. Its analytic proof, Conrey's
fixed-strike bound and one positive density slope are explicit inputs.
The finite enclosures and both transfers are proved here.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

private theorem independent_exp_brackets :
    Real.exp (-(8 / 7) * 1.1643534) ≤ 0.2642949406519 ∧
    0.0257480495595 ≤ Real.exp (-(22 / 7) * 1.1643534) := by
  constructor
  · rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (8 / 7) * 1.1643534) 22)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  · let x : ℝ := (22 / 7) * 1.1643534 / 4
    have h : Real.exp x ≤ 2.496398516945 := by
      apply (Real.exp_bound' (by norm_num [x] : 0 ≤ x) (by norm_num [x] : x ≤ 1)
        (by decide : 0 < 20)).trans
      norm_num [x, Finset.sum_range_succ, Nat.factorial_succ]
    rw [show - (22 / 7) * 1.1643534 = -((4:ℕ) * x) by dsimp [x]; ring,
      Real.exp_neg, Real.exp_nat_mul,
      le_inv_comm₀ (by norm_num) (by positivity)]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h 4).trans (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
-- Both exact finite polylogarithm enclosures are reduced in the same proof.
theorem lamzouri_stopLoss_area_lt :
    stopLossIntegral (fractionStopLossProfile 0.3274992964) 0 / Real.pi < 0.2512756162 := by
  refine fractionStopLoss_area_certificate 20 (by norm_num) (by norm_num : (0:ℝ) < 1.1643534)
    independent_exp_brackets.1 (by norm_num) independent_exp_brackets.2 (by norm_num) ?_
  apply lt_trans _ (mul_lt_mul_of_pos_left Real.pi_gt_d20 (by norm_num : (0:ℝ) < 0.2512756162))
  norm_num [stopLossPolylog, Finset.sum_range_succ]

private theorem lamzouri_offline_fraction
    (hp : CriticalLineProportionAtLeast (ThmD.HD 1)) (e : ℝ) (he : 0 < e) :
    ∀ᶠ T : ℝ in atTop, strictTail T 0 / (Ncount 0 T : ℝ) ≤ 0.3274992964 + e := by
  filter_upwards [hp e he, eventually_count_pos] with T hT hN
  rw [rightBoundaryCount, ← onLineCount_eq_realSum] at hT
  apply (div_le_iff₀ (by exact_mod_cast hN : 0 < (Ncount 0 T : ℝ))).mpr
  have hκ : (0.6725007036:ℝ) ≤ ThmD.HD 1 :=
    (by norm_num : (0.6725007036:ℝ) ≤ 0.67250070367941).trans
      montgomeryTaylor_fraction_gt_67250070367941.le
  linarith only [hT,strictTail_zero_add_onLineCount T,
    mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (Ncount 0 T))]

theorem lamzouri_eventually_horizontalEnergy (hF : ConreyStopLossHypothesis)
    (hp : CriticalLineProportionAtLeast (ThmD.HD 1))
    {b : ℝ} (hb : 0 < b) (hD : UniformSelbergDensity b) :
    ∀ᶠ T : ℝ in atTop, Real.log T * horizontalEnergy T / T < 0.2512756162 := by
  have hd : (0 : ℝ) ≤ 0.3274992964 := by norm_num
  exact eventually_horizontalEnergy_of_stopLoss (fractionStopLoss_measurable hd)
    (fun _ ht => (fractionStopLoss_bounds hd ht).1)
    (fractionStopLoss_strikeBound hF (lamzouri_offline_fraction hp))
    hb hD (by simpa using fractionStopLoss_integrable hd (le_refl (0 : ℝ)) (by norm_num))
    lamzouri_stopLoss_area_lt

theorem lamzouri_eventually_sublog_transfer (hF : ConreyStopLossHypothesis)
    (hp : CriticalLineProportionAtLeast (ThmD.HD 1))
    {b : ℝ} (hb : 0 < b) (hD : UniformSelbergDensity b) {w : ℝ → ℝ}
    (hw : Tendsto w atTop (𝓝 0)) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, u ≠ 0 → |u| ≤ w T * Real.log T →
      Real.log T * (‖ordinateSum T u - landauSum T u‖ / T) / u ^ 2 < 0.1256378081 := by
  let width := min b 1 / 2
  have hpos : 0 < width := half_pos (lt_min hb zero_lt_one)
  have hbelow : width < b := by dsimp [width]; linarith only [min_le_left b 1, hb]
  have hsub : width < 8 / 7 := by dsimp [width]; linarith only [min_le_right b 1]
  let w' := fun T => |w T|
  have hw' : Tendsto w' atTop (𝓝 0) := by simpa [w'] using hw.abs
  have hwin : ∀ᶠ T : ℝ in atTop, 0 ≤ w' T ∧ w' T ≤ width :=
    (hw'.eventually_lt_const hpos).mono fun T h => ⟨abs_nonneg _, h.le⟩
  have hC : 1 / (2 * Real.pi) *
      stopLossIntegral (fractionStopLossProfile 0.3274992964) 0 < 0.1256378081 := by
    have h := lamzouri_stopLoss_area_lt
    rw [show 1 / (2 * Real.pi) * stopLossIntegral (fractionStopLossProfile 0.3274992964) 0 =
      (stopLossIntegral (fractionStopLossProfile 0.3274992964) 0 / Real.pi) / 2 by ring]
    linarith
  filter_upwards [eventually_fractionStopLoss_uniform_transfer hF
      (by norm_num : (0 : ℝ) ≤ 0.3274992964)
    (lamzouri_offline_fraction hp) hpos.le hsub hbelow hD hw' hwin hC,
    eventually_gt_atTop (1 : ℝ)] with T hT h1
  intro u hu h
  exact hT u hu (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_pos h1).le))

theorem lamzouri_horizontalEnergy_limsup_lt (hF : ConreyStopLossHypothesis)
    (hp : CriticalLineProportionAtLeast (ThmD.HD 1))
    {b : ℝ} (hb : 0 < b) (hD : UniformSelbergDensity b) :
    limsup (fun T : ℝ => Real.log T * horizontalEnergy T / T) atTop < 0.251275617 := by
  have hlo : ∀ᶠ T : ℝ in atTop, 0 ≤ Real.log T * horizontalEnergy T / T := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact div_nonneg (mul_nonneg (Real.log_pos hT).le (horizontalEnergy_nonneg T))
      (zero_lt_one.trans hT).le
  exact (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlo)
    ((lamzouri_eventually_horizontalEnergy hF hp hb hD).mono fun _ h => h.le)).trans_lt
      (by norm_num)

theorem lamzouri_sublog_transfer_limsup_lt (hF : ConreyStopLossHypothesis)
    (hp : CriticalLineProportionAtLeast (ThmD.HD 1))
    {b : ℝ} (hb : 0 < b) (hD : UniformSelbergDensity b)
    {u : ℝ → ℝ} (hu : ∀ᶠ T : ℝ in atTop, u T ≠ 0)
    (hw : Tendsto (fun T => |u T| / Real.log T) atTop (𝓝 0)) :
    limsup (fun T : ℝ => Real.log T * (‖ordinateSum T (u T) - landauSum T (u T)‖ / T) /
      (u T) ^ 2) atTop < 0.1256378085 := by
  have hlo : ∀ᶠ T : ℝ in atTop, 0 ≤ Real.log T *
      (‖ordinateSum T (u T) - landauSum T (u T)‖ / T) / (u T) ^ 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact div_nonneg (mul_nonneg (Real.log_pos hT).le
      (div_nonneg (norm_nonneg _) (zero_lt_one.trans hT).le)) (sq_nonneg _)
  apply lt_of_le_of_lt (b := (0.1256378081 : ℝ)) _ (by norm_num)
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlo)
  filter_upwards [lamzouri_eventually_sublog_transfer hF hp hb hD hw, hu,
    eventually_gt_atTop (1 : ℝ)] with T hT hneq h1
  exact (hT (u T) hneq (by rw [div_mul_cancel₀ _ (Real.log_pos h1).ne'])).le

#print axioms lamzouri_stopLoss_area_lt
#print axioms lamzouri_horizontalEnergy_limsup_lt
#print axioms lamzouri_sublog_transfer_limsup_lt

end RiemannResearch.Analysis.ActualZeroOrdinate
