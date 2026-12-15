import RiemannResearch.Analysis.MontgomeryMiddleCriterion
import RiemannResearch.Analysis.MontgomeryMiddleAverage
import RiemannResearch.Analysis.MontgomeryMiddleInterval
import RiemannResearch.Analysis.MontgomeryPrimeQuinticContrast
import RiemannResearch.Analysis.SignedDyadicComparison
import RiemannResearch.Analysis.MontgomeryArgumentWindowVariance
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.HighDilationBounds
import RiemannResearch.Analysis.GLSSZeroCounts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Supply the large-width endpoint from the argument moment

Fujii's unconditional estimate, as stated in Goldston, Lee, Schettler
and Suriajaya, https://arxiv.org/pdf/2503.15449, Proposition 2 (5.6),
supplies the argument upper bound on paper. It is an explicit hypothesis
here. Only the middle-interval lower estimate remains after this input.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open MontgomeryPrimeTrace MicroscopicSelbergPrimeTrace ActualZeroCollisionCertificate
open ActualZeroOrdinate SignedDyadicComparison

def WindowLogBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ᶠ T : ℝ in atTop,
    unfoldedWindowEnergy T r ≤ r^2 + C * Real.log (r+2)

theorem FujiiArgumentIncrementUpper.windowLogBound (hf : FujiiArgumentIncrementUpper) :
    WindowLogBound := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C+1,by positivity,?_⟩
  intro r hr
  have hp := Real.log_pos (show 1 < r+2 by linarith)
  have ha := (unfoldedWindowEnergy_sub_sq_sub_pureArgument_tendsto
    (zero_le_one.trans hr)).eventually_lt_const hp
  filter_upwards [ha,h r hr] with T ha hb
  linarith only [ha,hb]

theorem WindowLogBound.middleAnchor (hf : WindowLogBound) : MiddleAnchor := by
  obtain ⟨C,hc,h⟩ := hf
  intro q hq ε he
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  have hl : Asymptotics.IsLittleO atTop Real.log (fun x : ℝ => x) := by
    simpa only [Real.rpow_one] using isLittleO_log_rpow_atTop (r := 1) zero_lt_one
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (hl.bound (show 0 < ε/(6*C) by positivity))
  have hw : Tendsto (fun n : ℕ => (2:ℝ)^n*q) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hr
  obtain ⟨n,hn⟩ := (hw.eventually_ge_atTop (max R 1)).exists
  let r := (2:ℝ)^n*q
  change max R 1 ≤ r at hn
  have hb := (le_max_right _ _).trans hn
  have ha := (le_max_left _ _).trans hn
  have hp := zero_lt_one.trans_le hb
  have hl' : Real.log (r+2) ≤ ε/(6*C) * (r+2) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ r+2)] using
      hR (r+2) (by linarith)
  have he' : C * Real.log (r+2) ≤ (ε/2)*r := by
    refine (mul_le_mul_of_nonneg_left hl' hc.le).trans ?_
    calc
      _ ≤ C * (ε/(6*C) * (3*r)) := by gcongr; linarith
      _ = _ := by field_simp; norm_num
  refine ⟨n,?_⟩
  filter_upwards [h r hb,eventually_gt_atTop (1:ℝ),
    tendsto_count_div_mainTerm.eventually_const_le (show 1-ε/2 < 1 by linarith)] with T hu ht hm
  have hN : Ncount 0 T ≤ actualCollision T := by
    rw [actualCollision_eq_count_add_excess]
    omega
  have hc0 : 1-ε/2 ≤ normalizedOrdinateCollision T :=
    hm.trans (div_le_div_of_nonneg_right (by exact_mod_cast hN)
      (div_nonneg (mul_nonneg (zero_lt_one.trans ht).le (Real.log_pos ht).le) (by positivity)))
  have hi := unfoldedWindowEnergy_sub_sine_eq_collision_sub_deficit ht hp
  change _ = r * (normalizedOrdinateCollision T - 1 - integratedGapDeficit T r) at hi
  change -ε ≤ integratedGapDeficit T r
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hi,hu,he',(model_bounds hp.le).1,mul_le_mul_of_nonneg_left hc0 hp.le]

theorem positiveGapPCC_iff_averagedMiddle (hf : FujiiArgumentIncrementUpper) :
    PositiveGapPCC ↔ AveragedMiddleLower := by
  rw [positiveGapPCC_iff_averagedMiddle_anchor, and_iff_left hf.windowLogBound.middleAnchor]

theorem positiveGapPCC_iff_middleLower (hf : FujiiArgumentIncrementUpper) :
    PositiveGapPCC ↔ MiddleLower := by
  rw [positiveGapPCC_iff_middleLower_anchor, and_iff_left hf.windowLogBound.middleAnchor]

theorem middleLower_iff_shellShortfall (hf : FujiiArgumentIncrementUpper) :
    MiddleLower ↔ Upper shellShortfall :=
  (positiveGapPCC_iff_middleLower hf).symm.trans positiveGapPCC_iff_shellShortfall

theorem pcc_and_counts_of_averagedMiddle (hf : FujiiArgumentIncrementUpper)
    (h : AveragedMiddleLower) : PositiveGapPCC ∧ GLSSCountAsymptotics := by
  have hp := (positiveGapPCC_iff_averagedMiddle hf).mpr h
  exact ⟨hp,glss_counts_of_positiveGapPCC hp hf⟩

end RiemannResearch.Analysis.MontgomeryPositiveGap
