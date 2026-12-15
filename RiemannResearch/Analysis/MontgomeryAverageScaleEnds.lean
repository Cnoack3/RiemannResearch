import RiemannResearch.Analysis.MontgomeryTwoScaleSqueeze
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryMiddleFujii
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomerySignedDyadicBounds
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.HighDilationBounds
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import Mathlib.Tactic

/-!
# End estimates for two consecutive integrated comparisons

For the unweighted test the upper end uses the logarithmic moment
assumption. For the test with a growing denominator both ends follow
from unconditional estimates already checked for the actual zeros.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open MontgomeryPrimeTrace MicroscopicSelbergPrimeTrace

open ActualZeroOrdinate ActualZeroCollisionCertificate

def scaledWindowError (w : ℝ → ℝ) (T r : ℝ) := windowError T r / (r*w r)

theorem scaledWindowError_small {w : ℝ → ℝ} (hw : ∀ r : ℝ, 0 < r → 1 ≤ w r)
    (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ, 0 < r → r ≤ b →
      ∀ᶠ T : ℝ in atTop, -ε ≤ scaledWindowError w T r := by
  have hz : Tendsto (fun r : ℝ => Real.pi^2/18*r^3) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).pow 3).const_mul (Real.pi^2/18)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (hz.eventually_le_const (half_pos he))
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro r hr hb
  have hu := h (show dist r 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_pos hr]; linarith)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_count_div_mainTerm.eventually_const_le (show 1-ε/2 < 1 by linarith)] with T ht hm
  have hN : Ncount 0 T ≤ actualCollision T := by
    rw [actualCollision_eq_count_add_excess]
    omega
  have hc : 1-ε/2 ≤ normalizedOrdinateCollision T :=
    hm.trans (div_le_div_of_nonneg_right (by exact_mod_cast hN) (unfoldedLength_pos ht).le)
  have hw' := hw r hr
  have hw0 := zero_lt_one.trans_le hw'
  rw [scaledWindowError,le_div_iff₀ (by positivity),windowError,
    unfoldedWindowEnergy_sub_sine_eq_collision_sub_deficit ht hr]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hr.le
  unfold normalizedOrdinateCollision at hc
  linarith only [hc,hu,integratedGapDeficit_cubic ht hr,mul_le_mul_of_nonneg_left hw' he.le]

theorem WindowLogBound.scaleEnds (hf : WindowLogBound) :
    ScaleEnds (scaledWindowError (fun _ => 1)) := by
  refine ⟨scaledWindowError_small (fun _ _ => le_rfl),?_⟩
  obtain ⟨C,hc,h⟩ := hf
  intro ε he
  have hl : Asymptotics.IsLittleO atTop Real.log (fun x : ℝ => x) := by
    simpa only [Real.rpow_one] using isLittleO_log_rpow_atTop (r := 1) zero_lt_one
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (hl.bound (show 0 < ε/(3*C) by positivity))
  refine ⟨max R 1,?_⟩
  intro r hr hb
  obtain ⟨ha,hb'⟩ := max_le_iff.mp hb
  have hl' : Real.log (r+2) ≤ ε/(3*C) * (r+2) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ r+2)] using
      hR (r+2) (by linarith)
  have he' : C * Real.log (r+2) ≤ ε*r := by
    refine (mul_le_mul_of_nonneg_left hl' hc.le).trans ?_
    calc
      _ ≤ C * (ε/(3*C) * (3*r)) := by gcongr; linarith
      _ = _ := by field_simp
  filter_upwards [h r hb'] with T hu
  rw [scaledWindowError,mul_one,div_le_iff₀ hr,windowError]
  linarith only [hu,he',(model_bounds hr.le).1]

/-- Constant up to any prescribed cutoff, then growing just faster than r. -/
def logWidthWeight (B r : ℝ) :=
  if r ≤ B then (1:ℝ) else (r/B)*(1+Real.log (r/B))

theorem logWidthWeight_ge_one {B : ℝ} (hb : 0 < B) (r : ℝ) (_hr : 0 < r) :
    1 ≤ logWidthWeight B r := by
  rw [logWidthWeight]
  split_ifs with h
  · exact le_rfl
  have hx : 1 ≤ r/B := (one_le_div hb).mpr (le_of_not_ge h)
  exact one_le_mul_of_one_le_of_one_le hx (le_add_of_nonneg_right (Real.log_nonneg hx))

theorem logWidthWeight_scaleEnds {B : ℝ} (hb : 0 < B) :
    ScaleEnds (scaledWindowError (logWidthWeight B)) := by
  refine ⟨scaledWindowError_small (logWidthWeight_ge_one hb),?_⟩
  obtain ⟨C,hc,h⟩ := windowRatio_uniform
  intro ε he
  have hlog : Tendsto (fun r : ℝ => Real.log (r/B)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hb)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hlog.eventually_ge_atTop (C*B/ε))
  refine ⟨max R (B+1),?_⟩
  intro r hr hx
  obtain ⟨ha,hb'⟩ := max_le_iff.mp hx
  have hw := zero_lt_one.trans_le (logWidthWeight_ge_one hb r hr)
  have he' : C*r^2 ≤ ε*(r*logWidthWeight B r) := by
    rw [logWidthWeight,if_neg (by linarith : ¬r ≤ B)]
    calc
      _ = ε*(r*((r/B)*(C*B/ε))) := by field_simp
      _ ≤ _ := by
        have h1 : C*B/ε ≤ 1+Real.log (r/B) := by linarith [hR r ha]
        gcongr
  filter_upwards [h] with T ht
  have hu := ht r (by linarith)
  rw [windowRatio,div_le_iff₀ (sq_pos_of_pos hr)] at hu
  rw [scaledWindowError,div_le_iff₀ (by positivity),windowError]
  linarith only [hu,he',(model_bounds hr.le).1,sq_nonneg r]

end RiemannResearch.Analysis.MontgomeryPositiveGap
