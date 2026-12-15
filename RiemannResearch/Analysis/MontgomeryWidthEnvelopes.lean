import RiemannResearch.Analysis.MontgomeryWidthStopLoss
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
# End estimates for the actual signed comparison

The lower side uses the actual diagonal and quartic sine repulsion. The upper
side can use Fujii's logarithmic estimate (GLSS I, Proposition 2, (5.6),
https://arxiv.org/pdf/2503.15449) or a coefficient change above a chosen width.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MontgomeryWidthLoss MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroCollisionCertificate

theorem windowError_quartic : QuarticBound windowError := by
  refine ⟨Real.pi^2 / 18, by positivity, ?_⟩
  intro r hr ε he
  have hν : Tendsto (fun T => copyIntensity T) atTop (𝓝 1) := tendsto_count_div_mainTerm
  filter_upwards [eventually_gt_atTop (1:ℝ),
    hν.eventually_const_le (sub_lt_self 1 (div_pos he hr))] with T ht hm
  have hc : Ncount 0 T ≤ actualCollision T := by
    rw [actualCollision_eq_count_add_excess]
    omega
  have hv := hm.trans (div_le_div_of_nonneg_right
    (show (Ncount 0 T : ℝ) ≤ actualCollision T by exact_mod_cast hc) (unfoldedLength_pos ht).le)
  have h₁ := mul_le_mul_of_nonneg_left hv hr.le
  rw [mul_sub, mul_div_cancel₀ _ hr.ne'] at h₁
  rw [shortfall, windowError, unfoldedWindowEnergy_sub_sine_eq_collision_sub_deficit ht hr]
  apply max_le _ (by positivity)
  unfold unfoldedLength at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left (integratedGapDeficit_cubic ht hr) hr.le]

private theorem two_log_growth {r : ℝ} (hr : 0 < r) :
    2 * Real.log (2 * r + 2) + Real.log (4 * r + 2) ≤ 3 * Real.log (r + 2) + 4 := by
  have ha := Real.log_le_log (by positivity : 0 < 2 * r + 2)
    (by linarith : 2 * r + 2 ≤ 2 * (r + 2))
  have hb := Real.log_le_log (by positivity : 0 < 4 * r + 2)
    (by linarith : 4 * r + 2 ≤ 2 * (2 * r + 2))
  rw [Real.log_mul (by norm_num) (by positivity)] at ha hb
  linarith only [ha, hb, Real.log_two_lt_d9]

theorem log_control (hf : WindowLogBound) {b : ℝ} (hb : 0 ≤ b) (hb' : 3 * b < 8) :
    ∃ W d, UpperControl windowError (fun _ => b) W d := by
  obtain ⟨C, hc, hf⟩ := hf
  obtain ⟨D, hd, hd'⟩ := energy_envelope
  let δ := (8 - 3 * b) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  let K := 2 * D + (4 * b * C) / δ
  have hk : 2 * D ≤ K := le_add_of_nonneg_right (by positivity)
  have hk0 : 0 ≤ K := (by positivity : 0 ≤ 2 * D).trans hk
  refine ⟨fun r => K + C * Real.log (r + 2), (3 * b + δ) / 8, fun _ _ => hb, fun _ _ => hb'.le,
    ?_, ?_, by positivity,
    by unfold δ; linarith⟩
  · intro r hr
    have hcl := mul_nonneg hc.le (Real.log_nonneg (show 1 ≤ r + 2 by linarith))
    have hz := add_nonneg hk0 hcl
    have hs := (model_bounds hr.le).1
    rcases le_total 1 r with h|h
    · filter_upwards [hf r h] with T hu
      exact max_le (by unfold windowError; linarith only [hu, hs, hk0]) hz
    filter_upwards [hd' r hr.le] with T hu
    have hl := mul_le_mul_of_nonneg_left (show r + r^2 ≤ 2 by nlinarith) hd
    exact max_le (by unfold windowError; linarith only [hu, hl, hk, hcl, hs, sq_nonneg r]) hz
  · intro r hr
    have hx : 4 * b * C ≤ δ * K := by
      unfold K
      rw [mul_add, mul_div_cancel₀ _ hδ.ne']
      exact le_add_of_nonneg_left (by positivity)
    have hy := mul_le_mul_of_nonneg_left (two_log_growth hr) (mul_nonneg hb hc.le)
    have hz := mul_nonneg (mul_nonneg hδ.le hc.le) (Real.log_nonneg (show 1 ≤ r + 2 by linarith))
    linarith only [hx, hy, hz]

/-- The weaker unconditional moment estimate costs a factor of eight in
the positive allowance only above an arbitrary fixed cutoff. -/
def tailCoefficient (B b r : ℝ) := if r ≤ B then b else b / 8

theorem tail_control (B : ℝ) {b : ℝ} (hb : 0 ≤ b) (hb' : 3 * b < 8) :
    ∃ W d, UpperControl windowError (tailCoefficient B b) W d := by
  obtain ⟨C, hc, he⟩ := energy_envelope
  let δ := (8 - 3 * b) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  let K := 1 + 24 * b * B^2 / δ
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hk0 := one_pos.trans_le hk
  refine ⟨fun r => 2 * C * (K + r^2), (3 * b + δ) / 8, ?_, ?_, ?_, ?_, by positivity, by unfold δ; linarith⟩
  · intro r _
    unfold tailCoefficient
    split <;> positivity
  · intro r _
    unfold tailCoefficient
    split <;> linarith
  · intro r hr
    filter_upwards [he r hr.le] with T hu
    have hl := mul_le_mul_of_nonneg_left
      (show r + r^2 ≤ 2 * (K + r^2) by nlinarith [sq_nonneg (r - 1)]) hc
    unfold surplus windowError
    apply max_le _ (by positivity)
    linarith only [hu, hl, (model_bounds hr.le).1, sq_nonneg r]
  · intro r hr
    suffices h : tailCoefficient B b r * (2 * (K + (2 * r)^2) + (K + (4 * r)^2)) ≤
        (3 * b + δ) * (K + r^2) by
      linarith only [mul_le_mul_of_nonneg_left h hc]
    unfold tailCoefficient
    split_ifs with h
    · have hx : 24 * b * B^2 ≤ δ * K := by
        unfold K
        rw [mul_add, mul_div_cancel₀ _ hδ.ne']
        exact le_add_of_nonneg_left (by positivity)
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 2)
        (by positivity : 0 ≤ 24 * b)
      linarith only [hx, hh, show 0 ≤ (3 * b + δ) * r^2 by positivity]
    · linarith only [show 0 ≤ b * K by positivity, show 0 ≤ δ * (K + r^2) by positivity]

end RiemannResearch.Analysis.MontgomeryPrimeTrace
