import RiemannResearch.RH.ParetoPalmMultipleQuartic
import RiemannResearch.RH.ParetoComplexClassRowBound
import RiemannResearch.RH.ParetoResiduePalmUniform
import RiemannResearch.RH.ParetoLCMPalmBounds
import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Numerical thresholds for multiplicity in the running-LCM chart

Source: the user's fixed-window argument and the strip estimates of
8afe1530. Integration starts at zero and retains the entire monomial
remainder. Only the explicitly displayed auxiliary error involves height.
No legal lower bound or polynomial-mode limit is assumed.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.RH.Pareto.SparseComposite
open QFullDivisorProjection ResidueMellin
open MellinFrequency (criticalPoint)

/-- A quadratic lower bound on the entire prescribed window. -/
theorem reducedSine_smallWindow_lower {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1 / 64) :
    3*x^2 ≤ 1 - Real.sinc (Real.pi*x)^2 := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp
  let u := Real.pi*x
  have hu : 0 < u := mul_pos Real.pi_pos h
  have hu' : u ≤ 1/16 :=
    (mul_le_mul_of_nonneg_left hb Real.pi_pos.le).trans (by linarith [Real.pi_lt_four])
  have hu2 := pow_le_pow_left₀ hu.le hu' 2
  have hi : Real.sinc u ≤ 1 - 33/200*u^2 := by
    rw [Real.sinc_of_ne_zero hu.ne', div_le_iff₀ hu]
    have h5 := RiemannResearch.Analysis.SinePalmGapBlockSieve.sin_le_quintic hu.le
    nlinarith only [h5, mul_le_mul_of_nonneg_left hu2 (show 0 ≤ u^3 by positivity),
      show 0 ≤ u^3 by positivity]
  have hlo : 0 ≤ Real.sinc u := by
    rw [Real.sinc_of_ne_zero hu.ne']
    apply div_nonneg _ hu.le
    nlinarith only [Real.sin_ge_sub_cube hu.le, mul_le_mul_of_nonneg_left hu2 hu.le, hu]
  have hq : 8/25 * u^2 ≤ 1 - Real.sinc u ^ 2 := by
    nlinarith only [pow_le_pow_left₀ hlo hi 2, mul_le_mul_of_nonneg_left hu2 (sq_nonneg u),
      sq_nonneg u]
  apply le_trans _ hq
  dsimp [u]
  rw [mul_pow]
  have hp : 3 ≤ 8/25 * Real.pi^2 := by nlinarith [Real.pi_gt_d2]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (sq_nonneg x)

private theorem palm_diag_lower {N : ℕ} {c b x : ℝ}
    (hL : 1 ≤ Real.log ((N : ℝ) + 1)) (hx : |x| ≤ b)
    (he : residueWindowError N c b ≤ 1 / 2) :
    1 - Real.sinc (Real.pi*x)^2 - 8*residueWindowError N c b ≤
      (palmAtOrigin (unfoldedResidueKernel N c) x x).re := by
  have h (u v : ℝ) :
      Tendsto (fun j : ℕ => unfoldedResidueKernel j 0 u v) atTop (𝓝 (residueSine u v)) :=
    unfoldedResidueKernel_tendsto id tendsto_id 0 u v
  have hp : Tendsto (fun j : ℕ => palmAtOrigin (unfoldedResidueKernel j 0) x x)
      atTop (𝓝 (palmAtOrigin residueSine x x)) :=
    (h x x).sub (((h x 0).mul (h 0 x)).div (h 0 0) (by simp))
  have hid := tendsto_nhds_unique hp
    (unfoldedResidueKernel_palm_diag_tendsto id tendsto_id 0 x)
  have hb := unfoldedPalm_window_error hL hx hx he
  rw [hid] at hb
  have hu := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hb)
  rw [Complex.sub_re, Complex.ofReal_re] at hu
  linarith only [hu]

private theorem integrate_monomial {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (∫ x in Icc 0 b, x^n) = b^(n+1) / ((n : ℝ) + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb, integral_pow]
  simp

private theorem integrate_floor {b : ℝ} (hb : 0 ≤ b) (K E : ℝ) (n : ℕ) :
    (∫ x in Icc 0 b, 3*x^2 - K*x^n - 8*E) =
      b^3 - K * (b^(n+1)/((n : ℝ) + 1)) - 8*b*E := by
  have hu : IntegrableOn (fun x : ℝ => 3*x^2) (Icc 0 b) :=
    (show Continuous (fun x : ℝ => 3*x^2) by fun_prop).continuousOn.integrableOn_Icc
  have hv : IntegrableOn (fun x : ℝ => K*x^n) (Icc 0 b) :=
    (show Continuous (fun x : ℝ => K*x^n) by fun_prop).continuousOn.integrableOn_Icc
  have hw : IntegrableOn (fun _ : ℝ => 8*E) (Icc 0 b) :=
    continuous_const.continuousOn.integrableOn_Icc
  have huv : IntegrableOn (fun x : ℝ => 3*x^2 - K*x^n) (Icc 0 b) := hu.sub hv
  rw [integral_sub huv hw, integral_sub hu hv, integral_const_mul, integral_const_mul,
    integrate_monomial hb, integrate_monomial hb, setIntegral_const, Real.volume_real_Icc_of_le hb,
    sub_zero, smul_eq_mul]
  norm_num <;> ring

/-- A finite-stage bound for every multiplicity. Integration uses the
subwindow [0,b]. The rest of [0,1 / 64] contributes a nonnegative trace. -/
theorem lcmPalmDeficit_jet_bound {j m : ℕ} {c b : ℝ}
    (hm : ((m + 1 : ℕ) : ENat) ≤ analyticOrderAt riemannZeta (criticalPoint c))
    (hb : 0 ≤ b) (hb' : b ≤ 1 / 64)
    (hL : 4 ≤ Real.log ((compositeIndex j : ℝ) + 1))
    (he : residueWindowError (compositeIndex j) c b ≤ 1 / 2) :
    b^3 - 784*(13/2)^(2*(m + 1)) * (b^(2*(m + 1)+1)/((↑(2*(m + 1) : ℕ) : ℝ) + 1))
      - 8*b*residueWindowError (compositeIndex j) c b ≤
      lcmPalmDeficit j c (Icc 0 (1 / 64)) := by
  have hz : riemannZeta (criticalPoint c) = 0 := by
    apply apply_eq_zero_of_analyticOrderAt_ne_zero
    exact (lt_of_lt_of_le (by positivity : (0 : ENat) < ↑(m + 1 : ℕ)) hm).ne'
  let n := 2*(m + 1)
  let K : ℝ := 784 * (13/2)^n
  let E := residueWindowError (compositeIndex j) c b
  have hL' : 1 ≤ Real.log ((compositeIndex j : ℝ) + 1) := by linarith
  have hR : 2*Real.pi*(2/13) ≤ 1 := by linarith [Real.pi_lt_d2]
  have hRL : 2*Real.pi*(2/13) ≤ Real.log ((compositeIndex j : ℝ) + 1)/4 := by linarith
  change b^3 - K * (b^(n+1)/((n : ℝ) + 1)) - 8*b*E ≤ _
  rw [← integrate_floor hb K E n]
  apply le_trans (b := lcmPalmDeficit j c (Icc 0 b))
  · refine setIntegral_mono_on
      ((show Continuous (fun x : ℝ => 3*x^2 - K*x^n - 8*E) by
        fun_prop).continuousOn.integrableOn_Icc)
      (((continuous_unfoldedPalm_diag _ _).sub
        (continuous_legalQuotientDiagonal _ _)).continuousOn.integrableOn_Icc)
      measurableSet_Icc ?_
    intro x hx
    have hx' : |x| ≤ b := by rw [abs_of_nonneg hx.1]; exact hx.2
    have hq := reducedSine_smallWindow_lower hx.1 (hx.2.trans hb')
    have hp := palm_diag_lower hL' hx' he
    have hd : legalQuotientDiagonal (compositeIndex j) c x ≤ K*x^n := by
      refine (legal_diagonal_of_mellin_jets hL' hR hRL hm
        (hx'.trans_lt (by linarith : b < 2/13))).trans_eq ?_
      rw [abs_of_nonneg hx.1, show x / (2/13) = 13/2*x by ring, mul_pow]
      unfold K n
      ring
    dsimp only [E]
    linarith only [hd, hp, hq]
  · have hi : Icc 0 b ⊆ Icc (0 : ℝ) (1 / 64) := Icc_subset_Icc le_rfl hb'
    exact setIntegral_mono_set
      (((continuous_unfoldedPalm_diag _ _).sub
        (continuous_legalQuotientDiagonal _ _)).continuousOn.integrableOn_Icc)
      (Eventually.of_forall fun x =>
        sub_nonneg.mpr (legal_le_palm_diagonal hz (compositeIndex j) x))
      (Eventually.of_forall fun x => @hi x)

/-- One numerical threshold for every multiple critical anchor. -/
theorem lcmPalmDeficit_multiple_threshold {j : ℕ} {c : ℝ}
    (hm : 2 ≤ analyticOrderAt riemannZeta (criticalPoint c))
    (hL : 4 ≤ Real.log ((compositeIndex j : ℝ) + 1))
    (he : residueWindowError (compositeIndex j) c (1 / 1024) ≤ 1 / 2 ^ 26) :
    1 / 2 ^ 31 ≤ lcmPalmDeficit j c (Icc 0 (1 / 64)) := by
  refine le_trans ?_ (lcmPalmDeficit_jet_bound (m := 1) (c := c) (b := 1 / 1024)
    (by simpa using hm) (by norm_num) (by norm_num) hL (he.trans (by norm_num)))
  norm_num at he ⊢
  linarith only [he]

/-- For order at least three the same method can use the whole window. -/
theorem lcmPalmDeficit_triple_threshold {j : ℕ} {c : ℝ}
    (hm : 3 ≤ analyticOrderAt riemannZeta (criticalPoint c))
    (hL : 4 ≤ Real.log ((compositeIndex j : ℝ) + 1))
    (he : residueWindowError (compositeIndex j) c (1 / 64) ≤ 1 / 2 ^ 18) :
    1 / 2 ^ 20 ≤ lcmPalmDeficit j c (Icc 0 (1 / 64)) := by
  refine le_trans ?_ (lcmPalmDeficit_jet_bound (m := 2) (c := c) (b := 1 / 64)
    (by simpa using hm) (by norm_num) le_rfl hL (he.trans (by norm_num)))
  norm_num at he ⊢
  linarith only [he]

/-- A sufficient log-period condition uniform over all anchors up to height T. -/
theorem lcmPalmDeficit_height_threshold {j : ℕ} {c T : ℝ} (hc : |c| ≤ T)
    (hm : 2 ≤ analyticOrderAt riemannZeta (criticalPoint c))
    (hL : 45 * 2^26 * (1 + T + Real.pi / 512) ≤ Real.log ((compositeIndex j : ℝ) + 1)) :
    1 / 2 ^ 31 ≤ lcmPalmDeficit j c (Icc 0 (1 / 64)) := by
  have ht := (abs_nonneg c).trans hc
  have hl : 4 ≤ Real.log ((compositeIndex j : ℝ) + 1) := by linarith [Real.pi_pos]
  apply lcmPalmDeficit_multiple_threshold hm hl
  rw [residueWindowError, div_le_iff₀ (by linarith : 0 < Real.log ((compositeIndex j : ℝ) + 1))]
  refine (mul_le_mul_of_nonneg_right criticalHeightConstant_le (by positivity)).trans ?_
  linarith only [hL, hc]

/-- The stage is eventually sufficient for an arbitrary sublogarithmic
schedule of anchors. The implication tests multiplicity stage by stage. -/
theorem lcmPalmDeficit_eventually_uniform {c : ℕ → ℝ}
    (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((compositeIndex j : ℝ) + 1))
      atTop (𝓝 0)) :
    ∀ᶠ j in atTop, 2 ≤ analyticOrderAt riemannZeta (criticalPoint (c j)) →
      1 / 2 ^ 31 ≤ lcmPalmDeficit j (c j) (Icc 0 (1 / 64)) := by
  have hl : Tendsto (fun j => Real.log ((compositeIndex j : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_mono (fun j => show (compositeIndex j : ℝ) ≤
        (compositeIndex j : ℝ) + 1 by linarith)
        (tendsto_natCast_atTop_atTop.comp compositeIndex_tendsto))
  have he := residueWindowError_tendsto compositeIndex_tendsto hc (1 / 1024)
  filter_upwards [hl.eventually (eventually_ge_atTop (4:ℝ)),
    he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2 ^ 26))] with j hj he'
  intro hm
  exact lcmPalmDeficit_multiple_threshold hm hj he'.le

/-- Cofinal strict smallness suffices. No trace limit is required. -/
theorem critical_simple_of_frequently_below_threshold {c : ℝ}
    (hz : riemannZeta (criticalPoint c) = 0)
    (hh : ∃ᶠ j in atTop, lcmPalmDeficit j c (Icc 0 (1 / 64)) < 1 / 2 ^ 31) :
    analyticOrderAt riemannZeta (criticalPoint c) = 1 := by
  apply le_antisymm
  · apply ENat.lt_two_iff.mp
    apply lt_of_not_ge
    intro hm
    have he := lcmPalmDeficit_eventually_uniform (c := fun _ => c)
      (fixedCenter_sublog compositeIndex_tendsto c)
    obtain ⟨j, hj, h⟩ := (hh.and_eventually he).exists
    exact (not_lt_of_ge (h hm)) hj
  · apply Order.one_le_iff_ne_zero.mpr
    exact analyticOrderAt_ne_zero.mpr
      ⟨Zeta23.riemannZeta_analyticOnNhd_compl_one _ (MellinFrequency.criticalPoint_ne_one c), hz⟩

end RiemannResearch.RH.Pareto.SparseComposite
