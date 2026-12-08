/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualOrdinateAngularLaw
import RiemannResearch.Analysis.ActualScaledAngularIntervals
import RiemannResearch.Analysis.ActualZeroAbelPairing
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.SpectralDerivativePairing
import RiemannResearch.Probability.CompactMomentConvergence
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equidistribution of actual zeta ordinates at inverse-logarithmic scale

The empirical law counts every positive zero ordinate with analytic multiplicity.
Abel summation uses the actual gamma density and the unconditional Backlund
discrepancy bound, then bounds each Fourier mode of frequency k/log T.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate ActualZeroDiscrepancy ActualZeroAbelPairing
open IntegratedCountingPairing SpectralDerivativePairing

private def phaseDeriv (u t : ℝ) : ℂ := ((u : ℂ) * Complex.I) * phase u t

private theorem continuous_phase (u : ℝ) : Continuous (phase u) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_phase u t).continuousAt

private theorem continuous_phaseDeriv (u : ℝ) : Continuous (phaseDeriv u) :=
  continuous_const.mul (continuous_phase u)

private theorem smoothCount_complex_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x => (smoothCount x : ℂ)) (mu t : ℂ) t := by
  have hc := RvM.mu_continuous gammaFacts
  have hd : HasDerivAt smoothCount (mu t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd

/-- The exact Fourier sum, with the discrepancy endpoint and signed
integral retained. The zero count includes multiplicity at the upper endpoint. -/
theorem ordinateSum_eq_gamma_phase_and_discrepancy {T : ℝ} (hT : 0 ≤ T) (u : ℝ) :
    ordinateSum T u = (∫ t in (0 : ℝ)..T, (mu t : ℂ) * phase u t) +
      (discrepancy T : ℂ) * phase u T -
      ∫ t in (0 : ℝ)..T, (discrepancy t : ℂ) * (((u : ℂ) * Complex.I) * phase u t) := by
  let f := phase u
  let g := phaseDeriv u
  let S := fun t => (smoothCount t : ℂ)
  have hf := continuous_phase u
  have hg := continuous_phaseDeriv u
  have hcS : Continuous S := Complex.continuous_ofReal.comp smoothCount_continuous
  have hcμ : Continuous (fun t => (mu t : ℂ)) :=
    Complex.continuous_ofReal.comp (RvM.mu_continuous gammaFacts)
  have hcount : (Ncount 0 (0 : ℝ) : ℂ) = 0 := by
    rw [count_eq_finite_steps (T := 0) le_rfl]
    apply Finset.sum_eq_zero
    intro ρ hρ
    exact (lt_irrefl 0 ((mem_cutoff.mp hρ).2.1.trans_le (mem_cutoff.mp hρ).2.2)).elim
  have habel := abelPairing_count_eq_actual_sum (F := f) (F₁ := g) hT
    (fun t _ => hasDerivAt_phase u t) (hg.intervalIntegrable 0 T)
  simp only [abelPairing, hcount, zero_mul, sub_zero] at habel
  have hmu : (∫ t in (0 : ℝ)..T, (mu t : ℂ) * f t) + (∫ t in (0 : ℝ)..T, S t * g t) =
      S T * f T := by
    have hi₁ : IntervalIntegrable (fun t => (mu t : ℂ) * f t) volume 0 T :=
      (hcμ.mul hf).intervalIntegrable _ _
    have hi₂ : IntervalIntegrable (fun t => S t * g t) volume 0 T :=
      (hcS.mul hg).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hi₁ hi₂]
    have hd (t : ℝ) : HasDerivAt (fun x => S x * f x)
        ((mu t : ℂ) * f t + S t * g t) t :=
      (smoothCount_complex_hasDerivAt t).mul (hasDerivAt_phase u t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (((hcμ.mul hf).add (hcS.mul hg)).intervalIntegrable _ _)]
    simp [S, smoothCount]
  have hd : (∫ t in (0 : ℝ)..T, (discrepancy t : ℂ) * g t) =
      (∫ t in (0 : ℝ)..T, (Ncount 0 t : ℂ) * g t) -
      (∫ t in (0 : ℝ)..T, S t * g t) := by
    simp only [discrepancy, Complex.ofReal_sub, Complex.ofReal_natCast, sub_mul]
    exact intervalIntegral.integral_sub
      (count_mul_intervalIntegrable hT (hg.intervalIntegrable 0 T))
      ((hcS.mul hg).intervalIntegrable 0 T)
  change ordinateSum T u = (∫ t in (0 : ℝ)..T, (mu t : ℂ) * f t) +
    (discrepancy T : ℂ) * f T - ∫ t in (0 : ℝ)..T, (discrepancy t : ℂ) * g t
  rw [hd, show ordinateSum T u = _ from habel.symm]
  rw [eq_sub_of_add_eq hmu, discrepancy, Complex.ofReal_sub, Complex.ofReal_natCast]
  change _ = _ + (((Ncount 0 T : ℂ) - S T) * f T) - _
  ring

private abbrev turn := 2 * Real.pi

private def logWeight (t : ℝ) : ℝ := Real.log (t + 1)

private theorem logWeight_continuousOn {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn logWeight (uIcc 0 T) := by
  rw [uIcc_of_le hT]
  exact (continuous_id.add continuous_const).continuousOn.log
    (fun t ht => by change t + 1 ≠ 0; linarith [ht.1])

private theorem gamma_logWeight_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → |mu t - logWeight t / turn| ≤ M := by
  obtain ⟨c, hc⟩ := gammaFacts.stirling
  let e := fun t => mu t - logWeight t / turn
  have hcLog : ContinuousOn logWeight (Icc (0 : ℝ) 1) := by
    rw [← uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    exact logWeight_continuousOn (by norm_num)
  have hcont : ContinuousOn (fun t => |e t|) (Icc 0 1) :=
    ((RvM.mu_continuous gammaFacts).continuousOn.sub (hcLog.div_const turn)).abs
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, le_rfl, by norm_num⟩) hcont
  have hp : 0 < turn := by positivity
  let B := (|Real.log turn| + Real.log 2) / turn
  have hB : 0 ≤ B := div_nonneg (add_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))) hp.le
  refine ⟨|e v| + (|c| + B), by positivity, fun t ht => ?_⟩
  by_cases ht₁ : t ≤ 1
  · exact (isMaxOn_iff.mp hv t ⟨ht, ht₁⟩).trans (le_add_of_nonneg_right (by positivity))
  have ht1 : 1 ≤ t := le_of_lt (lt_of_not_ge ht₁)
  have ht0 : 0 < t := by linarith
  have hsum : t + 1 ≤ 2 * t := by linarith
  have hlo : Real.log t ≤ logWeight t :=
    Real.log_le_log ht0 (by linarith)
  have hhi : logWeight t ≤ Real.log 2 + Real.log t := by
    have h := Real.log_le_log (show 0 < t + 1 by linarith) hsum
    rwa [Real.log_mul (by norm_num) ht0.ne'] at h
  have he : |mu t - Real.log (t / turn) / turn| ≤ |c| := by
    have h := hc t (by simpa only [abs_of_pos ht0] using ht1)
    rw [abs_of_pos ht0] at h
    have hd : c / t ^ 2 ≤ |c| :=
      (div_le_div_of_nonneg_right (le_abs_self c) (sq_nonneg t)).trans
        (div_le_self (abs_nonneg c) (one_le_pow₀ ht1))
    rw [show 1 / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) =
      Real.log (t / turn) / turn by dsimp [turn]; ring] at h
    exact h.trans hd
  have hlog : |Real.log (t / turn) / turn - logWeight t / turn| ≤ B := by
    rw [Real.log_div ht0.ne' hp.ne', ← sub_div, abs_div, abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    have hdiff : |Real.log t - logWeight t| ≤ Real.log 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
      linarith
    have h := abs_sub (Real.log t - logWeight t) (Real.log turn)
    rw [show Real.log t - logWeight t - Real.log turn =
      Real.log t - Real.log turn - logWeight t by ring] at h
    linarith only [h, hdiff]
  calc
    _ ≤ |mu t - Real.log (t / turn) / turn| +
        |Real.log (t / turn) / turn - logWeight t / turn| := abs_sub_le _ _ _
    _ ≤ |c| + B := add_le_add he hlog
    _ ≤ _ := le_add_of_nonneg_left (abs_nonneg _)

private theorem integral_logWeight {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, logWeight t) = (T + 1) * logWeight T - T := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun x => (x+1) * logWeight x - x) (logWeight t) t := by
    rw [uIcc_of_le hT] at ht
    have hne : t + 1 ≠ 0 := by linarith [ht.1]
    have h : HasDerivAt (fun x : ℝ => x + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hb : HasDerivAt logWeight (1 / (t+1)) t := h.log hne
    have he : 1 * logWeight t + (t+1) * (1 / (t+1)) - 1 = logWeight t := by
      field_simp [hne] <;> ring
    convert (h.mul hb).sub (hasDerivAt_id t) using 1 <;>
      first | rfl | exact he.symm | (funext x; rfl)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (logWeight_continuousOn hT).intervalIntegrable
  simpa [logWeight] using h

private theorem norm_integral_phase_le (T : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ‖∫ t in (0 : ℝ)..T, phase u t‖ ≤ 2 / |u| := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc 0 T) => hasDerivAt_phase u t)
    ((continuous_phaseDeriv u).intervalIntegrable 0 T)
  change (∫ t in (0 : ℝ)..T, ((u : ℂ) * Complex.I) * phase u t) = _ at he
  rw [intervalIntegral.integral_const_mul] at he
  have hn := congrArg norm he
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at hn
  apply (le_div_iff₀ (abs_pos.mpr hu)).mpr
  rw [mul_comm, hn]
  simpa only [phase_norm, one_add_one_eq_two] using norm_sub_le (phase u T) (phase u 0)

private theorem norm_gamma_phase_le {M T u : ℝ} (hT : 0 ≤ T) (hu : u ≠ 0)
    (hM : ∀ t : ℝ, 0 ≤ t → |mu t - logWeight t / turn| ≤ M) :
    ‖∫ t in (0 : ℝ)..T, (mu t : ℂ) * phase u t‖ ≤
      (M + 1 / turn) * T + (logWeight T / turn) * (2 / |u|) := by
  let D := logWeight T / turn
  have hp : 0 < turn := by positivity
  have hlog : 0 ≤ logWeight T := Real.log_nonneg (by linarith)
  have hD : 0 ≤ D := div_nonneg hlog hp.le
  have hμ := RvM.mu_continuous gammaFacts
  let f := fun t => ((mu t - D : ℝ) : ℂ) * phase u t
  have hf : Continuous f :=
    (Complex.continuous_ofReal.comp (hμ.sub continuous_const)).mul (continuous_phase u)
  have hd : (∫ t in (0 : ℝ)..T, (mu t : ℂ) * phase u t) =
      (∫ t in (0 : ℝ)..T, f t) + (D : ℂ) * ∫ t in (0 : ℝ)..T, phase u t := by
    have hi : IntervalIntegrable (fun t => (D : ℂ) * phase u t) volume 0 T :=
      (continuous_const.mul (continuous_phase u)).intervalIntegrable 0 T
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hf.intervalIntegrable 0 T) hi]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [f, Complex.ofReal_sub]
    ring
  have hrest : ‖∫ t in (0 : ℝ)..T, f t‖ ≤ (M + 1 / turn) * T := by
    apply (intervalIntegral.norm_integral_le_integral_norm hT).trans
    let G := fun t => M + (logWeight T - logWeight t) / turn
    have hG : IntervalIntegrable G volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      exact continuousOn_const.add
        ((continuousOn_const.sub (logWeight_continuousOn hT)).div_const turn)
    have hmo := intervalIntegral.integral_mono_on hT (hf.norm.intervalIntegrable 0 T) hG
      (fun t ht => ?_)
    · apply hmo.trans
      dsimp only [G]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((intervalIntegrable_const.sub (logWeight_continuousOn hT).intervalIntegrable).div_const _),
        intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
          (logWeight_continuousOn hT).intervalIntegrable, integral_logWeight hT]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      calc
        _ = M * T + (T - logWeight T) / turn := by ring
        _ ≤ _ := by
          have hh := div_le_div_of_nonneg_right (sub_le_self T hlog) hp.le
          linarith only [hh, show (M + 1 / turn) * T = M * T + T / turn by ring]
    · rw [show ‖f t‖ = |mu t - D| by
        dsimp only [f]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, phase_norm, mul_one]]
      have hmono : logWeight t ≤ logWeight T :=
        Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
      have hdif : |logWeight t / turn - D| = (logWeight T - logWeight t) / turn := by
        rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right hmono hp.le))]
        ring
      dsimp only [G]
      exact (abs_sub_le (mu t) (logWeight t / turn) D).trans
        (by rw [hdif]; exact add_le_add (hM t ht.1) le_rfl)
  rw [hd]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD]
  exact add_le_add hrest (mul_le_mul_of_nonneg_left (norm_integral_phase_le T hu) hD)

private theorem norm_ordinateSum_le_gamma_and_discrepancy {T C : ℝ} (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hB : ∀ t : ℝ, 0 ≤ t →
      |discrepancy t| ≤ C * (1 + Real.log (t + 4))) (u : ℝ) :
    ‖ordinateSum T u‖ ≤ ‖∫ t in (0 : ℝ)..T, (mu t : ℂ) * phase u t‖ +
      C * (1 + Real.log (T + 4)) * (1 + |u| * T) := by
  let E := C * (1 + Real.log (T + 4))
  have hdisc (t : ℝ) (ht : t ∈ Icc 0 T) : |discrepancy t| ≤ E := by
    have hlog : Real.log (t + 4) ≤ Real.log (T + 4) :=
      Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    exact (hB t ht.1).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) hC)
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := T) (C := E * |u|)
    (f := fun t => (discrepancy t : ℂ) * (((u : ℂ) * Complex.I) * phase u t))
    (by
      intro t ht
      rw [uIoc_of_le hT] at ht
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        phase_norm, mul_one]
      exact mul_le_mul_of_nonneg_right (hdisc t ⟨ht.1.le, ht.2⟩) (abs_nonneg u))
  rw [sub_zero, abs_of_nonneg hT] at hbound
  rw [ordinateSum_eq_gamma_phase_and_discrepancy hT]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) hbound).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, phase_norm, mul_one]
  change _ ≤ _ + E * (1 + |u| * T)
  have hlast := hdisc T ⟨hT, le_rfl⟩
  linarith only [hlast, show E * (1 + |u| * T) = E + E * |u| * T by ring]

/-- Every fixed nonzero mode has an order-T bound when the angular
frequency is divided by log T. -/
theorem eventually_norm_ordinateSum_inv_log_le {k : ℝ} (hk : k ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ‖ordinateSum T (k / Real.log T)‖ ≤ C * T := by
  obtain ⟨M, hM, hmu⟩ := gamma_logWeight_bound
  obtain ⟨C, hC, hdisc⟩ := exists_abs_discrepancy_le_log
  have hp : 0 < turn := by positivity
  have hk0 : 0 < |k| := abs_pos.mpr hk
  have hpow : Tendsto (fun T : ℝ => Real.log T ^ (2 : ℕ) / T) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (Real.tendsto_pow_log_div_pow_atTop 1 (2 : ℕ) (by norm_num))
  let D := M + 1 / turn + 4 / (turn * |k|) + 3 * C * (1 + |k|)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    hpow.eventually_le_const zero_lt_one] with T hT hL hpow
  let L := Real.log T
  let u := k / L
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < L := by change 0 < Real.log T; linarith
  have hu : u ≠ 0 := div_ne_zero hk hL0.ne'
  have hpow' : L ^ 2 ≤ T := by simpa [L] using (div_le_iff₀ hT0).mp hpow
  have hLt : L ≤ T := by dsimp [L]; linarith [Real.log_le_sub_one_of_pos hT0]
  have hlog (d : ℝ) (hd : 0 ≤ d) (hdT : d ≤ T) : Real.log (T+d) ≤ 2 * L := by
    have h := Real.log_le_log (show 0 < T+d by linarith) (show T+d ≤ 2*T by linarith)
    rw [Real.log_mul (by norm_num) hT0.ne'] at h
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ T by linarith)
    dsimp [L]
    linarith
  have hua : |u| = |k| / L := by
    change |k / L| = |k| / L
    rw [abs_div, abs_of_pos hL0]
  have hgamma : (logWeight T / turn) * (2 / |u|) ≤ (4 / (turn * |k|)) * T := by
    rw [hua]
    calc
      _ ≤ (2 * L / turn) * (2 / (|k| / L)) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hlog 1 (by norm_num) (by linarith)) hp.le) (by positivity)
      _ = (4 / (turn * |k|)) * L ^ 2 := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow' (by positivity)
  have herr : C * (1 + Real.log (T + 4)) * (1 + |u| * T) ≤
      (3 * C * (1 + |k|)) * T := calc
    _ ≤ (3 * C * L) * (1 + |u| * T) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ C * (3 * L) := mul_le_mul_of_nonneg_left
          (by linarith only [hlog 4 (by norm_num) hT, (show 1 ≤ L from hL)]) hC.le
        _ = _ := by ring
    _ = 3 * C * L + 3 * C * |k| * T := by rw [hua]; field_simp <;> ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hLt (show 0 ≤ 3 * C by positivity)
      linarith only [hh, show (3 * C * (1 + |k|)) * T = 3 * C * T + 3 * C * |k| * T by ring]
  change ‖ordinateSum T u‖ ≤ D * T
  calc
    _ ≤ ‖∫ t in (0 : ℝ)..T, (mu t : ℂ) * phase u t‖ + C * (1 + Real.log (T + 4)) *
          (1 + |u| * T) := norm_ordinateSum_le_gamma_and_discrepancy hT0.le hC.le hdisc u
    _ ≤ ((M + 1 / turn) * T + (4 / (turn * |k|)) * T) + (3 * C * (1 + |k|)) * T :=
      add_le_add ((norm_gamma_phase_le hT0.le hu hmu).trans (add_le_add le_rfl hgamma)) herr
    _ = _ := by dsimp [D]; ring

/-- Vanishing normalized Fourier modes at the moving inverse-logarithmic scale. -/
theorem tendsto_ordinateSum_inv_log_div_count {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun T : ℝ => ordinateSum T (k / Real.log T) / (Ncount 0 T : ℂ)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := eventually_norm_ordinateSum_inv_log_le hk
  obtain ⟨c, hc, hcN⟩ := exists_count_normalization
  apply squeeze_zero_norm' (a := fun T : ℝ => (K / c) / Real.log T)
  · filter_upwards [hbound, hcN, eventually_gt_atTop (1 : ℝ)] with T hbound hN hT
    have hT0 : 0 < T := by linarith
    have hL : 0 < Real.log T := Real.log_pos hT
    rw [norm_div, Complex.norm_natCast]
    calc
      _ ≤ K * T / (Ncount 0 T : ℝ) := div_le_div_of_nonneg_right hbound (by positivity)
      _ ≤ K * T / (c * T * Real.log T) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hN
      _ = _ := by field_simp
  · simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (K / c)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The actual angles γ/log T modulo 2π converge to Haar measure. -/
theorem tendsto_inverseLog_scaledAngularLaw_haar :
    Tendsto (fun T : ℝ => scaledAngularLaw (Real.log T)⁻¹ T) atTop (𝓝 angularHaar) := by
  apply ProbabilityMeasure.tendsto_of_dense_test_integrals fourier span_fourier_closure_eq_top
  intro k
  by_cases hk : k = 0
  · subst k
    simp
  have hi : (∫ x : OrdinateAngle, fourier k x ∂(angularHaar : Measure OrdinateAngle)) = 0 := by
    have h := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) k) 0
    simpa [fourierCoeff, angularHaar, Pi.single_apply, hk, Ne.symm hk] using h
  rw [hi]
  apply (tendsto_ordinateSum_inv_log_div_count (k := k) (by exact_mod_cast hk)).congr'
  filter_upwards [eventually_count_pos] with T hN
  rw [integral_fourier_scaledAngularLaw _ _ hN]
  simp only [div_eq_mul_inv]

/-- Star discrepancy tends to zero for the actual values
`fract (γ / (2 π log T))`, uniformly in the anchored endpoint. Each positive
zero up to T contributes its analytic multiplicity. -/
theorem eventually_uniform_inverseLog_fractional_zero_count {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      |((Finset.univ.filter fun c : Copies T =>
        Int.fract ((1 / (2 * Real.pi * Real.log T)) * c.1.1.im) < x).card : ℝ) /
        (Ncount 0 T : ℝ) - x| < ε := by
  apply eventually_uniform_fractional_zero_count_of_tendsto
    (α := fun T => 1 / (2 * Real.pi * Real.log T)) ?_ hε
  apply tendsto_inverseLog_scaledAngularLaw_haar.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have hlog := (Real.log_pos hT).ne'
  congr 1
  field_simp [Real.pi_ne_zero, hlog]

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.eventually_uniform_inverseLog_fractional_zero_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_uniform_inverseLog_fractional_zero_count

end RiemannResearch.Analysis.ActualZeroOrdinate
