/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandPlancherel
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.MontgomeryCenteredLogMeanSquare
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ZeroCount.Y

/-! # The continuous part of the signed contour has the flat spectrum to mean-square accuracy

On the positive height interval the gamma density plus the Euler density
differs from log t/(2π) by a bounded quantity. Integrating
(log t − log T)² costs at most 2T. The initial interval [0,1] is charged
separately. Plancherel transfers this estimate to a squared error after
division by D(T) of order 1/log² T, independent of the frequency band.
This provides a quantitative comparison without a zero moment hypothesis.
Sources are the vertical Stirling estimate, the absolute Dirichlet series
on Re s = 2 and the Fourier identity of `BandPlancherel`.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap ZeroOrdinate
  MontgomeryLogMeanSquare PrimeCountingWindow

theorem bandBulkDensity_sub_scale :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {t : ℝ}, 1 ≤ t → |bandBulkDensity t - unfoldingScale t| ≤ K := by
  obtain ⟨B,hB⟩ := gammaFacts.stirling
  let C := ‖deriv riemannZeta 2 / riemannZeta 2‖
  let c := Real.log (2*Real.pi)/(2*Real.pi)
  refine ⟨|B| + C / Real.pi + |c|, by dsimp only [C]; positivity, ?_⟩
  intro t ht
  have hp := zero_lt_one.trans_le ht
  let g := (1/(2*Real.pi))*Real.log (t/(2*Real.pi))
  have h₁ : |mu t - g| ≤ |B| := by
    have h := hB t (by rwa [abs_of_pos hp])
    rw [abs_of_pos hp] at h
    exact h.trans ((div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (div_le_self (abs_nonneg _) (one_le_pow₀ ht)))
  have h₂ : |(rightLogDerivative t).re / Real.pi| ≤ C/Real.pi := by
    rw [abs_div, abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right
      ((Complex.abs_re_le_norm _).trans (XiPrime.ZeroCount.norm_logDeriv_zeta_two_le t))
      Real.pi_pos.le
  have he : g = unfoldingScale t - c := by
    dsimp only [g, c, unfoldingScale]
    rw [Real.log_div hp.ne' (by positivity)]
    ring
  rw [he, abs_le] at h₁
  rw [abs_le] at h₂
  unfold bandBulkDensity
  exact abs_le.mpr ⟨by linarith only [h₁.1, h₂.1, le_abs_self c],
    by linarith only [h₁.2, h₂.2, neg_le_abs c]⟩

private theorem log_diff_integral {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in (1 : ℝ)..T, (Real.log t - Real.log T)^2) ≤ 2*T := by
  let k := Real.log T
  have hd (t : ℝ) (ht : t ∈ uIcc (1:ℝ) T) :
      HasDerivAt (centeredLogSquarePrimitive k) ((Real.log t-k)^2) t := by
    rw [uIcc_of_le hT] at ht
    have hp : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
    have h := (Real.hasDerivAt_log hp).sub_const k
    have hb := (hasDerivAt_id t).mul (((h.pow 2).sub (h.const_mul 2)).add_const 2)
    convert hb using 1 <;> first | rfl |
      (simp only [Pi.sub_apply, Pi.pow_apply, id_eq]; field_simp [hp]; ring)
  have hc : ContinuousOn Real.log (uIcc (1:ℝ) T) := by
    rw [uIcc_of_le hT]
    exact fun t ht => (Real.continuousAt_log (zero_lt_one.trans_le ht.1).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((hc.sub continuousOn_const).pow 2).intervalIntegrable)]
  simp only [centeredLogSquarePrimitive, k, sub_self, Real.log_one]
  nlinarith only [sq_nonneg (Real.log T + 1)]

theorem bandBulkDensity_flat_square :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 1 ≤ T →
      (∫ t in (1:ℝ)..T, (bandBulkDensity t - unfoldingScale T)^2) ≤ C*T := by
  obtain ⟨K,hK,h⟩ := bandBulkDensity_sub_scale
  refine ⟨2*K^2 + 4, by positivity, ?_⟩
  intro T hT
  have hc : ContinuousOn Real.log (uIcc (1:ℝ) T) := by
    rw [uIcc_of_le hT]
    exact fun t ht => (Real.continuousAt_log (zero_lt_one.trans_le ht.1).ne').continuousWithinAt
  have hi : IntervalIntegrable (fun t : ℝ => 2*(Real.log t - Real.log T)^2) volume 1 T :=
    (continuousOn_const.mul ((hc.sub continuousOn_const).pow 2)).intervalIntegrable
  have hh : (∫ t in (1:ℝ)..T, (bandBulkDensity t - unfoldingScale T)^2) ≤
      (∫ t in (1:ℝ)..T, 2*K^2 + 2*(Real.log t - Real.log T)^2) := by
    apply intervalIntegral.integral_mono_on hT
      (((continuous_bandBulkDensity.sub continuous_const).pow 2).intervalIntegrable 1 T)
      (intervalIntegrable_const.add hi)
    intro t ht
    change (bandBulkDensity t - unfoldingScale T)^2 ≤ _
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (h ht.1) 2
    rw [sq_abs] at h₁
    have h₂ : (unfoldingScale t - unfoldingScale T)^2 ≤ (Real.log t - Real.log T)^2 := by
      unfold unfoldingScale
      rw [← sub_div, div_pow]
      exact div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith [Real.pi_gt_three]))
    nlinarith only [h₁, h₂, sq_nonneg (bandBulkDensity t - 2*unfoldingScale t + unfoldingScale T)]
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul] at hh
  nlinarith only [hh, log_diff_integral hT, sq_nonneg K]

theorem continuous_bandTransform {f : ℝ → ℝ} (hf : Continuous f) (a b T : ℝ) :
    Continuous (bandTransform f a b T) := by
  unfold bandTransform
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold ZeroOrdinate.phase
  fun_prop

def bandBulkFlatError (T α : ℝ) : ℂ :=
  bandTransform bandBulkDensity 1 T T α - flatBandAmplitude T α

theorem continuous_bandBulkFlatError (T : ℝ) : Continuous (bandBulkFlatError T) :=
  (continuous_bandTransform continuous_bandBulkDensity 1 T T).sub (continuous_flatBandAmplitude T)

private theorem bandBulkFlatError_eq (T α : ℝ) :
    bandBulkFlatError T α =
      bandTransform (fun t => bandBulkDensity t - unfoldingScale T) 1 T T α -
        bandTransform (fun _ => unfoldingScale T) 0 1 T α := by
  let p := ZeroOrdinate.phase (α * Real.log T)
  have hc : Continuous p := by unfold p ZeroOrdinate.phase; fun_prop
  have h₁ : IntervalIntegrable (fun t => p t * (bandBulkDensity t : ℂ)) volume 1 T :=
    (hc.mul (Complex.continuous_ofReal.comp continuous_bandBulkDensity)).intervalIntegrable _ _
  have hi (a b : ℝ) : IntervalIntegrable (fun t => p t * (unfoldingScale T : ℂ)) volume a b :=
    (hc.mul continuous_const).intervalIntegrable a b
  dsimp only [p] at hi h₁
  unfold bandBulkFlatError bandTransform flatBandAmplitude
  simp only [Complex.ofReal_sub, mul_sub]
  rw [intervalIntegral.integral_sub h₁ (hi 1 T),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 T)]
  ring

private theorem unfoldingScale_sq_le {T : ℝ} (hT : 1 ≤ T) : unfoldingScale T ^ 2 ≤ 4*T := by
  have hp := zero_lt_one.trans_le hT
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at hs
  have hlog : Real.log T ≤ 2*Real.sqrt T := by linarith
  have h := pow_le_pow_left₀ (Real.log_nonneg hT) hlog 2
  rw [mul_pow, Real.sq_sqrt hp.le] at h
  unfold unfoldingScale
  rw [div_pow]
  have hπ : 1 ≤ (2*Real.pi)^2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  exact (div_le_self (sq_nonneg _) hπ).trans (by linarith)

theorem bandBulkFlat_error_integral :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T B : ℝ}, 1 < T → 0 ≤ B →
      (∫ α in (-B)..B, ‖bandBulkFlatError T α‖^2) / flatBandMass T ≤ C / Real.log T ^ 2 := by
  obtain ⟨K,hK,hk⟩ := bandBulkDensity_flat_square
  refine ⟨2*(K+4)*(2*Real.pi)^2, by positivity, ?_⟩
  intro T B hT hB
  let f := fun t => bandBulkDensity t - unfoldingScale T
  let g := fun _ : ℝ => unfoldingScale T
  let X := bandTransform f 1 T T
  let Y := bandTransform g 0 1 T
  have hf : Continuous f := continuous_bandBulkDensity.sub continuous_const
  have hg : Continuous g := continuous_const
  have hx : IntervalIntegrable (fun α => ‖X α‖^2) volume (-B) B :=
    ((continuous_bandTransform hf 1 T T).norm.pow 2).intervalIntegrable (μ := volume) (-B) B
  have hy : IntervalIntegrable (fun α => ‖Y α‖^2) volume (-B) B :=
    ((continuous_bandTransform hg 0 1 T).norm.pow 2).intervalIntegrable (μ := volume) (-B) B
  have he : (∫ α in (-B)..B, ‖bandBulkFlatError T α‖^2) ≤
      (∫ α in (-B)..B, 2*(‖X α‖^2+‖Y α‖^2)) := by
    apply intervalIntegral.integral_mono_on (neg_le_self hB)
      (((continuous_bandBulkFlatError T).norm.pow 2).intervalIntegrable _ _)
      ((hx.add hy).const_mul 2)
    intro α _
    change ‖bandBulkFlatError T α‖^2 ≤ 2*(‖X α‖^2+‖Y α‖^2)
    rw [bandBulkFlatError_eq]
    change ‖X α - Y α‖^2 ≤ 2*(‖X α‖^2+‖Y α‖^2)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (X α) (Y α)) 2,
      sq_nonneg (‖X α‖-‖Y α‖)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hx hy] at he
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hu := (bandTransform_energy_le_of_continuous hf hT.le hT hB).trans
    (div_le_div_of_nonneg_right (hk hT.le) hs.le)
  have hv := bandTransform_energy_le_of_continuous hg (a := 0) (b := 1) zero_le_one hT hB
  have hv' : (∫ α in (-B)..B, ‖Y α‖^2) ≤ (4*T)/unfoldingScale T := by
    refine hv.trans (div_le_div_of_nonneg_right ?_ hs.le)
    simpa [g] using unfoldingScale_sq_le hT.le
  have hsum := he.trans (mul_le_mul_of_nonneg_left (add_le_add hu hv') (by norm_num))
  apply (div_le_div_of_nonneg_right hsum (flatBandMass_pos hT).le).trans_eq
  change (2*(K*T/unfoldingScale T + 4*T/unfoldingScale T))/flatBandMass T = _
  unfold unfoldingScale flatBandMass
  field_simp [(Real.log_pos hT).ne', (zero_lt_one.trans hT).ne', Real.pi_ne_zero]

end RiemannResearch.Analysis.MontgomeryPrimeTrace
