import RiemannResearch.Analysis.DyadicPrimePeakProfile
import RiemannResearch.Analysis.ActualZeroAbelPairing
import Mathlib.Analysis.Complex.RealDeriv

/-! # The actual central dyadic Fourier wave
On (T,2T] the actual occurrence transform splits into the main box transform,
a fixed smooth Fourier transform, and the Abel transform of the count error.
The count-error bound is uniform over the entire real microscopic frequency line.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open ActualZeroOrdinate ActualZeroAbelPairing MontgomeryPrimeTrace IntegratedCountingPairing
open DyadicZeroWasserstein

def centralSlopeShape (y : ℝ) : ℂ :=
  ∫ s in (1:ℝ)..2, (Real.log (s/(2*Real.pi)):ℂ)*ZeroOrdinate.phase y s

def centralWave (T y : ℝ) : ℂ :=
  contourAmplitude T (y/T)/((T*Real.log T/(2*Real.pi):ℝ):ℂ)

private theorem phase_rescale {T : ℝ} (y t : ℝ) :
    ZeroOrdinate.phase (y/T) t = ZeroOrdinate.phase y (t/T) := by
  unfold ZeroOrdinate.phase
  push_cast
  congr 1
  ring

private theorem central_smooth_integral {T : ℝ} (hT : 0 < T) (y : ℝ) :
    (∫ t in T..2*T, (slope t:ℂ)*ZeroOrdinate.phase (y/T) t) =
      ((T/(2*Real.pi):ℝ):ℂ)*((Real.log T:ℂ)*dyadicPhaseShape y+centralSlopeShape y) := by
  have htr : T ≤ 2*T := by linarith
  have hπ : 0 < (2*Real.pi:ℝ) := by positivity
  let f := fun s : ℝ => (((Real.log T+Real.log (s/(2*Real.pi)))/(2*Real.pi):ℝ):ℂ)*ZeroOrdinate.phase y s
  have hsub : (∫ t in T..2*T, (slope t:ℂ)*ZeroOrdinate.phase (y/T) t) =
      (T:ℂ)*(∫ s in (1:ℝ)..2, f s) := by
    rw [show (∫ t in T..2*T, (slope t:ℂ)*ZeroOrdinate.phase (y/T) t) = ∫ t in T..2*T, f (t/T) by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le htr] at ht
      have ht' := hT.trans_le ht.1
      change ((Real.log (t/(2*Real.pi))/(2*Real.pi):ℝ):ℂ)*ZeroOrdinate.phase (y/T) t =
        (((Real.log T+Real.log ((t/T)/(2*Real.pi)))/(2*Real.pi):ℝ):ℂ)*ZeroOrdinate.phase y (t/T)
      rw [phase_rescale,Real.log_div ht'.ne' hπ.ne',
        Real.log_div (div_ne_zero ht'.ne' hT.ne') hπ.ne',Real.log_div ht'.ne' hT.ne']
      congr 2
      ring]
    rw [intervalIntegral.integral_comp_div f hT.ne']
    simp only [div_self hT.ne',mul_div_cancel_right₀ _ hT.ne',Complex.real_smul]
  have hphase : Continuous (ZeroOrdinate.phase y) := by unfold ZeroOrdinate.phase; fun_prop
  have hlog : ContinuousOn (fun s : ℝ => Real.log (s/(2*Real.pi))) (uIcc (1:ℝ) 2) := by
    apply (continuous_id.div_const _).continuousOn.log
    intro s hs
    rw [uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hs
    change s/(2*Real.pi) ≠ 0
    exact div_ne_zero (by linarith [hs.1]) hπ.ne'
  have hi := (Complex.continuous_ofReal.comp_continuousOn hlog).mul hphase.continuousOn
  rw [hsub]
  have hf (s : ℝ) : f s = (((2*Real.pi:ℝ):ℂ))⁻¹ *
      ((Real.log T:ℂ)*ZeroOrdinate.phase y s+(Real.log (s/(2*Real.pi)):ℂ)*ZeroOrdinate.phase y s) := by
    dsimp [f]
    push_cast
    ring
  simp_rw [hf]
  have hc1 : IntervalIntegrable (fun s => (Real.log T:ℂ)*ZeroOrdinate.phase y s) volume 1 2 :=
    (hphase.intervalIntegrable _ _).const_mul _
  have hc2 : IntervalIntegrable (fun s => (Real.log (s/(2*Real.pi)):ℂ)*ZeroOrdinate.phase y s) volume 1 2 :=
    hi.intervalIntegrable
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hc1 hc2,intervalIntegral.integral_const_mul]
  simp only [dyadicPhaseShape,centralSlopeShape,Complex.ofReal_div]
  ring

/-- Exact Abel remainder in actual inclusive counts, with both signed endpoints. -/
theorem central_abel_error {T : ℝ} (hT : 1 ≤ T) (y : ℝ) :
    contourAmplitude T (y/T) -
      ((T/(2*Real.pi):ℝ):ℂ)*((Real.log T:ℂ)*dyadicPhaseShape y+centralSlopeShape y) =
    abelPairing (fun t => (countError t:ℂ)) (ZeroOrdinate.phase (y/T)) (ordinateWaveDerivative (y/T)) T (2*T) := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have htr : T ≤ 2*T := by linarith
  let F := ZeroOrdinate.phase (y/T)
  let G := ordinateWaveDerivative (y/T)
  have hF : Continuous F := by
    change Continuous (ZeroOrdinate.phase (y/T))
    unfold ZeroOrdinate.phase
    fun_prop
  have hG : Continuous G := continuous_ordinateWaveDerivative _
  have hactual : contourAmplitude T (y/T) = abelPairing (fun t => (Ncount 0 t:ℂ)) F G T (2*T) := by
    rw [contourAmplitude,ordinateAbelAmplitude_primePrefix (by linarith : 1 ≤ 2*T),ordinateAbelAmplitude_primePrefix hT]
    exact (abelPairing_count_eq_actual_sum_sub hT0.le htr
      (fun t _ => hasDerivAt_ordinateWave _ t) (hG.intervalIntegrable _ _)).symm
  have hc : Continuous (fun t : ℝ => (countMain t:ℂ)) := Complex.continuous_ofReal.comp countMain_continuous
  have hsc := Complex.continuous_ofReal.comp_continuousOn (slope_continuous hT0)
  have hd (t : ℝ) (ht : t ∈ uIcc T (2*T)) :
      HasDerivAt (fun t : ℝ => (countMain t:ℂ)) (slope t:ℂ) t := by
    rw [uIcc_of_le htr] at ht
    exact (countMain_deriv (hT0.trans_le ht.1)).ofReal_comp
  have hs : abelPairing (fun t : ℝ => (countMain t:ℂ)) F G T (2*T) =
      ∫ t in T..2*T, (slope t:ℂ)*F t := by
    unfold abelPairing
    have hin : IntervalIntegrable (fun t : ℝ => (slope t:ℂ)) volume T (2*T) := by
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le htr]
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun t : ℝ => (countMain t:ℂ)) (v := F) (u' := fun t : ℝ => (slope t:ℂ)) (v' := G) hc.continuousOn hF.continuousOn
      (fun t ht => hd t (uIoo_subset_uIcc_self ht)) (fun t _ => hasDerivAt_ordinateWave _ t) hin (hG.intervalIntegrable _ _)]
    ring
  have hn : IntervalIntegrable (fun t : ℝ => (Ncount 0 t:ℂ)*G t) volume T (2*T) :=
    (count_mul_intervalIntegrable (by linarith : 0 ≤ 2*T) (hG.intervalIntegrable _ _)).mono_set
      (by rw [uIcc_of_le htr,uIcc_of_le (by linarith : 0 ≤ 2*T)]; exact Icc_subset_Icc hT0.le le_rfl)
  rw [← central_smooth_integral hT0 y,hactual,← hs]
  change abelPairing (fun t => (Ncount 0 t:ℂ)) F G T (2*T) -
    abelPairing (fun t : ℝ => (countMain t:ℂ)) F G T (2*T) = abelPairing (fun t => (countError t:ℂ)) F G T (2*T)
  unfold abelPairing countError
  push_cast
  simp_rw [sub_mul]
  have hmain : IntervalIntegrable (fun t : ℝ => (countMain t:ℂ)*G t) volume T (2*T) := (hc.mul hG).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hn hmain]
  ring

/-- Actual count fluctuation costs O((2+|y|)/T) after standard normalization,
uniformly in y. The separate smooth Fourier correction is exact. -/
theorem central_wave_uniform_error :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ y : ℝ,
      ‖centralWave T y-(dyadicPhaseShape y+centralSlopeShape y/(Real.log T:ℂ))‖ ≤ K*(2+|y|)/T := by
  obtain ⟨C,hC,hm⟩ := eventually_uniform_countError
  have hh : Tendsto (fun T : ℝ => 2*T) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  refine ⟨4*Real.pi*C,by positivity,?_⟩
  filter_upwards [hh.eventually hm,eventually_ge_atTop (2:ℝ)] with T ht hT
  intro y
  have hT0 : 0 < T := by linarith
  have hL := Real.log_pos (show 1 < T by linarith)
  have hπ : 0 < 2*Real.pi := by positivity
  have htr : T ≤ 2*T := by linarith
  let B := 2*C*Real.log T
  have hb (t : ℝ) (ht' : t ∈ Icc T (2*T)) : ‖(countError t:ℂ)‖ ≤ B := by
    have h := ht t ⟨hT0.le.trans ht'.1,ht'.2⟩
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hT0.ne'] at h
    rw [Complex.norm_real,Real.norm_eq_abs]
    have hsum := Real.log_le_log (by norm_num : (0:ℝ)<2) hT
    dsimp [B]
    nlinarith only [h,mul_nonneg hC (sub_nonneg.mpr hsum)]
  have hi : ‖∫ t in T..2*T, (countError t:ℂ)*ordinateWaveDerivative (y/T) t‖ ≤ B*|y| := by
    have hg (t : ℝ) (ht' : t ∈ uIoc T (2*T)) :
        ‖(countError t:ℂ)*ordinateWaveDerivative (y/T) t‖ ≤ B*(|y|/T) := by
      rw [uIoc_of_le htr] at ht'
      simp only [norm_mul,ordinateWaveDerivative,ZeroOrdinate.phase_norm,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
        mul_one,one_mul,abs_div,abs_of_pos hT0]
      exact mul_le_mul_of_nonneg_right (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb t ⟨ht'.1.le,ht'.2⟩) (by positivity)
    apply (intervalIntegral.norm_integral_le_of_norm_le_const hg).trans_eq
    rw [show 2*T-T=T by ring,abs_of_pos hT0]
    field_simp
  have hrem : ‖abelPairing (fun t => (countError t:ℂ)) (ZeroOrdinate.phase (y/T))
      (ordinateWaveDerivative (y/T)) T (2*T)‖ ≤ B*(2+|y|) := by
    unfold abelPairing
    apply (norm_sub_le _ _).trans
    apply le_trans (add_le_add (norm_sub_le _ _) hi)
    simp only [norm_mul,ZeroOrdinate.phase_norm,mul_one]
    linarith [hb T ⟨le_rfl,htr⟩,hb (2*T) ⟨htr,le_rfl⟩]
  let d : ℝ := T*Real.log T/(2*Real.pi)
  have hd : 0 < d := div_pos (mul_pos hT0 hL) hπ
  have he : centralWave T y-(dyadicPhaseShape y+centralSlopeShape y/(Real.log T:ℂ)) =
      abelPairing (fun t => (countError t:ℂ)) (ZeroOrdinate.phase (y/T))
        (ordinateWaveDerivative (y/T)) T (2*T)/(d:ℂ) := by
    rw [← central_abel_error (by linarith : 1≤T) y]
    unfold centralWave d
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hT0.ne',Complex.ofReal_ne_zero.mpr hL.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    <;> ring
  rw [he,norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le]
  apply (div_le_div_of_nonneg_right hrem hd.le).trans_eq
  dsimp [B,d]
  field_simp [hT0.ne',hL.ne',Real.pi_ne_zero]
  <;> ring

end RiemannResearch.Analysis.DyadicSignedPairRemainder
