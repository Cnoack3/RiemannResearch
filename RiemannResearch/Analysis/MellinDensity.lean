import RiemannResearch.Analysis.CompositeMellinTransfer
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic.GCongr
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uniform density transfer on the full Mellin band

This proves the deterministic density step of Notes 458 and 493 on every
moving frequency band. The arithmetic comparisons remain separate hypotheses.
-/

noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap ContDiff
open scoped Topology ComplexInnerProductSpace

namespace RiemannResearch.Analysis.CompositeMellinTransfer

/-- No GRH input is needed for this finite-X comparison of the two densities. -/
theorem density_pointwise (X : ℕ) (S : ℝ) (hx : 1 < (X : ℝ)) {v : ℝ}
    (hv : v ∈ Set.Icc 0 (Real.log 2)) :
    |density X S v - S * Real.exp v| ≤ 6 * |S| / Real.log X := by
  have hl := Real.log_pos hx
  have hv0 := hv.1
  have hv1 : v ≤ 1 := by linarith [hv.2, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hev : Real.exp v ≤ 2 := (Real.exp_le_exp.mpr hv.2).trans_eq (Real.exp_log (by norm_num))
  have hvx : (X : ℝ) ≤ X * Real.exp v + 2 := by
    nlinarith [Real.one_le_exp hv0]
  have hux : X * Real.exp v + 2 ≤ (X : ℝ) * 4 := by nlinarith
  have hp : 0 < (X : ℝ) := by linarith
  have hlo := Real.log_le_log hp hvx
  have hhi := Real.log_le_log (hp.trans_le hvx) hux
  rw [Real.log_mul hp.ne' (by norm_num)] at hhi
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  set L := Real.log X
  set b := Real.log (X * Real.exp v + 2)
  have hb : 0 < b := hl.trans_le hlo
  have hu : b - L ≤ 2 := by linarith
  have hd : 0 < (L + v) * b := by positivity
  have hnonneg : 0 ≤ (L+v)*b - L^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlo hl.le, mul_nonneg hv0 hb.le]
  have hnorm : ((L + v)*b - L^2) * L ≤ 3 * ((L + v) * b) := by
    calc
      _ = v * L * b + (b - L) * L^2 := by ring
      _ ≤ 1 * (L + v) * b + 2 * ((L + v) * b) := by
        apply add_le_add
        · gcongr
          linarith
        · exact mul_le_mul hu (by linarith) (sq_nonneg L) (by norm_num)
      _ = _ := by ring
  have heq : density X S v - S * Real.exp v =
      -(S * Real.exp v) * ((L + v) * b - L^2) / ((L + v) * b) := by
    change S * Real.exp v * L^2 / ((L+v)*b) - _ = _
    rw [div_sub' hd.ne']
    ring
  rw [heq, abs_div, abs_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg hnonneg, abs_of_pos hd, div_le_div_iff₀ hd hl]
  calc
    _ = |S| * Real.exp v * (((L+v)*b - L^2) * L) := by ring
    _ ≤ |S| * 2 * (3 * ((L + v) * b)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hev (abs_nonneg _)) hnorm
        (mul_nonneg hnonneg hl.le) (by positivity)
    _ = _ := by ring

open Real in
/-- The L² and pointwise Fourier transforms agree a.e. on L¹ ∩ L².
Compare their pairings against compactly supported smooth test functions. -/
theorem fourier_coe {f : ℝ → ℂ} (h : MemLp f 2) (h1 : Integrable f) :
    (fun x : ℝ => (𝓕 (h.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕 (h.toLp f))).locallyIntegrable (by norm_num)
  · have hc : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ h1
    exact hc.locallyIntegrable
  intro g hg hg'
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg'.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let ψ := hg₁.toSchwartzMap hg₂
  have e : ∫ x, 𝓕 ψ x • f x = ∫ x, ψ x • (𝓕 f) x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner ψ.integrable h1
  have v := congrArg (fun z : TemperedDistribution ℝ ℂ => z ψ)
    (Lp.fourier_toTemperedDistribution_eq (h.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at v
  have hi : ∫ x, 𝓕 ψ x • (h.toLp f) x = ∫ x, 𝓕 ψ x • f x := by
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with x hx using by rw [hx]
  simpa [ψ] using v.symm.trans (hi.trans e)

theorem l2_integral (μ : Measure ℝ) (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have e : (↑(‖f‖ ^ 2) : ℂ) = ⟪f, f⟫ := by rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
  rw [e, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem norm_fourier_integral {f : ℝ → ℂ} (h : MemLp f 2) (h1 : Integrable f) :
    (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  rw [← show (∫ x, ‖(𝓕 (h.toLp f)) x‖ ^ 2) = (∫ x, ‖𝓕 f x‖ ^ 2) by
        apply integral_congr_ae
        filter_upwards [fourier_coe h h1] with x hx using by rw [hx],
    ← l2_integral, Lp.norm_fourier_eq, l2_integral]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx using by rw [hx]

/- Switching a Bochner integral and pointwise evaluation directly in L² would
be invalid. Carry the wave in continuous functions on a compact interval first.
The clamping map only affects frequencies outside the restricted measure. -/
private abbrev Box (T : ℝ) := Set.Icc (-|T|) |T|
private def lap (T : ℝ) : C(ℝ, Box T) :=
  ⟨Set.projIcc _ _ (neg_le_self (abs_nonneg T)), continuous_projIcc⟩
private def packet (T : ℝ) : C(ℝ, C(Box T, ℂ)) :=
  ContinuousMap.curry (⟨fun x : ℝ × Box T => phase x.1 x.2,
    by unfold phase; fun_prop⟩ : C(ℝ × Box T, ℂ))

private instance finite_band (T : ℝ) : IsFiniteMeasure (band T) := by
  constructor
  rw [band, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

open scoped BoundedContinuousFunction in
private def pull (T : ℝ) : (Box T →ᵇ ℂ) →L[ℝ] (ℝ →ᵇ ℂ) where
  toFun k := k.compContinuous (lap T)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := BoundedContinuousFunction.continuous_compContinuous _

private def embed (T : ℝ) : C(Box T, ℂ) →L[ℝ] Space T :=
  (BoundedContinuousFunction.toLp 2 (band T) ℝ) ∘L
  (pull T) ∘L
  (ContinuousMap.linearIsometryBoundedOfCompact
    (Box T) ℂ ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private theorem embed_ae (T : ℝ) (k : C(Box T, ℂ)) :
    (embed T k : ℝ → ℂ) =ᵐ[band T] fun t => k (lap T t) := by
  let u := (pull T) (ContinuousMap.linearIsometryBoundedOfCompact (Box T) ℂ ℝ k)
  change (BoundedContinuousFunction.toLp 2 (band T) ℝ u : ℝ → ℂ) =ᵐ[band T] u
  exact BoundedContinuousFunction.coeFn_toLp 2 (band T) ℝ u

private theorem lap_ae (T : ℝ) : ∀ᵐ t ∂band T, (lap T t : ℝ) = t := by
  suffices h : ∀ᵐ t ∂volume.restrict (Set.Icc (-T) T), (lap T t : ℝ) = t by
    rw [ae_iff, band, Measure.smul_apply, ae_iff.mp h, smul_zero]
  filter_upwards [ae_restrict_mem (measurableSet_Icc (a := -T) (b := T))] with t ht
  have h : t ∈ Set.Icc (-|T|) |T| := ⟨(neg_le_neg (le_abs_self T)).trans ht.1,
      ht.2.trans (le_abs_self T)⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem (neg_le_self (abs_nonneg T)) h)

private theorem packet_eq (T v : ℝ) : embed T (packet T v) = wave T v := by
  apply Lp.ext
  filter_upwards [embed_ae T (packet T v), lap_ae T, (phase_mem T v).coeFn_toLp] with t ht hl hw
  rw [ht]
  change phase v (lap T t) = (wave T v) t
  rw [hl]
  exact hw.symm

open Real in
/-- The oscillatory kernel uses the positive phase, so the Fourier frequency
for mathlib's convention is `t / (-2 * π)`. -/
theorem transform_formula (T : ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 (log 2))) :
    (transform T f : ℝ → ℂ) =ᵐ[band T]
      fun t => 𝓕 ((Set.Icc 0 (log 2)).indicator (fun x => (f x : ℂ))) (t / (-2 * π)) := by
  have hi : IntegrableOn (fun v => f v • packet T v) (Set.Icc 0 (log 2)) :=
    (hf.smul (packet T).continuous.continuousOn).integrableOn_compact isCompact_Icc
  have h : transform T f =
      embed T (∫ v in Set.Icc (0:ℝ) (log 2), f v • packet T v) := by
    rw [← (embed T).integral_comp_comm hi]
    simp only [map_smul, packet_eq, transform]
  rw [h]
  filter_upwards [embed_ae T (∫ v in Set.Icc (0:ℝ) (log 2), f v • packet T v),
    lap_ae T] with t ht hl
  rw [ht, ContinuousMap.integral_apply hi, Real.fourier_real_eq_integral_exp_smul]
  simp only [← Set.indicator_smul, integral_indicator measurableSet_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v _
  change f v • phase v (lap T t) = _
  dsimp only
  rw [hl, phase, Complex.real_smul, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]
open Real in
/-- The Jacobian of the frequency change cancels the factor in `band`. -/
theorem band_energy (T : ℝ) (g : ℝ → ℝ) (hg : Integrable g) (hp : ∀ x, 0 ≤ g x) :
    (∫ t, g (t / (-2 * π)) ∂band T) ≤ ∫ t, g t := by
  have hpi : 0 < 2 * π := by positivity
  have ht : -2 * π ≠ 0 := mul_ne_zero (by norm_num) pi_ne_zero
  rw [band, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
  calc
    _ ≤ 1 / (2 * π) * ∫ t : ℝ, g (t / (-2 * π)) :=
      mul_le_mul_of_nonneg_left
        (integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun t => hp _) (hg.comp_div ht)) (by positivity)
    _ = _ := by
      rw [Measure.integral_comp_div g, smul_eq_mul, neg_mul, abs_neg,
        abs_of_pos hpi, ← mul_assoc, one_div, inv_mul_cancel₀ hpi.ne', one_mul]

open Real in
/-- Plancherel followed by `log 2 ≤ 1` gives a bound with no frequency loss. -/
theorem transform_bound (T : ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 (log 2)))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x ∈ Set.Icc 0 (log 2), |f x| ≤ B) :
    ‖transform T f‖ ≤ B := by
  let s := Set.Icc (0 : ℝ) (log 2)
  let a := s.indicator (fun x => (f x : ℂ))
  have hs : MeasurableSet s := measurableSet_Icc
  have hc : ContinuousOn (fun x => (f x : ℂ)) s :=
    Complex.continuous_ofReal.comp_continuousOn hf
  have h1 : Integrable a :=
    (integrable_indicator_iff hs).mpr (hc.integrableOn_compact isCompact_Icc)
  have h2 : MemLp a 2 := by
    refine (memLp_indicator_iff_restrict hs).mpr ?_
    exact (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable hs)).mpr
      ((hc.norm.pow 2).integrableOn_compact isCompact_Icc)
  have hF : MemLp (𝓕 a) 2 :=
    (memLp_congr_ae (fourier_coe h2 h1)).mp (Lp.memLp _)
  have hi : Integrable (fun x => ‖𝓕 a x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hm : volume.real s ≤ 1 := by
    rw [Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (log_nonneg (by norm_num))]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_of_sq_le_sq _ hB
  calc
    _ = ∫ t, ‖𝓕 a (t / (-2 * π))‖ ^ 2 ∂band T := by
      rw [l2_integral]
      apply integral_congr_ae
      filter_upwards [transform_formula T f hf] with t ht using by rw [ht]
    _ ≤ ∫ u, ‖𝓕 a u‖ ^ 2 := band_energy T _ hi fun _ => sq_nonneg _
    _ = ∫ u, ‖a u‖ ^ 2 := norm_fourier_integral h2 h1
    _ ≤ ∫ u, s.indicator (fun _ => B^2) u := by
      apply integral_mono ((memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2)
        ((integrable_indicator_iff hs).mpr (integrableOn_const (measure_Icc_lt_top.ne)))
      intro x
      by_cases hx : x ∈ s
      · simp only [a, Set.indicator_of_mem hx, Complex.norm_real, norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb x hx) _
      · simp [a, hx]
    _ = volume.real s * B^2 := by rw [integral_indicator hs, setIntegral_const, smul_eq_mul]
    _ ≤ B^2 := mul_le_of_le_one_left (sq_nonneg _) hm


theorem wave_continuous (T : ℝ) : Continuous (wave T) := by
  have h : wave T = (embed T) ∘ (packet T) := funext fun v => (packet_eq T v).symm
  rw [h]
  exact (embed T).continuous.comp (packet T).continuous

open Real in
theorem transform_sub (T : ℝ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 (log 2))) (hg : ContinuousOn g (Set.Icc 0 (log 2))) :
    transform T f - transform T g = transform T (fun x => f x - g x) := by
  have hw := (wave_continuous T).continuousOn (s := Set.Icc 0 (log 2))
  have hi : IntegrableOn (fun v => f v • wave T v) (Set.Icc 0 (log 2)) :=
    (hf.smul hw).integrableOn_compact isCompact_Icc
  have hj : IntegrableOn (fun v => g v • wave T v) (Set.Icc 0 (log 2)) :=
    (hg.smul hw).integrableOn_compact isCompact_Icc
  unfold transform
  rw [← integral_sub hi hj]
  simp only [sub_smul]

open Real in
theorem density_continuousOn (X : ℕ) (S : ℝ) (hx : 1 < (X : ℝ)) :
    ContinuousOn (density X S) (Set.Icc 0 (log 2)) := by
  have hl := log_pos hx
  have hh : Continuous (fun v : ℝ => log (X * exp v + 2)) := by
    apply Continuous.log (by fun_prop)
    intro v
    positivity
  unfold density
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro v hv
  have hp : 0 < log (X * exp v + 2) := log_pos (by linarith [show 0 ≤ X * exp v by positivity])
  exact mul_ne_zero (add_pos_of_pos_of_nonneg hl hv.1).ne' hp.ne'

/-- Exact finite-X estimate. The upper bound is independent of the frequency cut. -/
theorem density_bound (X : ℕ) (S T : ℝ) (hx : 1 < (X : ℝ)) :
    ‖mainTerm X S T - limitTerm S T‖ ≤ 6 * |S| / Real.log X := by
  have h := density_continuousOn X S hx
  have hg : ContinuousOn (fun v => S * Real.exp v) (Set.Icc 0 (Real.log 2)) := by fun_prop
  rw [mainTerm, limitTerm, transform_sub T h hg]
  exact transform_bound T _ (h.sub hg) _ (div_nonneg (by positivity) (Real.log_pos hx).le)
    fun _ hv => density_pointwise X S hx hv

/-- The deterministic density limit for every moving band. -/
theorem density_limit (S : ℝ) (T : ℕ → ℝ) : DensityLimit S T := by
  refine density_of_bound (C := 6 * |S|) ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with X hx
  exact density_bound X S (T X) (by exact_mod_cast hx)

/-- Note 458 now requires only the arithmetic comparisons. -/
theorem note458_of_comparisons {S : ℝ} (d : Comparisons S original radius)
    (y : Comparisons S alternate eighth) :
    LimitingTransfer S original radius ∧ LimitingTransfer S alternate eighth :=
  note458 d y (density_limit S _) (density_limit S _)

/-- The same limiting statement on the wider frequency bands of Note 493. -/
theorem enlarged_limit_of_comparisons {S : ℝ}
    (d : Comparisons S original (enlarged original))
    (y : Comparisons S alternate (enlarged alternate)) :
    LimitingTransfer S original (enlarged original) ∧
      LimitingTransfer S alternate (enlarged alternate) :=
  ⟨transfer_limit d (density_limit S _), transfer_limit y (density_limit S _)⟩


end RiemannResearch.Analysis.CompositeMellinTransfer
