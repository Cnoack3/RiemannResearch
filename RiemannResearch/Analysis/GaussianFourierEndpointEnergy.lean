import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Endpoint energy of a finite Fourier integral under an exponential Gaussian tilt

Source: user-provided fixed-height calculation. The two integrations by parts
retain both endpoint phases. The oscillatory interference is evaluated under
the translated Gaussian before taking the variance to infinity.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ComplexConjugate NNReal ENNReal

namespace RiemannResearch.Analysis.GaussianFourierEndpoint

def phase (u t : ℝ) : ℂ := Complex.exp (((u : ℂ) * Complex.I) * t)

@[simp] theorem norm_phase (u t : ℝ) : ‖phase u t‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

def transform (g : ℝ → ℂ) (A T u : ℝ) : ℂ := ∫ t in A..T, g t * phase u t

def endpoints (g : ℝ → ℂ) (A T u : ℝ) : ℂ :=
  g T * phase u T - g A * phase u A

theorem continuous_transform {g : ℝ → ℂ} (hg : Continuous g) (A T : ℝ) :
    Continuous (transform g A T) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  dsimp [Function.uncurry, phase]
  fun_prop

private theorem transform_bound (g : ℝ → ℂ) {A T : ℝ} (hAT : A ≤ T) (u : ℝ) :
    ‖transform g A T u‖ ≤ ∫ t in A..T, ‖g t‖ := by
  simpa [transform, norm_mul] using intervalIntegral.norm_integral_le_integral_norm
    (f := fun t => g t * phase u t) (μ := volume) hAT

private theorem endpoints_bound (g : ℝ → ℂ) (A T u : ℝ) :
    ‖endpoints g A T u‖ ≤ ‖g T‖ + ‖g A‖ := by
  simpa [endpoints, norm_mul] using norm_sub_le (g T * phase u T) (g A * phase u A)

theorem parts {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (A T u : ℝ) :
    ((u : ℂ) * Complex.I) * transform g A T u =
      endpoints g A T u - transform (deriv g) A T u := by
  have hg' := hg.continuous_deriv_one
  have hp (t : ℝ) : HasDerivAt (phase u) (((u : ℂ) * Complex.I) * phase u t) t := by
    change HasDerivAt (fun x : ℝ => Complex.exp (((u:ℂ)*Complex.I)*x)) _ t
    simpa [phase, mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((u : ℂ) * Complex.I)).cexp
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := A) (b := T) (fun t _ => (hg.differentiable (by simp) t).hasDerivAt)
    (fun t _ => hp t) (hg'.intervalIntegrable A T)
    ((show Continuous (fun t : ℝ => ((u : ℂ) * Complex.I) * phase u t) by
      unfold phase; fun_prop).intervalIntegrable A T)
  unfold transform endpoints
  rw [← intervalIntegral.integral_const_mul]
  convert h using 1
  apply intervalIntegral.integral_congr
  intro t ht
  ring

private theorem parts_bound {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) {A T : ℝ}
    (hAT : A ≤ T) (u : ℝ) :
    |u| * ‖transform g A T u‖ ≤
      ‖g T‖ + ‖g A‖ + ∫ t in A..T, ‖deriv g t‖ := by
  have h := congrArg norm (parts hg A T u)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at h
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add (endpoints_bound ..) (transform_bound _ hAT u))

/-- The exact second integration by parts, including the integral of the second derivative. -/
theorem parts_twice {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (A T u : ℝ) :
    ((u:ℂ)*Complex.I)^2 * transform g A T u =
      ((u:ℂ)*Complex.I) * endpoints g A T u - endpoints (deriv g) A T u +
        transform (deriv (deriv g)) A T u := by
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hg' : ContDiff ℝ 1 (deriv g) := hg.deriv'
  linear_combination ((u:ℂ)*Complex.I) * parts hg₁ A T u - parts hg' A T u

/-- A uniform constant for the error after the two endpoint phases are divided by `iu`. -/
theorem transform_endpoint_error_le {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {A T : ℝ}
    (hAT : A ≤ T) {u : ℝ} (hu : u ≠ 0) :
    ‖transform g A T u - endpoints g A T u / ((u:ℂ)*Complex.I)‖ ≤
      (‖deriv g T‖ + ‖deriv g A‖ + ∫ t in A..T, ‖deriv (deriv g) t‖) / |u|^2 := by
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hg' : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hn : ((u:ℂ)*Complex.I) ≠ 0 := mul_ne_zero (by exact_mod_cast hu) Complex.I_ne_zero
  have he : transform g A T u - endpoints g A T u / ((u:ℂ)*Complex.I) =
      -transform (deriv g) A T u / ((u:ℂ)*Complex.I) := by
    apply (eq_div_iff hn).2
    rw [sub_mul, div_mul_cancel₀ _ hn, mul_comm (transform g A T u), parts hg₁]
    abel
  rw [he, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  apply (le_div_iff₀ (sq_pos_of_pos (abs_pos.mpr hu))).2
  calc
    _ = |u| * ‖transform (deriv g) A T u‖ := by field_simp [abs_ne_zero.mpr hu]
    _ ≤ _ := parts_bound hg' hAT u

/-- Complete the square in the frequency variable of a standard Gaussian. -/
theorem tilt (b : ℝ) {H : ℝ → ℝ} (hH : Measurable H) :
    Real.exp (-(b^2)/2) * (∫ x, Real.exp (b*x) * H x ∂gaussianReal 0 1) =
      ∫ x, H (b+x) ∂gaussianReal 0 1 := by
  have he : gaussianReal b 1 = (gaussianReal 0 1).map (fun x => b+x) := by
    simpa using (gaussianReal_map_const_add (μ := 0) (v := 1) b).symm
  rw [← integral_map (by fun_prop : AEMeasurable (fun x : ℝ => b+x) (gaussianReal 0 1))
    hH.aestronglyMeasurable, ← he]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0), ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  have hx : Real.exp (-(b^2)/2) * Real.exp (-(x^2)/2) * Real.exp (b*x) =
      Real.exp (-((x-b)^2)/2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [← hx]
  ring

private theorem phase_sub (u A T : ℝ) :
    phase u T * conj (phase u A) = phase u (T-A) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem phase_add_mul (r x d : ℝ) :
    phase (3*r^2+r*x) d = phase (3*r^2) d * phase x (r*d) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem sq_norm_sub (z w : ℂ) :
    ‖z-w‖^2 = ‖z‖^2 + ‖w‖^2 - 2*(z*conj w).re := by
  simpa only [Complex.sq_norm] using Complex.normSq_sub z w

private theorem integral_phase (s : ℝ) :
    (∫ x, phase x s ∂gaussianReal 0 1) = (Real.exp (-(s^2)/2) : ℂ) := by
  have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) ((s:ℂ)*Complex.I)
  rw [complexMGF] at h
  calc
    _ = ∫ x : ℝ, Complex.exp (((s:ℂ)*Complex.I) * (x:ℂ)) ∂gaussianReal 0 1 := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change Complex.exp (((x:ℂ)*Complex.I)*s) = Complex.exp (((s:ℂ)*Complex.I)*x)
      congr 1
      ring
    _ = _ := by
      rw [Complex.ofReal_exp]
      push_cast
      simpa [id, mul_pow, Complex.I_sq] using h

private theorem endpoint_energy (g : ℝ → ℂ) (A T r : ℝ) :
    (∫ x, ‖endpoints g A T (3*r^2+r*x)‖^2 ∂gaussianReal 0 1) =
    ‖g T‖^2 + ‖g A‖^2 - 2 * (g T * conj (g A) * phase (3*r^2) (T-A) *
      (Real.exp (-((r*(T-A))^2)/2) : ℂ)).re := by
  let c := g T * conj (g A) * phase (3*r^2) (T-A)
  let h (x : ℝ) := c * phase x (r*(T-A))
  have hi : Integrable h (gaussianReal 0 1) := by
    apply (integrable_const ‖c‖).mono'
    · exact (show Continuous h by dsimp [h, phase]; fun_prop).aestronglyMeasurable
    · exact ae_of_all _ fun x => by simp [h]
  have hpt x : ‖endpoints g A T (3*r^2+r*x)‖^2 =
      (‖g T‖^2 + ‖g A‖^2) - 2*(h x).re := by
    rw [endpoints, sq_norm_sub]
    simp only [norm_mul, norm_phase, mul_one, map_mul]
    congr 2
    dsimp [h,c]
    rw [mul_assoc (g T * conj (g A)), ← phase_add_mul, ← phase_sub]
    congr 1
    ring
  simp_rw [hpt]
  have hiR : Integrable (fun x => (h x).re) (gaussianReal 0 1) := hi.re
  rw [integral_sub (integrable_const (‖g T‖^2 + ‖g A‖^2)) (hiR.const_mul 2), integral_const,
    integral_const_mul]
  have heR : (∫ x, (h x).re ∂gaussianReal 0 1) = (∫ x, h x ∂gaussianReal 0 1).re := integral_re hi
  rw [heR]
  dsimp [h]
  rw [integral_const_mul, integral_phase]
  simp [c]

private theorem endpoint_energy_limit (g : ℝ → ℂ) {A T : ℝ} (hAT : A < T) :
    Tendsto (fun r : ℝ => ∫ x, ‖endpoints g A T (3*r^2+r*x)‖^2 ∂gaussianReal 0 1)
      atTop (𝓝 (‖g T‖^2+‖g A‖^2)) := by
  let d := T-A
  have hd : 0 < d := sub_pos.mpr hAT
  have hdec : Tendsto (fun r : ℝ => Real.exp (-((r*d)^2)/2)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have hl := tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)
    have hm : Tendsto (fun r : ℝ => r*d) atTop atTop := tendsto_id.atTop_mul_const hd
    simpa [Function.comp_def, neg_div] using
      (tendsto_neg_atTop_atBot.comp ((hl.comp hm).atTop_div_const (by norm_num : (0:ℝ)<2)))
  have hz : Tendsto (fun r : ℝ => (g T * conj (g A) * phase (3*r^2) d *
      (Real.exp (-((r*d)^2)/2) : ℂ)).re) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _)
      (g := fun r => (‖g T‖ * ‖g A‖) * Real.exp (-((r*d)^2)/2))
    · intro r
      apply (Complex.abs_re_le_norm _).trans_eq
      simp only [norm_mul, Complex.norm_conj, norm_phase, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    · simpa using hdec.const_mul (‖g T‖ * ‖g A‖)
  simpa [endpoint_energy, d] using
    (tendsto_const_nhds (x := ‖g T‖^2 + ‖g A‖^2)).sub (hz.const_mul 2)

private def shifted (r x : ℝ) := 3*r^2 + r*x

private theorem shifted_ge {r x : ℝ} (hr : 0 ≤ r) (hx : |x| ≤ r) : r^2 ≤ shifted r x := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hr
  unfold shifted
  nlinarith [sq_nonneg r]

private theorem square_energy_limit {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {A T : ℝ}
    (hAT : A < T) :
    Tendsto (fun r : ℝ => ∫ x, (3*r^2 * ‖transform g A T (shifted r x)‖)^2 ∂gaussianReal 0 1)
      atTop (𝓝 (‖g T‖^2 + ‖g A‖^2)) := by
  let C := ∫ t in A..T, ‖g t‖
  let B := ‖g T‖ + ‖g A‖
  let K := B + ∫ t in A..T, ‖deriv g t‖
  let J := ‖deriv g T‖ + ‖deriv g A‖ + ∫ t in A..T, ‖deriv (deriv g) t‖
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hAT.le fun _ _ => norm_nonneg _
  have hB : 0 ≤ B := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hK : 0 ≤ K := add_nonneg hB (intervalIntegral.integral_nonneg hAT.le fun _ _ => norm_nonneg _)
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hg' : ContDiff ℝ 1 (deriv g) := hg.deriv'
  let s (r x : ℝ) := 3*r^2 * ‖transform g A T (shifted r x)‖
  let e (r x : ℝ) := ‖endpoints g A T (shifted r x)‖
  let D (r x : ℝ) := (s r x)^2 - (e r x)^2
  have hs0 (r x) : 0 ≤ s r x := by dsimp [s]; positivity
  have he0 (r x) : 0 ≤ e r x := norm_nonneg _
  have heB (r x) : e r x ≤ B := endpoints_bound ..
  have hs_good (r x : ℝ) (hr : 0 ≤ r) (hx : |x| ≤ r) :
      r^2 * ‖transform g A T (shifted r x)‖ ≤ K := by
    have hu := shifted_ge hr hx
    have hp := parts_bound hg₁ hAT.le (shifted r x)
    rw [abs_of_nonneg ((sq_nonneg _).trans hu)] at hp
    exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans hp
  have hsX (r x : ℝ) (hr : 0 ≤ r) : s r x ≤ 3*(K+C*x^2) := by
    by_cases hx : |x| ≤ r
    · have hh := hs_good r x hr hx
      dsimp [s]
      nlinarith [mul_nonneg hC (sq_nonneg x)]
    · have hh := pow_le_pow_left₀ hr (le_of_not_ge hx) 2
      rw [sq_abs] at hh
      have hc := transform_bound g hAT.le (shifted r x)
      have := mul_le_mul hh hc (norm_nonneg _) (sq_nonneg x)
      dsimp [s,C] at *
      linarith
  have hErr (r x : ℝ) (hr : 1 ≤ r) (hx : |x| ≤ r) :
      |s r x - e r x| ≤ (|x| * K + J)/r := by
    let u := shifted r x
    let f := transform g A T u
    let b := endpoints g A T u
    let f' := transform (deriv g) A T u
    have hr0 : 0 < r := by linarith
    have hu : r^2 ≤ u := shifted_ge hr0.le hx
    have hru : r ≤ u := by nlinarith [mul_nonneg hr0.le (sub_nonneg.mpr hr)]
    have hu0 : 0 ≤ u := hr0.le.trans hru
    have h1 : |u*‖f‖ - ‖b‖| ≤ ‖f'‖ := by
      have hb : ((u:ℂ)*Complex.I)*f - b = -f' := by
        rw [show ((u:ℂ)*Complex.I)*f = b-f' from parts hg₁ ..]; abel
      have hh := abs_norm_sub_norm_le (((u:ℂ)*Complex.I)*f) b
      simpa only [hb, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu0, Complex.norm_I, mul_one] using hh
    have hf : r^2*‖f‖ ≤ K := hs_good r x hr0.le hx
    have hf' : r*‖f'‖ ≤ J := by
      have hh := parts_bound hg' hAT.le u
      rw [abs_of_nonneg hu0] at hh
      exact (mul_le_mul_of_nonneg_right hru (norm_nonneg _)).trans hh
    have hd : |s r x - e r x| ≤ (r*|x|)*‖f‖ + ‖f'‖ := calc
      _ = |(-(r*x))*‖f‖ + (u*‖f‖-‖b‖)| := by
        dsimp [s,e,f,b,u,shifted]; congr 1; ring
      _ ≤ _ := by
        apply (abs_add_le _ _).trans
        simp only [abs_mul, abs_neg, abs_of_nonneg hr0.le, abs_of_nonneg (norm_nonneg _)]
        exact add_le_add le_rfl h1
    apply (le_div_iff₀ hr0).2
    calc
      _ ≤ ((r*|x|)*‖f‖+‖f'‖)*r := mul_le_mul_of_nonneg_right hd hr0.le
      _ = |x| * (r^2*‖f‖)+r*‖f'‖ := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hf (abs_nonneg x)) hf'
  have hlim (x : ℝ) : Tendsto (fun r : ℝ => D r x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun r : ℝ => ((|x| * K+J)*(3*K+B))/r)
    · filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop |x|] with r hr hx
      have hsle : s r x ≤ 3*K := by
        dsimp [s]; linarith only [hs_good r x (by linarith) hx]
      dsimp only [D]
      rw [Real.norm_eq_abs,
        show s r x ^ 2 - e r x ^ 2 = (s r x - e r x)*(s r x + e r x) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (hs0 ..) (he0 ..))]
      calc
        _ ≤ ((|x| * K + J)/r) * (3*K+B) := mul_le_mul (hErr r x hr hx)
          (add_le_add hsle (heB ..)) (add_nonneg (hs0 ..) (he0 ..))
          ((abs_nonneg _).trans (hErr r x hr hx))
        _ = _ := by ring
    · exact tendsto_const_nhds.div_atTop tendsto_id
  let M (x : ℝ) := (3*(K+C*x^2))^2 + B^2
  have hbound (r x : ℝ) (hr : 0 ≤ r) : ‖D r x‖ ≤ M x := by
    dsimp only [D]
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |(s r x)^2| + |(e r x)^2| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        exact add_le_add (pow_le_pow_left₀ (hs0 ..) (hsX r x hr) 2)
          (pow_le_pow_left₀ (he0 ..) (heB ..) 2)
  have hp (n : ℕ) (hn : Even n) : Integrable (fun x : ℝ => x^n) (gaussianReal 0 1) := by
    have hh := (memLp_id_gaussianReal' (μ := 0) (v := 1) (n : ℝ≥0∞) (by simp)).integrable_norm_pow'
    simpa only [id_eq, Real.norm_eq_abs, hn.pow_abs] using hh
  have hM : Integrable M (gaussianReal 0 1) := by
    have h := ((integrable_const (9*K^2+B^2) (μ := gaussianReal 0 1)).add
      ((hp 2 (by decide)).const_mul (18*K*C))).add ((hp 4 (by decide)).const_mul (9*C^2))
    apply h.congr
    exact ae_of_all _ fun x => by dsimp [M]; ring
  have hsc (r : ℝ) : Continuous (s r) := by
    unfold s shifted
    have hc := continuous_transform hg.continuous A T
    exact continuous_const.mul (hc.comp (by fun_prop)).norm
  have hec (r : ℝ) : Continuous (e r) := by dsimp [e,endpoints,phase,shifted]; fun_prop
  have hdc (r : ℝ) : Continuous (D r) := (hsc r |>.pow 2).sub (hec r |>.pow 2)
  have hI : Tendsto (fun r : ℝ => ∫ x, D r x ∂gaussianReal 0 1) atTop (𝓝 0) := by
    simpa using (tendsto_integral_filter_of_dominated_convergence (F := D) (f := fun _ => (0:ℝ)) M
      (Eventually.of_forall fun r => (hdc r).aestronglyMeasurable)
      ((eventually_ge_atTop (0:ℝ)).mono fun r hr => ae_of_all _ fun x => hbound r x hr) hM
      (ae_of_all _ hlim))
  have heI := endpoint_energy_limit g hAT
  have htot := hI.add heI
  rw [zero_add] at htot
  apply htot.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  have hiD := hM.mono' (hdc r).aestronglyMeasurable (ae_of_all _ fun x => hbound r x hr)
  have hiE : Integrable (fun x => (e r x)^2) (gaussianReal 0 1) :=
    (integrable_const (B^2)).mono' ((hec r).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (he0 ..) (heB ..) 2)
  change (∫ x, D r x ∂_) + (∫ x, e r x ^ 2 ∂_) = _
  rw [← integral_add hiD hiE]
  apply integral_congr_ae
  exact ae_of_all _ fun x => sub_add_cancel _ _

/-- Variance form of the two-endpoint asymptotic, before the contour's factor
`(2π)⁻²`. The hypotheses on the interval are discharged for the zeta right line. -/
theorem gaussian_tilted_transform_limit {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    {A T : ℝ} (hAT : A < T) :
    Tendsto (fun v : ℝ => v^2 * Real.exp (-(9*v)/2) *
      ∫ u, Real.exp (3*u)*‖transform g A T u‖^2 ∂gaussianReal 0 v.toNNReal)
      atTop (𝓝 ((‖g T‖^2 + ‖g A‖^2)/9)) := by
  have h := ((square_energy_limit hg hAT).div_const (9:ℝ)).comp Real.tendsto_sqrt_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
  let r := Real.sqrt v
  have hr : r^2 = v := Real.sq_sqrt hv.le
  have hmap : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (fun x => r*x) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [hr, hv.le]
  let F := transform g A T
  have hF := continuous_transform hg.continuous A T
  have hme : Measurable (fun u : ℝ => Real.exp (3*u)*‖F u‖^2) := by fun_prop
  rw [hmap, integral_map (by fun_prop : AEMeasurable (fun x : ℝ => r*x) (gaussianReal 0 1))
    hme.aestronglyMeasurable]
  have ht := tilt (3*r) (H := fun x : ℝ => ‖F (r*x)‖^2) (by fun_prop)
  have H (x : ℝ) : r*(3*r+x) = shifted r x := by unfold shifted; ring
  simp only [H, mul_assoc] at ht
  have hs : -(9*v)/2 = -((3*r)^2)/2 := by rw [← hr]; ring
  change (∫ x, (3*r^2 * ‖F (shifted r x)‖)^2 ∂gaussianReal 0 1)/9 =
    v^2 * Real.exp (-(9*v)/2) * ∫ x, Real.exp (3*(r*x))*‖F (r*x)‖^2 ∂gaussianReal 0 1
  rw [hs, mul_assoc, ht]
  simp_rw [mul_pow]
  rw [integral_const_mul, ← hr]
  ring

end RiemannResearch.Analysis.GaussianFourierEndpoint
