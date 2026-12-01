import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic
/-!
# Finite prime truncation of the signed Landau rectangle

Source: user-provided tail estimate. Only the upward right vertical series
is truncated. Subtracting the two amplitudes cancels the other three sides
exactly. The Gaussian error is in the same norm as the occurrence test.
-/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Zeta23
open scoped Topology BigOperators ArithmeticFunction ENNReal NNReal
namespace Real

private theorem logDivSq_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log y / y^2) ((1-2*Real.log x)/x^3) x := by
  apply ((Real.hasDerivAt_log hx.ne').div ((hasDerivAt_id x).pow 2)
    (pow_ne_zero 2 hx.ne')).congr_deriv
  change (x⁻¹*x^2-Real.log x*((2:ℝ)*x^(2-1:ℕ)*1))/(x^2)^2 = _
  norm_num
  field_simp

private theorem negLogTail_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => -((1+Real.log y)/y)) (Real.log x / x^2) x := by
  apply ((((Real.hasDerivAt_log hx.ne').const_add 1).div (hasDerivAt_id x) hx.ne').neg).congr_deriv
  change -((x⁻¹*x - (1+Real.log x)*1)/x^2) = _
  simp [hx.ne', neg_div]

private theorem sum_log_div_sq_tail_le {X : ℕ} (hX : 2 ≤ X) (m : ℕ) :
    ∑ k ∈ Finset.range m, Real.log ((k+(X+1) : ℕ) : ℝ) / ((k+(X+1) : ℕ) : ℝ)^2 ≤
      (1 + Real.log X) / X := by
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  let f (y : ℝ) := Real.log y / y^2
  have hXY : (X : ℝ) ≤ X + (m : ℝ) := le_add_of_nonneg_right m.cast_nonneg
  have hU : uIcc (X : ℝ) (X + (m : ℝ)) = Icc (X : ℝ) (X + (m : ℝ)) := uIcc_of_le hXY
  have hdiff : ∀ x ∈ Icc (X : ℝ) (X + (m : ℝ)), 0 < x := fun x h => by linarith [h.1]
  have hanti : AntitoneOn f (Icc (X : ℝ) (X + (m : ℝ))) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x h => (logDivSq_deriv (hdiff x h)).continuousAt.continuousWithinAt
    · intro x h
      exact (logDivSq_deriv (hdiff x (interior_subset h))).differentiableAt.differentiableWithinAt
    · intro x h
      have hx' := interior_subset h
      change deriv (fun y : ℝ => Real.log y / y^2) x ≤ 0
      rw [(logDivSq_deriv (hdiff x hx')).deriv]
      have hlog := (Real.log_le_log (by norm_num : (0:ℝ)<2) (hx.trans hx'.1))
      have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
      norm_num at h2
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (hdiff x hx').le _)
  have hint : (∫ y in (X : ℝ)..X + (m : ℝ), f y) =
      -((1+Real.log (X+m))/(X+m)) - -((1+Real.log X)/X) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => -((1 + Real.log y)/y))
    · intro y hy
      exact negLogTail_deriv (hdiff y (hU ▸ hy))
    · apply ContinuousOn.intervalIntegrable
      rw [hU]
      exact fun y hy => (logDivSq_deriv (hdiff y hy)).continuousAt.continuousWithinAt
  calc
    _ = ∑ k ∈ Finset.range m, f ((X : ℝ) + ↑(k+1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have he : (↑(k + (X+1)) : ℝ) = (X : ℝ) + ↑(k+1) := by push_cast; ring
      simp only [f, he]
    _ ≤ _ := hanti.sum_le_integral
    _ ≤ _ := by
      rw [hint]
      have hlog := Real.log_nonneg (show (1:ℝ) ≤ X + (m:ℝ) by linarith)
      have hp : 0 ≤ (1 + Real.log ((X:ℝ)+m)) / ((X:ℝ)+m) := by positivity
      linarith

/-- Integral comparison for the absolute logarithmic tail beyond an inclusive cutoff. -/
theorem tsum_log_div_sq_tail_le {X : ℕ} (hX : 2 ≤ X) :
    ∑' k : ℕ, Real.log ((k+(X+1) : ℕ) : ℝ) / ((k+(X+1) : ℕ) : ℝ)^2 ≤
      (1 + Real.log X) / X := by
  apply Real.tsum_le_of_sum_range_le _ (sum_log_div_sq_tail_le hX)
  intro k
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k+(X+1)))) (sq_nonneg _)

end Real

namespace RiemannResearch.Analysis.ZeroOrdinate

theorem mangoldtSquareCoeff_tail_le {X : ℕ} (hX : 2 ≤ X) :
    ∑' k : ℕ, mangoldtSquareCoeff (k+(X+1)) ≤ (1 + Real.log X) / X := by
  apply Real.tsum_le_of_sum_range_le (fun k => mangoldtSquareCoeff_nonneg _)
  intro m
  apply le_trans _ (Real.sum_log_div_sq_tail_le hX m)
  apply Finset.sum_le_sum
  intro k hk
  exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (sq_nonneg _)

private theorem kernel_le_length {A T : ℝ} (hAT : A ≤ T) (u : ℝ) :
    ‖finitePhaseKernel A T u‖ ≤ T-A := by
  rw [← integral_phase_eq_finitePhaseKernel]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := A) (b := T)
    (f := fun t : ℝ => Complex.exp (((u:ℂ)*Complex.I)*t)) (C := 1)
    (fun t _ => by simp [Complex.norm_exp])
  simpa [abs_of_nonneg (sub_nonneg.mpr hAT)] using h

end RiemannResearch.Analysis.ZeroOrdinate

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

/-- Prime indices through and including `X`, with all three signed boundary terms. -/
def truncatedPrimeRectangle (X : ℕ) (A T u : ℝ) : ℂ :=
  -((Real.exp (3*u/2)/(2*Real.pi) : ℝ) : ℂ) *
    (∑ n ∈ Finset.range (X+1), (mangoldtSquareCoeff n : ℂ) *
      finitePhaseKernel A T (u-Real.log n))
    - leftLandauLine A T u + horizontalLandauCorrection A T u

/-- The omitted signed tail, including its leading minus sign. -/
theorem primeRectangle_sub_truncated {A T : ℝ} (hAT : A ≤ T) (u : ℝ) (X : ℕ) :
    primeRectangleAmplitude A T u - truncatedPrimeRectangle X A T u =
      -((Real.exp (3*u/2)/(2*Real.pi) : ℝ) : ℂ) *
      ∑' k : ℕ, (mangoldtSquareCoeff (k+(X+1)) : ℂ) *
        finitePhaseKernel A T (u-Real.log ((k+(X+1) : ℕ) : ℝ)) := by
  let f (n : ℕ) := (mangoldtSquareCoeff n : ℂ) * finitePhaseKernel A T (u-Real.log n)
  have hnorm n : ‖f n‖ ≤ mangoldtSquareCoeff n * (T-A) := by
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
    exact mul_le_mul_of_nonneg_left (kernel_le_length hAT _) (mangoldtSquareCoeff_nonneg _)
  have hs := (summable_mangoldtSquareCoeff.mul_right (T-A)).of_norm_bounded hnorm
  have hsum := hs.sum_add_tsum_nat_add (X+1)
  change (_ * (∑' n, f n) - _ + _) - (_ * (∑ n ∈ Finset.range (X+1), f n) - _ + _) =
    _ * ∑' k : ℕ, f (k+(X+1))
  rw [← hsum]
  ring

private def tailConstant (A T : ℝ) (X : ℕ) : ℝ :=
  (T-A)/(2*Real.pi)*((1+Real.log X)/X)

/-- Explicit radius in the Gaussian with physical frequency `r*t` and variance `2*r^2`. -/
def primeTruncationRadius (A T r : ℝ) (X : ℕ) : ℝ :=
  (T-A)/(2*Real.pi) * Real.exp (9*r^2/2) * ((1+Real.log X)/X)

private theorem tailConstant_nonneg {A T : ℝ} (hAT : A ≤ T) {X : ℕ} (hX : 2 ≤ X) :
    0 ≤ tailConstant A T X := by
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast (by omega : 1 ≤ X))
  unfold tailConstant
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hAT) (by positivity)) (by positivity)

theorem norm_primeRectangle_sub_truncated_le {A T : ℝ} (hAT : A ≤ T) {X : ℕ}
    (hX : 2 ≤ X) (u : ℝ) :
    ‖primeRectangleAmplitude A T u - truncatedPrimeRectangle X A T u‖ ≤
      (T-A)/(2*Real.pi) * ((1+Real.log X)/X) * Real.exp (3*u/2) := by
  let c (k : ℕ) := mangoldtSquareCoeff (k+(X+1))
  let f (k : ℕ) := (c k : ℂ) * finitePhaseKernel A T (u-Real.log ((k+(X+1) : ℕ) : ℝ))
  have hs : Summable c := (summable_nat_add_iff (X+1)).2 summable_mangoldtSquareCoeff
  have H k : ‖f k‖ ≤ c k * (T-A) := by
    dsimp [f,c]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
    exact mul_le_mul_of_nonneg_left (kernel_le_length hAT _) (mangoldtSquareCoeff_nonneg _)
  have hb := hs.mul_right (T-A)
  have hn : Summable (fun k => ‖f k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) H hb
  have htail : ‖∑' k, f k‖ ≤ ((1+Real.log X)/X) * (T-A) := calc
    _ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k, c k * (T-A) := hn.tsum_le_tsum H hb
    _ ≤ _ := by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (mangoldtSquareCoeff_tail_le hX) (sub_nonneg.mpr hAT)
  rw [primeRectangle_sub_truncated hAT, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Real.exp (3*u/2)/(2*Real.pi))]
  calc
    _ ≤ Real.exp (3*u/2)/(2*Real.pi) * (((1+Real.log X)/X) * (T-A)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by ring

private theorem measurable_kernel (A T : ℝ) : Measurable (finitePhaseKernel A T) := by
  unfold finitePhaseKernel
  apply Measurable.ite (measurableSet_singleton (0:ℝ)) <;> fun_prop

private theorem tail_measurable {A T : ℝ} (hAT : A ≤ T) (X : ℕ) (r : ℝ) :
    Measurable (fun t : ℝ =>
      primeRectangleAmplitude A T (r*t) - truncatedPrimeRectangle X A T (r*t)) := by
  simp only [primeRectangle_sub_truncated hAT]
  apply Measurable.mul (by fun_prop)
  apply Measurable.tsum
  intro k
  exact measurable_const.mul ((measurable_kernel A T).comp (by fun_prop))

private theorem contourGaussianMoment (b : ℝ) :
    (∫ t, Real.exp (b*t) ∂gaussianReal 0 2) = Real.exp (b^2) := by
  change mgf id (gaussianReal 0 2) b = _
  rw [mgf_id_gaussianReal]
  norm_num

private theorem sq_lpNorm_two {f : ℝ → ℂ} {μ : Measure ℝ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ t, ‖f t‖^2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  norm_num [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun t => sq_nonneg ‖f t‖)]

private theorem expMajorant {A T : ℝ} (hAT : A ≤ T) (r : ℝ) {X : ℕ} (hX : 2 ≤ X) :
    let M := fun t : ℝ => tailConstant A T X * Real.exp ((3*r/2)*t)
    MemLp M 2 (gaussianReal 0 2) ∧
      lpNorm M 2 (gaussianReal 0 2) = primeTruncationRadius A T r X := by
  dsimp only
  let C := tailConstant A T X
  have hc : 0 ≤ C := tailConstant_nonneg hAT hX
  have hpt t : ‖C * Real.exp ((3*r/2)*t)‖^2 = C^2 * Real.exp ((3*r)*t) := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hm : AEStronglyMeasurable (fun t : ℝ => C * Real.exp ((3*r/2)*t)) (gaussianReal 0 2) :=
    (show Continuous _ by fun_prop).aestronglyMeasurable
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hm).2
    simpa only [hpt] using (integrable_exp_mul_gaussianReal (μ := 0) (v := 2) (3*r)).const_mul (C^2)
  · rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
    simp_rw [hpt]
    have he : Real.exp ((3*r)^2) = (Real.exp (9*r^2/2))^2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [integral_const_mul, contourGaussianMoment, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hc, he, Real.sqrt_sq (Real.exp_pos _).le]
    unfold primeTruncationRadius
    dsimp [C,tailConstant]
    ring

/-- The absolute truncation error in the actual frequency Gaussian. -/
theorem primeRectangle_truncation_lpNorm_le {A T : ℝ} (hAT : A ≤ T) (r : ℝ)
    {X : ℕ} (hX : 2 ≤ X) :
    lpNorm (fun t : ℝ => primeRectangleAmplitude A T (r*t) - truncatedPrimeRectangle X A T (r*t))
      2 (gaussianReal 0 2) ≤ primeTruncationRadius A T r X := by
  obtain ⟨hm, he⟩ := expMajorant hAT r hX
  rw [← he]
  apply lpNorm_mono_real hm
  intro t
  simpa only [tailConstant, show (3*r/2)*t = 3*(r*t)/2 by ring] using
    norm_primeRectangle_sub_truncated_le hAT hX (r*t)

private theorem raw_measurable (T r : ℝ) : Measurable (fun t => landauSum T (r*t)) := by
  simp only [landauSum, sum_eq_copies]
  fun_prop

theorem primeRectangle_memLp {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hbase : cutoff A = ∅) (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (r : ℝ) :
    MemLp (fun t : ℝ => primeRectangleAmplitude A T (r*t)) 2 (gaussianReal 0 2) := by
  simp only [primeRectangleAmplitude_eq_raw hA hAT hbase hgood]
  have hm := (raw_measurable T r).aestronglyMeasurable (μ := gaussianReal 0 2)
  apply (memLp_two_iff_integrable_sq_norm hm).2
  have hi (c : ℝ) := integrable_exp_mul_gaussianReal (μ := 0) (v := 2) c
  apply (((hi r).add (hi (-r))).const_mul ((Ncount 0 T : ℝ)^2)).mono'
  · exact hm.norm.pow _
  · refine ae_of_all _ fun t => ?_
    change ‖(‖landauSum T (r*t)‖^2 : ℝ)‖ ≤
      (Ncount 0 T : ℝ)^2 * (Real.exp (r*t) + Real.exp ((-r)*t))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖landauSum T (r*t)‖), neg_mul]
    exact norm_landauSum_sq_le_exp_add_exp T (r*t)

private theorem truncationError_memLp {A T : ℝ} (hAT : A ≤ T) (r : ℝ) {X : ℕ}
    (hX : 2 ≤ X) :
    MemLp (fun t : ℝ => primeRectangleAmplitude A T (r*t) - truncatedPrimeRectangle X A T (r*t))
      2 (gaussianReal 0 2) := by
  obtain ⟨hm, _⟩ := expMajorant hAT r hX
  apply hm.mono' (tail_measurable hAT X r).aestronglyMeasurable
  exact ae_of_all _ fun t => by
    simpa only [tailConstant, show (3*r/2)*t = 3*(r*t)/2 by ring] using
      norm_primeRectangle_sub_truncated_le hAT hX (r*t)

/-- The finite norm plus its certified tail radius controls the energy of the complete rectangle. -/
theorem finite_primeRectangle_certificate {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hbase : cutoff A = ∅) (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T)
    (r : ℝ) {X : ℕ} (hX : 2 ≤ X) (b : ℝ)
    (hcert : (lpNorm (fun t : ℝ => truncatedPrimeRectangle X A T (r*t)) 2 (gaussianReal 0 2) +
      primeTruncationRadius A T r X)^2 < b) :
    (∫ t : ℝ, ‖primeRectangleAmplitude A T (r*t)‖^2 ∂gaussianReal 0 2) < b := by
  let F (t : ℝ) := primeRectangleAmplitude A T (r*t)
  let G (t : ℝ) := truncatedPrimeRectangle X A T (r*t)
  let μ := gaussianReal 0 2
  have hF : AEStronglyMeasurable F μ :=
    (primeRectangle_memLp hA hAT hbase hgood r).aestronglyMeasurable
  have herr : MemLp (F-G) 2 μ := truncationError_memLp hAT r hX
  have htri : lpNorm F 2 μ ≤ lpNorm G 2 μ + lpNorm (F-G) 2 μ := by
    have hh := lpNorm_add_le (g := G) herr (by norm_num : (1:ℝ≥0∞) ≤ 2)
    simpa only [sub_add_cancel, add_comm (lpNorm (F-G) 2 μ)] using hh
  have hle := htri.trans (add_le_add le_rfl (primeRectangle_truncation_lpNorm_le hAT r hX))
  calc
    _ = lpNorm F 2 μ ^ 2 := (sq_lpNorm_two hF).symm
    _ ≤ _ := pow_le_pow_left₀ lpNorm_nonneg hle 2
    _ < _ := hcert

/-- Every fixed finite frequency scale admits arbitrarily small absolute radii. -/
theorem primeTruncationRadius_tendsto (A T r : ℝ) :
    Tendsto (primeTruncationRadius A T r) atTop (𝓝 0) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)/(X:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun X : ℕ => (1:ℝ)/(X:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  change Tendsto (fun X : ℕ => (T-A)/(2*Real.pi) * Real.exp (9*r^2/2) *
    ((1+Real.log X)/X)) atTop (𝓝 0)
  simpa [add_div, mul_assoc] using
    ((hi.add hlog).const_mul ((T-A)/(2*Real.pi) * Real.exp (9*r^2/2)))

/-- At a strict threshold there is a finite certificate exactly when the full signed energy
passes. The cutoff `X` is chosen after the height and the frequency scale. -/
theorem primeRectangle_lt_iff_finite_certificate {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hbase : cutoff A = ∅) (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (r b : ℝ) :
    (∫ t : ℝ, ‖primeRectangleAmplitude A T (r*t)‖^2 ∂gaussianReal 0 2) < b ↔
      ∃ X : ℕ, 2 ≤ X ∧
        (lpNorm (fun t : ℝ => truncatedPrimeRectangle X A T (r*t)) 2 (gaussianReal 0 2) +
          primeTruncationRadius A T r X)^2 < b := by
  let μ := gaussianReal 0 2
  let F (t : ℝ) := primeRectangleAmplitude A T (r*t)
  have hf : MemLp F 2 μ := primeRectangle_memLp hA hAT hbase hgood r
  constructor
  · intro h
    have hstrict : lpNorm F 2 μ ^ 2 < b := (sq_lpNorm_two hf.aestronglyMeasurable).trans_lt h
    have hz := primeTruncationRadius_tendsto A T r
    have hlim : Tendsto (fun X : ℕ => (lpNorm F 2 μ + 2*primeTruncationRadius A T r X)^2)
        atTop (𝓝 (lpNorm F 2 μ ^ 2)) := by
      simpa only [mul_zero,add_zero] using
        ((tendsto_const_nhds (x := lpNorm F 2 μ)).add (hz.const_mul 2)).pow 2
    obtain ⟨X,hX,hb⟩ := ((eventually_ge_atTop (2:ℕ)).and (hlim.eventually_lt_const hstrict)).exists
    let G (t : ℝ) := truncatedPrimeRectangle X A T (r*t)
    have her := primeRectangle_truncation_lpNorm_le hAT r hX
    have hr : 0 ≤ primeTruncationRadius A T r X := lpNorm_nonneg.trans her
    have hG := lpNorm_le_lpNorm_add_lpNorm_sub (f := G) hf (by norm_num)
    have hle : lpNorm G 2 μ + primeTruncationRadius A T r X ≤
        lpNorm F 2 μ + 2*primeTruncationRadius A T r X := by
      change lpNorm (F-G) 2 μ ≤ _ at her
      linarith only [her,hG]
    exact ⟨X,hX,(pow_le_pow_left₀ (add_nonneg lpNorm_nonneg hr) hle 2).trans_lt hb⟩
  · rintro ⟨X,hX,h⟩
    exact finite_primeRectangle_certificate hA hAT hbase hgood r hX b h

/-- At a regular nonempty cutoff, the calibrated threshold is equivalent both to the
full contour test and to its finite certificates at arbitrarily large precisions. -/
theorem calibratedOccurrence_iff_primeRectangle_tests {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hbase : cutoff A = ∅) (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T)
    (hN : 0 < Ncount 0 T) :
    let C := absoluteGaussianExcess (distinctRootGaussianPrecision T) T
    let bound := (primeRectangleAmplitude A T 0).re + 2
    let passes := ∃ᶠ a : ℝ in atTop,
      (∫ t : ℝ, ‖primeRectangleAmplitude A T (landauGaussianScale a T * t)‖^2
        ∂gaussianReal 0 2) < bound
    (C < 2-1/(1152*(Ncount 0 T : ℝ)^2) ↔ passes) ∧
      (passes ↔ ∃ᶠ a : ℝ in atTop, ∃ X : ℕ, 2 ≤ X ∧
        (lpNorm (fun t : ℝ => truncatedPrimeRectangle X A T (landauGaussianScale a T * t))
            2 (gaussianReal 0 2) +
          primeTruncationRadius A T (landauGaussianScale a T) X)^2 < bound) := by
  dsimp only
  refine ⟨(frequently_primeRectangle_lt_iff_calibrated hA hAT hbase hgood
    (one_lt_height_of_count_pos hN) hN).symm, ?_⟩
  constructor <;> intro h
  · exact h.mono fun a ha =>
      (primeRectangle_lt_iff_finite_certificate hA hAT hbase hgood _ _).mp ha
  · exact h.mono fun a ha =>
      (primeRectangle_lt_iff_finite_certificate hA hAT hbase hgood _ _).mpr ha

/-- The endpoint is chosen first, the precision second and the inclusive prime cutoff last. -/
theorem cofinal_finite_primeRectangle_iff_global {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅) :
    (∃ᶠ T : ℝ in atTop, (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧
      ∃ᶠ a : ℝ in atTop, ∃ X : ℕ, 2 ≤ X ∧
        (lpNorm (fun t : ℝ => truncatedPrimeRectangle X A T (landauGaussianScale a T * t))
            2 (gaussianReal 0 2) + primeTruncationRadius A T (landauGaussianScale a T) X)^2 <
          (Ncount 0 T : ℝ) + 2) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  apply Iff.trans _ (cofinal_primeRectangle_gaussian_iff_global hA hbase)
  constructor <;> intro h
  · refine (h.and_eventually (eventually_ge_atTop A)).mono ?_
    rintro T ⟨⟨hg,ha⟩,hAT⟩
    refine ⟨hg, ha.mono fun a he => ?_⟩
    rw [primeRectangle_zero_re_eq_count hA hAT hbase hg]
    exact (primeRectangle_lt_iff_finite_certificate hA hAT hbase hg _ _).mpr he
  · refine (h.and_eventually (eventually_ge_atTop A)).mono ?_
    rintro T ⟨⟨hg,ha⟩,hAT⟩
    refine ⟨hg, ha.mono fun a he => ?_⟩
    rw [primeRectangle_zero_re_eq_count hA hAT hbase hg] at he
    exact (primeRectangle_lt_iff_finite_certificate hA hAT hbase hg _ _).mp he

end RiemannResearch.Analysis.ActualZeroOrdinate
