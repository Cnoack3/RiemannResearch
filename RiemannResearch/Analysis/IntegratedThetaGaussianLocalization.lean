import RiemannResearch.Analysis.IntegratedThetaGaussianPassage

/-! # Localization of large Gaussian readings of the integrated zero trace

An exponential moment bound controls both tails of the whole-line Gaussian.
This yields a point of the unsmoothed trace in an explicit interval. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal Topology
namespace RiemannResearch.Analysis.IntegratedThetaHeatTrace

theorem centered_exp_integrable (t : ℝ) (v : ℝ≥0) (k : ℝ) :
    Integrable (fun u : ℝ => Real.exp (k*(u-t))) (gaussianReal t v) := by
  simp_rw [mul_sub, sub_eq_add_neg, Real.exp_add]
  exact (integrable_exp_mul_gaussianReal (μ:=t) (v:=v) k).mul_const _

theorem centered_exp_moment (t : ℝ) (v : ℝ≥0) (k : ℝ) :
    (∫ u : ℝ, Real.exp (k*(u-t)) ∂gaussianReal t v) =
      Real.exp ((v:ℝ)*k^2/2) := by
  simp_rw [mul_sub, sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const, normal_exp_moment, ← Real.exp_add]
  congr 1; ring

/-- A large Gaussian average yields an unsmoothed positive value in the stated
closed interval. The coefficient 2 accounts for the two Gaussian tails. -/
theorem exists_near_gaussian_mean (f : ℝ → ℝ) (C t k H L : ℝ) (v : ℝ≥0)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (henv : ∀ u : ℝ, |f u| ≤ C * Real.exp (|u|/2))
    (hscore : L + 2*C*Real.exp (t/2-k*H+(v:ℝ)*(k+1/2)^2/2) <
      ∫ u : ℝ, f u ∂gaussianReal t v) :
    ∃ u : ℝ, |u-t| ≤ H ∧ L < f u := by
  by_contra! hn
  let K := k+1/2
  let D := C*Real.exp (t/2-k*H)
  let R := fun u : ℝ => Real.exp (K*(u-t)) + Real.exp ((-K)*(u-t))
  have hD : 0 ≤ D := mul_nonneg hC (Real.exp_pos _).le
  have hR (u : ℝ) : 0 ≤ R u := by dsimp [R]; positivity
  have hmajor (u : ℝ) : f u ≤ L+D*R u := by
    by_cases hi : |u-t| ≤ H
    · linarith [hn u hi, mul_nonneg hD (hR u)]
    · have hab : |u| ≤ t + |u-t| := by
        calc
          |u| = |u-t+t| := by rw [sub_add_cancel]
          _ ≤ |u-t|+|t| := abs_add_le _ _
          _ = _ := by rw [abs_of_nonneg ht]; ring
      have hexp : |u|/2 ≤ t/2-k*H+K*|u-t| := by
        dsimp [K]; nlinarith [mul_nonneg hk (show 0 ≤ |u-t|-H by linarith)]
      have he : Real.exp (K*|u-t|) ≤ R u := by
        dsimp [R]
        by_cases hu : 0 ≤ u-t
        · rw [abs_of_nonneg hu]; linarith [Real.exp_pos ((-K)*(u-t))]
        · rw [abs_of_nonpos (le_of_not_ge hu)]
          rw [show K * -(u-t) = (-K)*(u-t) by ring]
          linarith [Real.exp_pos (K*(u-t))]
      have hz : f u ≤ D*R u := calc
        f u ≤ |f u| := le_abs_self _
        _ ≤ _ := henv u
        _ ≤ C * Real.exp (t/2-k*H+K*|u-t|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC
        _ = D * Real.exp (K*|u-t|) := by rw [Real.exp_add]; dsimp [D]; ring
        _ ≤ D*R u := mul_le_mul_of_nonneg_left he hD
      linarith
  have hf : Integrable f (gaussianReal t v) := by
    by_contra h
    rw [integral_undef h] at hscore
    have hp : 0 ≤ 2*C*Real.exp (t/2-k*H+(v:ℝ)*(k+1/2)^2/2) := by positivity
    linarith
  have hiR : Integrable R (gaussianReal t v) :=
    (centered_exp_integrable t v K).add (centered_exp_integrable t v (-K))
  have hr : (∫ u, R u ∂gaussianReal t v) = 2 * Real.exp ((v:ℝ)*K^2/2) := by
    dsimp [R]
    rw [integral_add (centered_exp_integrable t v K) (centered_exp_integrable t v (-K)),
      centered_exp_moment, centered_exp_moment, neg_sq]
    ring
  have hm := integral_mono hf ((integrable_const L).add (hiR.const_mul D)) hmajor
  change (∫ u : ℝ, f u ∂gaussianReal t v) ≤
    ∫ u : ℝ, L+D*R u ∂gaussianReal t v at hm
  rw [integral_add (integrable_const L) (hiR.const_mul D), integral_const, integral_const_mul,
    hr] at hm
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hm
  have he : D * (2 * Real.exp ((v:ℝ)*K^2/2)) =
      2*C*Real.exp (t/2-k*H+(v:ℝ)*(k+1/2)^2/2) := by
    rw [Real.exp_add]
    dsimp [K,D]
    ring
  linarith

/-- The off-center extraction specialized to the actual zero spectrum. -/
theorem exists_positive_trace_zero (b t k H L : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hmargin : L + 4*(∑' ρ : ActualZero, coeffRe ρ)*
      Real.exp (t/2-k*H+b*t*(k+1/2)^2) < trace b t) :
    ∃ u : ℝ, |u-t| ≤ H ∧ L < trace 0 u := by
  let M := ∑' ρ : ActualZero, coeffRe ρ
  have hM : 0 ≤ M := tsum_nonneg fun ρ => (coeffRe_pos ρ).le
  apply exists_near_gaussian_mean (trace 0) (2*M) t k H L (heatVariance b t hb ht)
    (by linarith) ht hk hL
  · intro u
    have h := abs_trace_zero_le u
    change |trace 0 u| ≤ 2*M*Real.exp (|u|/2)
    calc
      _ ≤ M*(2*Real.exp (|u|/2)) := h
      _ = _ := by ring
  · rw [gaussian_convolution_eq_trace b t hb ht]
    have he : t/2-k*H+((heatVariance b t hb ht : ℝ≥0):ℝ)*(k+1/2)^2/2 =
        t/2-k*H+b*t*(k+1/2)^2 := by
      change t/2-k*H+(2*b*t)*(k+1/2)^2/2 = _
      ring
    rw [he, show 2*(2*M)=4*M by ring]
    exact hmargin

#print axioms exists_positive_trace_zero
end RiemannResearch.Analysis.IntegratedThetaHeatTrace
