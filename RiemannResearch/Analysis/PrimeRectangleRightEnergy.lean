import RiemannResearch.Analysis.GaussianFourierEndpointEnergy
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import RiemannResearch.Analysis.ActualRationalLandauRightLine
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-!
# Gaussian energy of the actual right Landau line

Source: user-provided fixed-height prime-contour comparison. The leading
coefficient comes from the two endpoint values of the zeta logarithmic
derivative. The other three sides enter the full rectangle through the exact
signed contour identity in `PrimeContourGaussianOccurrence`.
-/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Zeta23
open scoped Topology NNReal BigOperators ArithmeticFunction

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate GaussianFourierEndpoint

/-- The logarithmic derivative of the zeta function on the right vertical line. -/
def rightLogDerivative (t : ℝ) : ℂ := logDeriv riemannZeta ((2 : ℂ) + t * Complex.I)

theorem rightLogDerivative_contDiff : ContDiff ℝ ⊤ rightLogDerivative := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let s : ℂ := 2 + t * Complex.I
  have hs : s.re = 2 := by simp [s]
  have ha := Zeta23.XiPrime.Hardy.analyticAt_riemannZeta (show s ≠ 1 by
    intro he; rw [he] at hs; norm_num at hs)
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
  have hg : AnalyticAt ℂ (logDeriv riemannZeta) s := ha.deriv.div ha hz
  have hgr : AnalyticAt ℝ (logDeriv riemannZeta) s := hg.restrictScalars
  have hcast : ContDiffAt ℝ ⊤ (fun y : ℝ => (y:ℂ)) t := Complex.ofRealCLM.contDiff.contDiffAt
  exact hgr.contDiffAt.comp t (contDiffAt_const.add (hcast.mul contDiffAt_const))

theorem rightLandauLine_eq_transform (A T u : ℝ) :
    rightLandauLine A T u = ((Real.exp (3*u/2)/(2*Real.pi) : ℝ) : ℂ) *
      transform rightLogDerivative A T u := by
  unfold rightLandauLine transform
  simp_rw [centered_exp_two_line]
  have he (t : ℝ) : (Real.exp (3*u/2):ℂ) * Complex.exp (((u:ℂ)*Complex.I)*t) *
      logDeriv riemannZeta ((2:ℂ)+t*Complex.I) =
      (Real.exp (3*u/2):ℂ) * (rightLogDerivative t * GaussianFourierEndpoint.phase u t) := by
    unfold rightLogDerivative GaussianFourierEndpoint.phase
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  push_cast
  ring

private theorem rightLandauLine_sq (A T u : ℝ) :
    ‖rightLandauLine A T u‖^2 = (1/(4*Real.pi^2)) *
    (Real.exp (3*u) * ‖transform rightLogDerivative A T u‖^2) := by
  rw [rightLandauLine_eq_transform, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, div_pow, ← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  have he : (2:ℝ)*(3*u/2) = 3*u := by ring
  rw [he]
  ring

/-- Exact leading constant for the actual prime side at any strictly ordered endpoints. -/
theorem rightLandauLine_gaussian_energy_limit {A T : ℝ} (hAT : A < T) :
    Tendsto (fun v : ℝ => v^2 * Real.exp (-(9*v)/2) *
      ∫ u, ‖rightLandauLine A T u‖^2 ∂gaussianReal 0 v.toNNReal)
      atTop (𝓝 ((‖rightLogDerivative T‖^2 + ‖rightLogDerivative A‖^2)/(36*Real.pi^2))) := by
  have hl := gaussian_tilted_transform_limit (rightLogDerivative_contDiff.of_le le_top) hAT
  have h := hl.const_mul (1/(4*Real.pi^2))
  convert h using 1
  · funext v
    simp_rw [rightLandauLine_sq]
    rw [integral_const_mul]
    ring
  · congr 1
    ring

/-- At zero height the right logarithmic derivative is the negative real Mangoldt total. -/
theorem rightLogDerivative_zero_eq :
    rightLogDerivative 0 = -((∑' n : ℕ, mangoldtSquareCoeff n : ℝ) : ℂ) := by
  have h := centered_two_neg_logDeriv_eq_tsum 0 0
  have hs : -rightLogDerivative 0 = ∑' n : ℕ, (mangoldtSquareCoeff n : ℂ) := by
    simpa [rightLogDerivative] using h
  rw [← Complex.ofReal_tsum] at hs
  exact neg_eq_iff_eq_neg.mp hs

theorem rightLogDerivative_zero_re_neg : (rightLogDerivative 0).re < 0 := by
  have hp : 0 < mangoldtSquareCoeff 2 := by
    rw [mangoldtSquareCoeff, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hn := summable_mangoldtSquareCoeff.tsum_pos mangoldtSquareCoeff_nonneg 2 hp
  rw [tsum_mangoldtSquareCoeff_eq] at hn
  simpa [rightLogDerivative] using hn

/-- One lower endpoint works for the full-prefix identity and gives a strictly positive
right-line coefficient for every upper endpoint above it. -/
theorem exists_lower_cutoff_positive_right_energy :
    ∃ A : ℝ, 0 < A ∧ A < 1 ∧ cutoff A = ∅ ∧ rightLogDerivative A ≠ 0 ∧
      ∀ T : ℝ, 0 < (‖rightLogDerivative T‖^2+‖rightLogDerivative A‖^2)/(36*Real.pi^2) := by
  have h0 : rightLogDerivative 0 ≠ 0 := by
    intro h
    have hp := rightLogDerivative_zero_re_neg
    simp [h] at hp
  have hn := rightLogDerivative_contDiff.continuous.continuousAt.eventually_ne h0
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hn
  obtain ⟨B,hB,hB1,hcut⟩ := exists_empty_lower_landau_cutoff
  let A := min B (ε/2)
  have hA : 0 < A := lt_min hB (by linarith)
  have hAB : A ≤ B := min_le_left _ _
  have hεA : A < ε := (min_le_right _ _).trans_lt (by linarith)
  have hne : rightLogDerivative A ≠ 0 := he (by simpa [Real.dist_eq, abs_of_pos hA] using hεA)
  refine ⟨A,hA,hAB.trans_lt hB1,?_,hne,fun T => ?_⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro ρ hρ
    obtain ⟨hz,hpos,hle⟩ := mem_cutoff.mp hρ
    have hh := mem_cutoff.mpr ⟨hz,hpos,hle.trans hAB⟩
    simp [hcut] at hh
  · exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hne)))
      (by positivity)

/-- The critical-strip bound on the complete signed rectangle, at every variance. -/
theorem primeRectangle_gaussian_energy_le {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hbase : cutoff A = ∅) (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (v : ℝ≥0) :
    (∫ u, ‖primeRectangleAmplitude A T u‖^2 ∂gaussianReal 0 v) ≤
      2*(Ncount 0 T : ℝ)^2 * Real.exp ((v:ℝ)/2) := by
  let N : ℝ := Ncount 0 T
  let μ := gaussianReal 0 v
  have hi (c : ℝ) : Integrable (fun u : ℝ => Real.exp (c*u)) μ := integrable_exp_mul_gaussianReal _
  have hm (c : ℝ) : (∫ u, Real.exp (c*u) ∂μ) = Real.exp ((v:ℝ)*c^2/2) := by
    change mgf id (gaussianReal 0 v) c = _
    rw [mgf_id_gaussianReal]; simp
  have hb (u : ℝ) : ‖primeRectangleAmplitude A T u‖^2 ≤
      N^2*(Real.exp (1*u)+Real.exp ((-1)*u)) := by
    simpa only [primeRectangleAmplitude_eq_raw hA hAT hbase hgood, one_mul, neg_one_mul, N]
      using norm_landauSum_sq_le_exp_add_exp T u
  calc
    _ ≤ ∫ u, N^2*(Real.exp (1*u)+Real.exp ((-1)*u)) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (((hi 1).add (hi (-1))).const_mul (N^2)) (ae_of_all _ hb)
    _ = _ := by
      rw [integral_const_mul, integral_add (hi 1) (hi (-1)), hm, hm]
      norm_num [N]
      ring

end RiemannResearch.Analysis.ActualZeroOrdinate
