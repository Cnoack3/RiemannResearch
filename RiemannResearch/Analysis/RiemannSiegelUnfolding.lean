import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.ComplexIntegralLogLift
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.Mu
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The continuous gamma logarithm for the Riemann–Siegel unfolding

Arias de Reyna and Rodgers, arXiv:2311.13441v2, §1.1, unfold positive
ordinates by the Riemann–Siegel angle divided by π. We construct the
logarithm along 1/4 + it/2 with its real initial value. Its imaginary part
gives the exact gamma-density primitive used in the occurrence statistics.
-/

noncomputable section
open MeasureTheory Zeta23
namespace RiemannResearch.Analysis.RiemannSiegelUnfolding
open ActualZeroDiscrepancy

def gammaArgument (t : ℝ) : ℂ := 1 / 4 + Complex.I * t / 2

private theorem argument_eq (t : ℝ) :
    gammaArgument t = ((1 / 4 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) := by
  unfold gammaArgument
  push_cast
  ring

private theorem argument_deriv (t : ℝ) :
    HasDerivAt gammaArgument (Complex.I / 2) t := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  change HasDerivAt (fun u : ℝ => (1 / 4 : ℂ) + Complex.I * u / 2) (Complex.I / 2) t
  simpa only [mul_one] using ((h.const_mul Complex.I).div_const 2).const_add (1 / 4 : ℂ)

private theorem argument_ne_pole (t : ℝ) (n : ℕ) : gammaArgument t ≠ -(n : ℂ) := by
  intro h
  have hr := congrArg Complex.re h
  rw [argument_eq] at hr
  simp at hr
  linarith [Nat.cast_nonneg (α := ℝ) n]

private def logSlope (t : ℝ) : ℂ := (Complex.I / 2) * Complex.digamma (gammaArgument t)

private theorem logSlope_continuous : Continuous logSlope := by
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro t
  have hmem : gammaArgument t ∈ Complex.integerComplement := by
    rw [argument_eq]
    exact MuFields.abscissa_mem (by norm_num) (by norm_num) _
  exact (Stirling.differentiableAt_digamma hmem).continuousAt.comp
    (argument_deriv t).continuousAt

/-- The logarithm continued up the vertical gamma line from the positive real value at zero. -/
def logGammaOnLine : ℝ → ℂ :=
  Complex.integralLogLift logSlope 0 (Real.log (Real.Gamma (1 / 4)) : ℂ)

theorem exp_logGammaOnLine {t : ℝ} (ht : 0 ≤ t) :
    Complex.exp (logGammaOnLine t) = Complex.Gamma (gammaArgument t) := by
  have hbase : Complex.exp ((Real.log (Real.Gamma (1 / 4)) : ℝ) : ℂ) =
      Complex.Gamma (gammaArgument 0) := by
    rw [← Complex.ofReal_exp, Real.exp_log (Real.Gamma_pos_of_pos (by norm_num))]
    simp only [argument_eq, zero_div, Complex.ofReal_zero, mul_zero, add_zero,
      Complex.Gamma_ofReal]
  apply Complex.exp_integralLogLift_eq (p := fun u => Complex.Gamma (gammaArgument u))
    (p' := fun u => deriv Complex.Gamma (gammaArgument u) * (Complex.I / 2))
    ht logSlope_continuous _ _ _ hbase t ⟨ht, le_rfl⟩
  · intro u _
    exact (Complex.differentiableAt_Gamma _ (argument_ne_pole u)).hasDerivAt.comp u
      (argument_deriv u)
  · intro u _
    exact Complex.Gamma_ne_zero (argument_ne_pole u)
  · intro u _
    rw [logSlope, Complex.digamma_def, logDeriv_apply]
    ring

def theta (t : ℝ) : ℝ := (logGammaOnLine t).im - (t / 2) * Real.log Real.pi

@[simp] theorem theta_zero : theta 0 = 0 := by
  simp [theta, logGammaOnLine]

theorem theta_div_pi_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u => theta u / Real.pi) (mu t) t := by
  have hl : HasDerivAt logGammaOnLine (logSlope t) t :=
    Complex.integralLogLift_hasDerivAt logSlope_continuous _ _ t
  have hi : HasDerivAt (fun u => (logGammaOnLine u).im) (logSlope t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hl
  have hlinear := ((hasDerivAt_id t).div_const 2).mul_const (Real.log Real.pi)
  have hd := (hi.sub hlinear).div_const Real.pi
  apply hd.congr_deriv
  simp only [logSlope, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.I_re, Complex.I_im, zero_div, zero_mul, zero_add, mu, gammaArgument]
  ring

/-- Exact equality of the paper's unfolding and the repository's cumulative gamma density. -/
theorem theta_div_pi_eq_smoothCount (t : ℝ) : theta t / Real.pi = smoothCount t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun u _ => theta_div_pi_hasDerivAt u)
    ((RvM.mu_continuous gammaFacts).intervalIntegrable 0 t)
  simpa only [smoothCount, theta_zero, zero_div, sub_zero] using h.symm

/-- Only a fixed initial height interval is needed before the exact theta unfolding
is strictly increasing. The estimate is the proved gamma Stirling formula. -/
theorem exists_increasing_tail :
    ∃ H : ℝ, 1 ≤ H ∧ StrictMonoOn smoothCount (Set.Ici H) := by
  obtain ⟨C, hC⟩ := gammaFacts.stirling
  let P := 2 * Real.pi
  have hp : 0 < P := by dsimp [P]; positivity
  let H := max 1 (Real.exp ((|C| + 1) * P) * P)
  have hpos (t : ℝ) (ht : H ≤ t) : 0 < mu t := by
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have hex : Real.exp ((|C| + 1) * P) ≤ t / P :=
      (le_div_iff₀ hp).mpr ((le_max_right _ _).trans ht)
    have hlog := Real.log_le_log (Real.exp_pos _) hex
    rw [Real.log_exp] at hlog
    have hl : |C| + 1 ≤ 1 / P * Real.log (t / P) := by
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ hp).mpr hlog
    have hterm := hC t (by rwa [abs_of_pos ht0])
    rw [abs_of_pos ht0] at hterm
    have herr : C / t ^ 2 ≤ |C| :=
      (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
        (div_le_self (abs_nonneg _) (by nlinarith))
    change |mu t - 1 / P * Real.log (t / P)| ≤ _ at hterm
    linarith [(abs_le.mp hterm).1]
  refine ⟨H, le_max_left _ _, strictMonoOn_of_deriv_pos (convex_Ici H)
    smoothCount_continuous.continuousOn ?_⟩
  intro t ht
  have hd := theta_div_pi_hasDerivAt t
  simp only [theta_div_pi_eq_smoothCount] at hd
  rw [hd.deriv]
  exact hpos t (interior_subset ht)

end RiemannResearch.Analysis.RiemannSiegelUnfolding
