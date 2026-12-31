import RiemannResearch.Analysis.MellinSampleJensen
import RiemannResearch.Analysis.MellinSampleCriteria
import RiemannResearch.Analysis.MellinSampleEntire
import RiemannResearch.Analysis.MellinSampleUniqueness
import RiemannResearch.Analysis.MellinSampleSmall
import RiemannResearch.Analysis.OrdinateTailApproximation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic integrability for the cosine Mellin discrepancy

Source: *Mellin sampling at zeta ordinates*, p. 7. The estimates are for
arbitrary distinct probability laws on the compact reading interval.
-/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open OrdinateRigidity MellinSampleJensen

theorem phase_im_bound (z : ℂ) :
    ‖mellinPhase logShift z‖ ≤ Real.exp (‖logShift‖ * |z.im|) := by
  refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr fun x => ?_
  rw [mellinPhase_apply, Complex.norm_exp, Real.exp_le_exp]
  have hl : |logShift x| ≤ ‖logShift‖ := logShift.norm_coe_le_norm x
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  exact le_trans (le_abs_self _) (by
    rw [abs_mul]
    first | exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
          | rw [mul_comm]; exact mul_le_mul_of_nonneg_right hl (abs_nonneg _))

def envelope (P Q : Law) := max 1 ‖liftMean P - liftMean Q‖

theorem envelope_pos (P Q : Law) : 0 < envelope P Q :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

theorem extension_im_bound (P Q : Law) (z : ℂ) :
    ‖extension P Q z‖ ≤ 2 * envelope P Q * Real.exp (‖logShift‖ * |z.im|) := by
  have h := phase_im_bound (-z)
  rw [Complex.neg_im, abs_neg] at h
  have hb := (norm_add_le _ _).trans (add_le_add (phase_im_bound z) h)
  apply ((liftMean P - liftMean Q).le_opNorm (pairPhase z)).trans
  rw [← two_mul] at hb
  refine (mul_le_mul (show ‖liftMean P - liftMean Q‖ ≤ envelope P Q from le_max_right _ _)
    hb (norm_nonneg _) (envelope_pos P Q).le).trans_eq ?_
  ring

theorem vertical_point {P Q : Law} (hn : P ≠ Q) :
    ∃ v : ℝ, 0 < v ∧ extension P Q (v * Complex.I) ≠ 0 := by
  obtain ⟨u, hu⟩ := gap_nonzero hn
  have ha : AnalyticOnNhd ℂ (extension P Q) univ :=
    fun z _ => (entire_extension P Q).analyticAt z
  have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), extension P Q z ≠ 0 := by
    by_contra hf
    have hz : ∃ᶠ z in 𝓝[≠] (0 : ℂ), extension P Q z = 0 := by
      exact hf
    have he := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ _) hz
    have he' : extension P Q u = 0 := he (mem_univ (u : ℂ))
    rw [extension_real] at he'
    exact hu (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (by norm_num)))
  have ht : Tendsto (fun v : ℝ => (v:ℂ) * Complex.I) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using ((Complex.continuous_ofReal.continuousAt.tendsto
        (x := (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul_const Complex.I
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (show 0 < v from hv).ne') Complex.I_ne_zero
  have hpos : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
  exact (hpos.and (ht.eventually hd)).exists

def damped (P Q : Law) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (‖logShift‖ : ℂ) * z) * extension P Q z /
    ((2 * envelope P Q : ℝ) : ℂ)

theorem damped_norm (P Q : Law) (z : ℂ) :
    ‖damped P Q z‖ =
      Real.exp (-(‖logShift‖ * z.im)) * ‖extension P Q z‖ / (2 * envelope P Q) := by
  have hp := envelope_pos P Q
  rw [damped, norm_div, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * envelope P Q)]
  simp [Complex.mul_re, Complex.mul_im]

theorem damped_real (P Q : Law) (t : ℝ) :
    ‖damped P Q t‖ = |gap P Q t| / envelope P Q := by
  rw [damped_norm, extension_real, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖(2:ℂ)‖ = (2:ℝ) by simpa using Complex.norm_real (2:ℝ)]
  simp only [Complex.ofReal_im, mul_zero, neg_zero, Real.exp_zero, one_mul]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)

theorem damped_le (P Q : Law) {z : ℂ} (hz : 0 ≤ z.im) : ‖damped P Q z‖ ≤ 1 := by
  have hp := envelope_pos P Q
  have he := extension_im_bound P Q z
  rw [abs_of_nonneg hz] at he
  rw [damped_norm, div_le_iff₀ (by positivity), one_mul, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _), mul_comm (Real.exp _)]
  exact he

theorem damped_analytic (P Q : Law) (z : ℂ) : AnalyticAt ℂ (damped P Q) z := by
  have hp := envelope_pos P Q
  have h : AnalyticAt ℂ (fun w : ℂ => Complex.I * (‖logShift‖ : ℂ) * w) z :=
    analyticAt_const.mul analyticAt_id
  exact (((Complex.differentiable_exp.analyticAt _).comp h).mul
    ((entire_extension P Q).analyticAt z)).div analyticAt_const
      (Complex.ofReal_ne_zero.mpr (by positivity : (2 * envelope P Q : ℝ) ≠ 0))

theorem damped_disk (P Q : Law) {v : ℝ} (hv : 0 < v)
    (hne : extension P Q (v * Complex.I) ≠ 0) : Disk (damped P Q ∘ upper v) where
  analytic z hz := (damped_analytic P Q _).comp (analytic_upper v
    (RiemannResearch.RH.Burnol.ne_one_of_norm_lt_one hz))
  bounded z hz := damped_le P Q (upper_pos hv hz).le
  center := by
    have he : upper v 0 = v * Complex.I := by
      rw [upper, RiemannResearch.RH.Burnol.cayley_zero]
      ring
    have hp := envelope_pos P Q
    rw [Function.comp_apply, he, damped]
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hne)
      (Complex.ofReal_ne_zero.mpr (by positivity))

theorem gap_log_integral {P Q : Law} (hne : P ≠ Q) :
    ∃ M v : ℝ, 0 < M ∧ 0 < v ∧ Integrable (MellinSampleSmall.logWeight (gap P Q) M v) := by
  obtain ⟨v, hv, hn⟩ := vertical_point hne
  have h := damped_disk P Q hv hn
  have hp := envelope_pos P Q
  have hi : Integrable (pullLoss (damped P Q ∘ upper v) v 1) := by
    apply h.boundary hv
    filter_upwards [gap_ae (gap_nonzero hne)] with t ht
    obtain ⟨hm, hu⟩ := boundary_point hv t
    constructor
    · exact ((damped_analytic P Q _).comp (analytic_upper v hm)).continuousAt
    · rw [Function.comp_apply, hu, ← norm_ne_zero_iff, damped_real]
      exact div_ne_zero (abs_ne_zero.mpr ht) hp.ne'
  refine ⟨envelope P Q, v, hp, hv, ?_⟩
  apply (hi.const_mul (2*v)⁻¹).congr
  filter_upwards with t
  have hj : 0 < jac v t := by unfold jac; positivity
  rw [pullLoss, loss, abs_of_pos hj, Function.comp_apply, (boundary_point hv t).2, damped_real,
    ← Real.log_inv, inv_div, jac, MellinSampleSmall.logWeight]
  have htv : 0 < t^2 + v^2 := by positivity
  field_simp

end RiemannResearch.Analysis.UnitProbe.MellinSampling
