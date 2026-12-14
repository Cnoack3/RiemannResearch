import RiemannResearch.Analysis.FiniteOscillatoryKernel
import RiemannResearch.Analysis.AveragedLandauRectangle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth height kernels including the resonance
The right-line kernel is the height average of a primitive. A single further
integration by parts therefore yields quadratic decay. Source: user-provided
argument, RH/SignedHorizontalTransferSlopeTwo.md.
-/
noncomputable section
open MeasureTheory Set Filter Zeta23 Complex
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

structure SmoothHeight (T M : ℝ) (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  size : ∀ t ∈ Icc T (2 * T), |g t| ≤ M/T
  mass : (∫ t in T..2 * T, (g t : ℂ)) = 0
  start : g T = 0
  finish : g (2*T) = 0
  velocity : ∃ h : ℝ → ℝ, Continuous h ∧ (∀ t, HasDerivAt g (h t) t) ∧
    ∀ t ∈ Icc T (2*T), |h t| ≤ M/T^2

private theorem kernel_decay {T A M v : ℝ} (hT : 0 < T) (hM : 0 < M)
    {g : ℝ → ℝ} (hg : SmoothHeight T M g) (hv : v ≠ 0) :
    ‖averagedKernel T A g v‖ * |v|^2 ≤ M/T := by
  obtain ⟨h,hh,hd,hb⟩ := hg.velocity
  let w := (v:ℂ)*I
  let f := fun t : ℝ => Complex.exp (w*t)
  have hw : w ≠ 0 := mul_ne_zero (by exact_mod_cast hv) Complex.I_ne_zero
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hf (t) : HasDerivAt f (f t*w) t := by
    simpa only [f, Complex.ofReal_one, mul_one] using
      (((hasDerivAt_id' t).ofReal_comp.const_mul w).cexp)
  have hh' := (Complex.continuous_ofReal.comp hh)
  have hc' := (Complex.continuous_ofReal.comp hg.cont)
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := T) (b := 2*T) (u := fun t => (g t : ℂ)) (v := f)
    (u' := fun t => (h t:ℂ)) (v' := fun t => f t*w)
    hc'.continuousOn hc.continuousOn (fun t _ => (hd t).ofReal_comp) (fun t _ => hf t)
    (hh'.intervalIntegrable _ _) ((hc.mul continuous_const).intervalIntegrable _ _)
  simp only [hg.start,hg.finish,Complex.ofReal_zero,zero_mul,sub_zero,zero_sub] at hip
  have heq : averagedKernel T A g v * w^2 = -(∫ t in T..2*T, (h t:ℂ)*f t) := by
    rw [← hip]
    have hz := congrArg (fun z : ℂ => z * (f A*w)) hg.mass
    rw [zero_mul,← intervalIntegral.integral_mul_const] at hz
    rw [averagedKernel,heightAverage,← intervalIntegral.integral_mul_const]
    symm
    calc
      _ = (∫ t in T..2 * T, (g t:ℂ)*(f t*w)) - ∫ t in T..2 * T, (g t:ℂ)*(f A*w) := by
        rw [hz,sub_zero]
      _ = _ := by
        rw [← intervalIntegral.integral_sub ((show Continuous (fun t => (g t:ℂ)*(f t*w)) from
          hc'.mul (hc.mul continuous_const)).intervalIntegrable _ _)
          ((show Continuous (fun t => (g t:ℂ)*(f A*w)) from
            hc'.mul continuous_const).intervalIntegrable _ _)]
        apply intervalIntegral.integral_congr
        intro t _
        change (g t:ℂ)*(f t*w) - (g t:ℂ)*(f A*w) = (g t:ℂ)*finitePhaseKernel A t v*w^2
        rw [finitePhaseKernel,if_neg hv]
        change _ = (g t:ℂ)*((f t-f A)/w)*w^2
        field_simp
  have hw' : ‖w‖ = |v| := by simp [w]
  have hn := congrArg norm heq
  rw [norm_mul,norm_pow,hw',norm_neg] at hn
  rw [hn]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := M/T^2) _).trans_eq
  · rw [abs_of_nonneg (by linarith : 0 ≤ 2*T-T)]
    field_simp;ring
  · intro t ht
    rw [uIoc_of_le (by linarith : T ≤ 2*T)] at ht
    have hf' : ‖f t‖ = 1 := by dsimp [f]; rw [Complex.norm_exp];simp [w]
    rw [norm_mul,hf',mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hb t ⟨ht.1.le,ht.2⟩

theorem averagedKernel_bound {T A M : ℝ} (hT : 0 < T) (hM : 0 < M)
    (hA : 0 < A) (hAT : A ≤ T) {g : ℝ → ℝ} (hg : SmoothHeight T M g) (v : ℝ) :
    ‖averagedKernel T A g v‖ ≤ (8*M)*T/(1+T*|v|)^2 := by
  have h0 : ‖averagedKernel T A g v‖ ≤ 2*M*T := by
    unfold averagedKernel heightAverage
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*M) _).trans_eq
    · rw [abs_of_nonneg (by linarith : 0 ≤ 2*T-T)]; ring
    · intro t ht
      rw [uIoc_of_le (by linarith : T ≤ 2*T)] at ht
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul (hg.size t ⟨ht.1.le,ht.2⟩)
        ((kernel_length (hAT.trans ht.1.le) v).trans (by linarith [ht.2] : t-A ≤ 2*T))
        (norm_nonneg _) (by positivity)).trans_eq (by field_simp)
  apply (le_div_iff₀ (by positivity)).mpr
  rcases le_or_gt (T*|v|) 1 with h | h
  · have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 1+T*|v|) (by linarith : 1+T*|v| ≤ 2) 2
    exact (mul_le_mul h0 hs (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hv : v ≠ 0 := by intro he; norm_num [he] at h
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 1+T*|v|) (by linarith : 1+T*|v| ≤ 2*(T*|v|)) 2
  apply (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans
  have hh := mul_le_mul_of_nonneg_right (kernel_decay (A := A) hT hM hg hv)
    (by positivity : 0 ≤ 4*T^2)
  rw [show M/T*(4*T^2) = 4*M*T by field_simp] at hh
  linarith only [hh,mul_pos hM hT]

end RiemannResearch.Analysis.ActualZeroOrdinate
