import RiemannResearch.Analysis.TaperedPrimeRectangle
import RiemannResearch.Analysis.TruncatedPrimeCountingWindow
import RiemannResearch.Analysis.FiniteMarkedPrimePrefix
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import RiemannResearch.Analysis.ActualRationalLandauRightLine
import RiemannResearch.Analysis.BandContour
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frequency dependence of the tapered right-edge error

The endpoint primitive vanishes at T and the omitted prefix vanishes at 1.
After differentiation of the absolutely convergent Euler series, the phases
cancel term by term. Only the real factor exp(−3u/2) survives. The argument
uses no hypothesis on zeros. The signs are those of TaperedPrimeRectangle.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ZeroOrdinate MontgomeryPrimeTrace

/-- Frequency factor from the upward vertical line of real part two. -/
def taperDecay (u : ℝ) : ℝ := Real.exp (3 * (-u) / 2)

theorem taperDecay_le_one {u : ℝ} (hu : 0 ≤ u) : taperDecay u ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

private theorem kernel_deriv (w t : ℝ) :
    HasDerivAt (fun v => finitePhaseKernel 1 v w) (phase w t) t := by
  have he (v : ℝ) : finitePhaseKernel 1 v w = ∫ s in (1:ℝ)..v, phase w s := by
    rw [← integral_phase_eq_finitePhaseKernel]
    apply intervalIntegral.integral_congr
    intro s _
    unfold phase
    push_cast
    congr 1
    ring
  simp_rw [he]
  have hc : Continuous (phase w) := by unfold phase; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private def tailDensity (u t : ℝ) : ℂ :=
  -((taperDecay u / (2 * Real.pi) : ℝ) : ℂ) *
    ∑' k : ℕ, (mangoldtSquareCoeff (k+5) : ℂ) * phase (-u - Real.log (k+5 : ℕ)) t

private theorem tail_deriv (u t : ℝ) :
    HasDerivAt (fun v => markedPrimeTail 4 1 v (-u)) (tailDensity u t) t := by
  let a (k : ℕ) := mangoldtSquareCoeff (k+5)
  let w (k : ℕ) := -u - Real.log (k+5 : ℕ)
  let g (k : ℕ) (v : ℝ) := (a k : ℂ) * finitePhaseKernel 1 v (w k)
  let d (k : ℕ) (v : ℝ) := (a k : ℂ) * phase (w k) v
  have hs : Summable a := (summable_nat_add_iff 5).2 summable_mangoldtSquareCoeff
  have hg (k : ℕ) (v : ℝ) : HasDerivAt (g k) (d k v) v :=
    (kernel_deriv (w k) v).const_mul (a k : ℂ)
  have hd (k : ℕ) (v : ℝ) : ‖d k v‖ ≤ a k := by
    simp [d, phase_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ a k from mangoldtSquareCoeff_nonneg _)]
  have hz : Summable (fun k => g k 1) := by
    simp [g, ← integral_phase_eq_finitePhaseKernel]
  exact (hasDerivAt_tsum hs hg hd hz t).const_mul (-((taperDecay u / (2 * Real.pi) : ℝ) : ℂ))

private theorem tail_cancel (u v : ℝ) :
    phase u v * tailDensity u v = (taperDecay u : ℂ) * tailDensity 0 v := by
  have he (w : ℝ) : phase u v * phase (-u - w) v = phase (-0 - w) v := by
    rw [← phase_add, show u + (-u - w) = -0 - w by ring]
  unfold tailDensity
  rw [mul_left_comm, ← tsum_mul_left]
  have h (k : ℕ) : phase u v * ((mangoldtSquareCoeff (k+5) : ℂ) *
      phase (-u - Real.log (k+5 : ℕ)) v) =
      (mangoldtSquareCoeff (k+5) : ℂ) * phase (-0 - Real.log (k+5 : ℕ)) v := by
    rw [mul_left_comm, he]
  simp_rw [h]
  rw [show taperDecay 0 = 1 by simp [taperDecay]]
  push_cast
  ring

private theorem tail_start (u : ℝ) : markedPrimeTail 4 1 1 (-u) = 0 := by
  change -((taperDecay u / (2 * Real.pi) : ℝ) : ℂ) *
    (∑' k : ℕ, (mangoldtSquareCoeff (k+5) : ℂ) *
      finitePhaseKernel 1 1 (-u - Real.log (k+5 : ℕ))) = 0
  simp [← integral_phase_eq_finitePhaseKernel]

private theorem tail_zero (v : ℝ) : markedPrimeTail 4 1 v 0 = -prefixCorrection 4 1 v := by
  change -((Real.exp (3 * 0 / 2) / (2 * Real.pi) : ℝ) : ℂ) *
    (∑' k : ℕ, (mangoldtSquareCoeff (k+5) : ℂ) *
      finitePhaseKernel 1 v (0 - Real.log (k+5 : ℕ))) = _
  simp only [mul_zero, zero_div, Real.exp_zero, zero_sub, neg_mul]
  rfl

private theorem tail_cont (u : ℝ) :
    Continuous (fun v => markedPrimeTail 4 1 v (-u)) :=
  continuous_iff_continuousAt.mpr fun v => (tail_deriv u v).continuousAt

private theorem tail_primitive (T u v : ℝ) :
    HasDerivAt (fun s : ℝ => ((s : ℂ) - T) * phase u s * markedPrimeTail 4 1 s (-u) -
      (taperDecay u : ℂ) * (((s : ℂ) - T) * markedPrimeTail 4 1 s (-0)))
      (taperWeight T u v * markedPrimeTail 4 1 v (-u) -
        (taperDecay u : ℂ) * markedPrimeTail 4 1 v (-0)) v := by
  have hx : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) v := Complex.ofRealCLM.hasDerivAt
  have hw : HasDerivAt (fun s : ℝ => ((s : ℂ) - T) * phase u s) (taperWeight T u v) v := by
    apply ((hx.sub_const (T : ℂ)).mul (hasDerivAt_ordinateWave u v)).congr_deriv
    unfold ordinateWaveDerivative taperWeight
    ring
  apply ((hw.mul (tail_deriv u v)).sub
    (((hx.sub_const (T : ℂ)).mul (tail_deriv 0 v)).const_mul (taperDecay u : ℂ))).congr_deriv
  linear_combination ((v : ℂ) - T) * tail_cancel u v

/-- Exact signed tail law, valid even without RH. -/
theorem taperedTail_factor (T u : ℝ) :
    taperedTail T u = taperDecay u * taperedTail T 0 := by
  let f := fun v => taperWeight T u v * markedPrimeTail 4 1 v (-u)
  let g := fun v => markedPrimeTail 4 1 v (-0)
  have hf : Continuous f := by
    exact (by unfold taperWeight phase; fun_prop : Continuous (taperWeight T u)).mul (tail_cont u)
  have hg : Continuous g := tail_cont 0
  have hi : (∫ v in (1:ℝ)..T, f v - (taperDecay u : ℂ) * g v) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => tail_primitive T u v)
      ((hf.sub (continuous_const.mul hg)).intervalIntegrable 1 T)]
    rw [tail_start u, tail_start 0]
    ring
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable 1 T)
    ((hg.intervalIntegrable 1 T).const_mul _), intervalIntegral.integral_const_mul,
    sub_eq_zero] at hi
  change (∫ v in (1:ℝ)..T, f v).re = _
  rw [hi, Complex.re_ofReal_mul]
  simp [taperedTail, taperWeight, phase, g]

/-- Sharp dependence on the interval length with the cutoff-four constant.
This bound also controls errors of difference quotients as the interval shrinks. -/
theorem taperedTail_increment {T S : ℝ} (h : T ≤ S) (u : ℝ) :
    |taperedTail S u - taperedTail T u| ≤ taperDecay u * ((S-T) / (4 * Real.pi)) := by
  have he (y : ℝ) : taperedTail y 0 = (∫ v in (1:ℝ)..y, markedPrimeTail 4 1 v 0).re := by
    simp [taperedTail, taperWeight, phase]
  have hi (y : ℝ) : IntervalIntegrable (fun v => markedPrimeTail 4 1 v 0) volume 1 y := by
    simpa using (tail_cont 0).intervalIntegrable 1 y
  have hb (v : ℝ) (_ : v ∈ uIoc T S) : ‖markedPrimeTail 4 1 v 0‖ ≤ 1 / (4 * Real.pi) := by
    rw [tail_zero, norm_neg, mul_comm]
    simpa using norm_prefixCorrection_le (X := 4) (by decide) 1 v
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun v => markedPrimeTail 4 1 v 0) hb
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hn
  rw [taperedTail_factor S u, taperedTail_factor T u, ← mul_sub, abs_mul,
    abs_of_pos (show 0 < taperDecay u from Real.exp_pos _), he, he, ← Complex.sub_re,
    intervalIntegral.integral_interval_sub_left (hi S) (hi T)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (Complex.abs_re_le_norm _).trans (hn.trans_eq (by ring))

theorem taperedTail_decay_bound {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    |taperedTail T u| ≤ taperDecay u * ((T-1) / (4 * Real.pi)) := by
  have hz : taperedTail 1 u = 0 := by simp [taperedTail]
  simpa only [hz, sub_zero] using taperedTail_increment hT u

#print axioms taperedTail_factor
#print axioms taperedTail_increment

end RiemannResearch.Analysis.PrimeCountingWindow
