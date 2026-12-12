import RiemannResearch.Analysis.RunRightTail
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform control on a fixed compact edge

Once the real heat exponent is nonpositive, the absolute value of the
logarithmic derivative on the fixed edge bounds the full kernel for all
nonnegative centers. Each of the three remaining edges can be treated
separately. The bound is allowed to depend on the edge and the slope.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns

/-- Only compactness and the absence of zeros and poles are needed for
this constant. The center h does not enter. -/
theorem runEdge_bound {j : ℕ} {a b : ℝ} (hab : a ≤ b) (p : ℝ → ℂ)
    (hp : Continuous p)
    (hne : ∀ x ∈ Icc a b, p x ≠ 1 ∧ riemannZeta (p x) ≠ 0)
    (hex : ∀ x ∈ Icc a b, (p x).re + ((p x).re^2 - (p x).im^2)/(4*(j:ℝ)) ≤ 0) :
    ∃ C : ℝ, ∀ h : ℝ, 0 ≤ h →
      ‖∫ x in a..b, runKernel j h (p x)‖ ≤ C * |b - a| := by
  have hc : ContinuousOn (fun x => -logDeriv riemannZeta (p x)) (Icc a b) := by
    intro x hx
    obtain ⟨hx₁, hx₀⟩ := hne x hx
    have hz := Zeta23.riemannZeta_analyticOnNhd_compl_one (p x) (by simpa using hx₁)
    have hd : ContinuousAt (fun z => logDeriv riemannZeta z) (p x) :=
      hz.deriv.continuousAt.div hz.continuousAt hx₀
    exact (hd.neg.comp hp.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hc.norm).bddAbove
  refine ⟨C, fun h hh => ?_⟩
  have hb (x : ℝ) (hx : x ∈ uIoc a b) : ‖runKernel j h (p x)‖ ≤ C := by
    rw [uIoc_of_le hab] at hx
    have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
    rw [runKernel_norm]
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh (hex x hx'))
    have hnorm : ‖-logDeriv riemannZeta (p x)‖ ≤ C := hC ⟨x, hx', rfl⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans hnorm
  simpa only [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := fun x => runKernel j h (p x)) hb

theorem runScale_tendsto {j : ℕ} (hj : 4 ≤ j) : Tendsto (runScale j) atTop atTop := by
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have he : Tendsto (fun h : ℝ => h / 2 + (h / (j : ℝ)) / 16) atTop atTop := by
    apply tendsto_atTop.mpr
    intro c
    filter_upwards [eventually_ge_atTop (2 * c), eventually_ge_atTop (0 : ℝ)] with h hc hh
    have hh' : c ≤ h / 2 := by linarith only [hc]
    exact hh'.trans (le_add_of_nonneg_right (by positivity))
  exact Real.tendsto_exp_atTop.comp he

theorem runEdgeLimit {j : ℕ} (hj : 4 ≤ j) {a b : ℝ} (hab : a ≤ b)
    (p : ℝ → ℂ) (hp : Continuous p)
    (hne : ∀ x ∈ Icc a b, p x ≠ 1 ∧ riemannZeta (p x) ≠ 0)
    (hex : ∀ x ∈ Icc a b, (p x).re + ((p x).re^2 - (p x).im^2)/(4*(j:ℝ)) ≤ 0) :
    Tendsto (fun h : ℝ => (∫ x in a..b, runKernel j h (p x)) / (runScale j h : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := runEdge_bound hab p hp hne hex
  apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := C * |b - a|)).div_atTop
    (runScale_tendsto hj))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (runScale_pos j h)]
  exact div_le_div_of_nonneg_right (hC h hh) (runScale_pos j h).le

#print axioms runEdge_bound
#print axioms runEdgeLimit

end RiemannResearch.Analysis.PrimeRuns
