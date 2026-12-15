import RiemannResearch.Analysis.FZTraceBound
import RiemannResearch.Analysis.FZTraceConvolution
import Mathlib.Tactic

/-!
# An unconditional one-log saving in translation mean

The real signed trace averages exactly to the continuous mass.
The norm costs only a bounded additive error by periodization.
This is a Haar mean over translations at each prescribed α.
-/

noncomputable section
open MeasureTheory AddCircle
open scoped Real Topology FourierTransform
namespace RiemannResearch.Analysis.FZInterval

theorem phaseTrace_mean {α S : ℝ} (ha : 0 < α) (hs : 1 ≤ S) (X : ℕ) (v : ℝ) :
    (∫ t, phaseTrace α S X v t ∂haarAddCircle) = ↑(∫ x, criticalDensity α S X x) := by
  have hk : 0 < twistRate α := by unfold twistRate; positivity
  have hL := Real.log_nonneg hs
  have hm : 0 ≤ ⌈10 * Real.log S / twistRate α⌉ := by
    exact_mod_cast (show (0:ℝ) ≤ 10 * Real.log S / twistRate α by positivity).trans (Int.le_ceil _)
  have h := phaseTrace_coeff α S X v 0 (Finset.mem_Icc.mpr ⟨by omega,hm⟩)
  rw [← integral_complex_ofReal]
  simpa [fourierCoeff, twistTerm, criticalTwist_eq, criticalDensity]
    using h

theorem phaseTrace_norm_mean {α : ℝ} (ha : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S : ℝ} {X : ℕ}, 1 ≤ S → 1 < X → (X:ℝ) ≤ S →
      ∀ v : ℝ, (∫ t, ‖phaseTrace α S X v t‖ ∂haarAddCircle) ≤
        (∫ x, criticalDensity α S X x) + 2*B := by
  obtain ⟨B,hB,h⟩ := twist_trace_error ha
  refine ⟨B,hB,?_⟩
  intro S X hs hx hX v
  let P := phaseTrace α S X v
  have hi : Integrable P haarAddCircle := wave_haar_integrable (phaseTrace_continuous _ _ _ _)
  have he (t : UnitAddCircle) : ‖P t‖ ≤ (P t).re + 2*B := by
    obtain ⟨u,rfl⟩ := Quotient.exists_rep t
    unfold P
    rw [phaseTrace_shift]
    have h1 := h hs hx hX (v+u)
    have hp : 0 ≤ sampledSquare α S X (v+u) :=
      tsum_nonneg fun j => by unfold gaussianSample; positivity
    have hr := (Complex.re_le_norm _).trans h1
    rw [Complex.sub_re, Complex.ofReal_re] at hr
    have hn := norm_le_norm_add_norm_sub (sampledSquare α S X (v+u):ℂ) (twistTrace α S X (v+u))
    rw [Complex.norm_real, Real.norm_of_nonneg hp] at hn
    linarith
  refine (integral_mono hi.norm (hi.re.add (integrable_const (2*B))) he).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi.re (integrable_const (2*B)), integral_re hi, integral_const]
  unfold P
  rw [phaseTrace_mean ha hs]
  simp

theorem phaseTrace_mean_polylog {α : ℝ} (ha : 0 < α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {S : ℝ} {X : ℕ}, 2 ≤ S → 1 < X → (X:ℝ)^2 ≤ S →
      ∀ v : ℝ, (∫ t, ‖phaseTrace α S X v t‖ ∂haarAddCircle) ≤
        D * S * (1 + Real.log S)^2 * (1 + Real.log X)^2 := by
  obtain ⟨B,hb,hB⟩ := phaseTrace_norm_mean ha
  obtain ⟨C,hc,hC⟩ := gaussian_taper_mean
  refine ⟨C*α + 2*B,by positivity,?_⟩
  intro S X hs hx hX v
  have hs' : 1 ≤ S := by linarith
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx.le
  have h1 := Real.log_nonneg hx'
  have h2 := Real.log_nonneg hs'
  have hl : 1 ≤ S * (1 + Real.log S)^2 * (1 + Real.log X)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hs'
      (one_le_pow₀ (by linarith))) (one_le_pow₀ (by linarith))
  refine (hB hs' hx (by nlinarith) v).trans ?_
  linarith only [(hC ha hs hx hX).2, mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*B)]

#print axioms phaseTrace_mean_polylog

end RiemannResearch.Analysis.FZInterval
