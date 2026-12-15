import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.MarkedFourierTail
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Exact tent inversion against two finite measures

Source: the actual-zero covariance note, sections 3–5. The two measures
can be different. This retains the two mixed terms in the centered
periodogram, and allows atoms with arbitrary repetitions.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.TentSpectralPairing
open TentFourierInversion TentFourierIntegral MarkedFourierTail

def wave (ξ x : ℝ) := Complex.exp (((2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I)

theorem wave_norm (ξ x : ℝ) : ‖wave ξ x‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem wave_add (ξ x y : ℝ) : wave ξ x * wave ξ y = wave ξ (x+y) := by
  rw [wave,wave,wave,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_conj (ξ x : ℝ) : conj (wave ξ x) = wave ξ (-x) := by
  unfold wave
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [mul_neg,Complex.ofReal_neg,neg_mul]

def amplitude (μ : Measure ℝ) (ξ : ℝ) := ∫ x, wave ξ (-x) ∂μ

theorem conj_amplitude (μ : Measure ℝ) (ξ : ℝ) :
    conj (amplitude μ ξ) = ∫ x, wave ξ x ∂μ := by
  simp only [amplitude, ← integral_conj, wave_conj, neg_neg]

private theorem swap_phase {g : ℝ → ℂ} (hg : Integrable g)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℝ → ℝ)
    (hk : Continuous k) :
    Integrable (fun ξ => g ξ * ∫ x, wave ξ (k x) ∂μ) ∧
    (∫ ξ, g ξ * ∫ x, wave ξ (k x) ∂μ) =
      ∫ x, (∫ ξ, g ξ * wave ξ (k x)) ∂μ := by
  have hi : Integrable (fun z : ℝ × ℝ => g z.1 * wave z.1 (k z.2)) (volume.prod μ) := by
    have hc : Continuous (fun z : ℝ × ℝ => wave z.1 (k z.2)) := by unfold wave; fun_prop
    apply (hg.norm.comp_fst μ).mono' ((hg.comp_fst μ).aestronglyMeasurable.mul
      hc.aestronglyMeasurable)
    exact ae_of_all _ fun z => by simp [norm_mul,wave_norm]
  constructor
  · simpa only [integral_const_mul] using hi.integral_prod_left
  · simp only [← integral_const_mul]
    exact integral_integral_swap (f := fun ξ x => g ξ * wave ξ (k x)) hi

def cross (μ ν : Measure ℝ) (f : ℝ → ℝ) :=
  ∫ x, (∫ y, f (y-x) ∂ν) ∂μ

def spectrum (μ ν : Measure ℝ) (r ξ : ℝ) :=
  (tentTransform r ξ : ℂ) * conj (amplitude ν ξ) * amplitude μ ξ

theorem integral_spectrum (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 ≤ r) :
    Integrable (spectrum μ ν r) ∧
      (∫ ξ, spectrum μ ν r ξ) = (cross μ ν (tent r) : ℂ) := by
  let g := fun ξ => (tentTransform r ξ : ℂ)
  have hg : Integrable g := tentTransform_integrable_complex r
  have hν := (swap_phase hg ν id continuous_id).1
  have hμ := swap_phase hν μ (fun x => -x) (by fun_prop)
  unfold spectrum
  simp only [conj_amplitude]
  refine ⟨hμ.1, hμ.2.trans ?_⟩
  unfold cross
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hx : Integrable (fun ξ => g ξ * wave ξ (-x)) := by
    apply hg.norm.mono' (hg.aestronglyMeasurable.mul
      (show Continuous (fun ξ => wave ξ (-x)) by unfold wave; fun_prop).aestronglyMeasurable)
    exact ae_of_all _ fun ξ => by simp [norm_mul,wave_norm]
  dsimp only
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ ξ, g ξ * wave ξ (-x) * (∫ y, wave ξ (id y) ∂ν) := by
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => mul_right_comm _ _ _
    _ = _ := by
      rw [(swap_phase hx ν id continuous_id).2]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [id_eq, mul_assoc, wave_add, neg_add_eq_sub]
      simpa only [g, wave, mul_comm (tentTransform r _ : ℂ)] using
        integral_tentTransform_phase r hr (y-x)

def centered (μ ν : Measure ℝ) (f : ℝ → ℝ) :=
  cross μ μ f - cross μ ν f - cross ν μ f + cross ν ν f

def power (μ ν : Measure ℝ) (ξ : ℝ) := ‖amplitude μ ξ - amplitude ν ξ‖^2

theorem centered_spectral (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ξ => tentTransform r ξ * power μ ν ξ) ∧
      (∫ ξ, tentTransform r ξ * power μ ν ξ) = centered μ ν (tent r) := by
  obtain ⟨ha,ha'⟩ := integral_spectrum μ μ hr
  obtain ⟨hb,hb'⟩ := integral_spectrum μ ν hr
  obtain ⟨hc,hc'⟩ := integral_spectrum ν μ hr
  obtain ⟨hd,hd'⟩ := integral_spectrum ν ν hr
  have e : (fun ξ => ((tentTransform r ξ * power μ ν ξ : ℝ) : ℂ)) =
      fun ξ => spectrum μ μ r ξ - spectrum μ ν r ξ - spectrum ν μ r ξ + spectrum ν ν r ξ := by
    funext ξ
    unfold power spectrum
    rw [Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sub]
    ring
  constructor
  · have hi := ((ha.sub hb).sub hc).add hd
    change Integrable (fun ξ => spectrum μ μ r ξ - spectrum μ ν r ξ -
        spectrum ν μ r ξ + spectrum ν ν r ξ) at hi
    rw [← e] at hi
    exact hi.re
  · apply Complex.ofReal_injective
    have hab : Integrable (fun ξ => spectrum μ μ r ξ - spectrum μ ν r ξ) := ha.sub hb
    have habc : Integrable (fun ξ => spectrum μ μ r ξ - spectrum μ ν r ξ - spectrum ν μ r ξ) := hab.sub hc
    rw [← integral_complex_ofReal, e, integral_add habc hd,
      integral_sub hab hc,integral_sub ha hb,ha',hb',hc',hd']
    simp [centered]

end RiemannResearch.Analysis.TentSpectralPairing
