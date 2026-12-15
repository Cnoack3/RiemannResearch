import RiemannResearch.Analysis.UnfoldedRawSpectrum
import RiemannResearch.Analysis.TentSpectralPairing
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.UnfoldedZetaCovariance
import RiemannResearch.Analysis.UnfoldedPairComparison
import RiemannResearch.Analysis.DyadicGapVarianceDuality
import RiemannResearch.Analysis.CenteredPairCovariance
import RiemannResearch.Analysis.LogarithmicFejerPositiveMajorant
import Mathlib.Tactic

/-! # A translated tent identity and the power in any unit frequency interval

A translation of the Fourier test multiplies each distinct-label pair
by the cosine of its actual unfolded gap times the carrier frequency.
The bound is simultaneous over all translations.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open TentSpectralPairing MarkedFourierTail TentFourierInversion TentFourierIntegral
open DyadicPrimeGapZeroMode (ranks)
open DyadicGapVarianceDuality (triangle)

theorem shifted_phase {r : ℝ} (hr : 0 ≤ r) (u z : ℝ) :
    Integrable (fun ξ => tentTransform r (ξ-u) * Real.cos (2*Real.pi*ξ*z)) ∧
    (∫ ξ, tentTransform r (ξ-u) * Real.cos (2*Real.pi*ξ*z)) =
      tent r z * Real.cos (2*Real.pi*u*z) := by
  let g := fun ξ => wave ξ z * (tentTransform r ξ : ℂ)
  have hi : Integrable g := by
    have h := tentTransform_integrable_complex r
    have hc : Continuous (fun ξ => wave ξ z) := by unfold wave; fun_prop
    refine h.norm.mono' (hc.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
    exact ae_of_all _ fun ξ => by simp [g,wave_norm]
  have hx : (∫ ξ, g ξ) = (tent r z : ℂ) := integral_tentTransform_phase r hr z
  have hc := (hi.comp_sub_right u).const_mul (wave u z)
  have he (ξ : ℝ) : (wave u z * g (ξ-u)).re =
      tentTransform r (ξ-u) * Real.cos (2*Real.pi*ξ*z) := by
    have h : wave u z * wave (ξ-u) z = wave ξ z := by
      rw [wave,wave,wave,← Complex.exp_add]
      congr 1
      push_cast
      ring
    unfold g
    rw [← mul_assoc,h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    rw [wave,Complex.exp_ofReal_mul_I_re,mul_zero,sub_zero,mul_comm]
  constructor
  · have ha := hc.re
    change Integrable (fun ξ => (wave u z * g (ξ-u)).re) at ha
    simpa only [he] using ha
  · have ha : (∫ ξ, (wave u z * g (ξ-u)).re) = (∫ ξ, wave u z * g (ξ-u)).re :=
      integral_re hc
    simp_rw [he] at ha
    rw [ha,integral_const_mul,integral_sub_right_eq_self,hx,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im]
    rw [wave,Complex.exp_ofReal_mul_I_re,mul_zero,sub_zero,mul_comm]

theorem shifted_power {T r : ℝ} (hd : 0 < countD T) (hr : 0 ≤ r) (u : ℝ) :
    Integrable (fun ξ => tentTransform r (ξ-u) * rawPower T ξ) ∧
    (∫ ξ, tentTransform r (ξ-u) * rawPower T ξ) =
      r + factorial T (fun z => tent r z * Real.cos (2*Real.pi*u*z)) := by
  let f := fun i j (ξ : ℝ) =>
    tentTransform r (ξ-u) * Real.cos (2*Real.pi*ξ*(position T j - position T i))
  have hi (i j : ℕ) : Integrable (f i j) := (shifted_phase hr u _).1
  have hj (i : ℕ) : Integrable (fun ξ => ∑ j ∈ (ranks T).erase i, f i j ξ) :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have hk : Integrable (fun ξ => ∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i, f i j ξ) :=
    integrable_finsetSum _ (fun i _ => hj i)
  have he (ξ : ℝ) : tentTransform r (ξ-u) * rawPower T ξ =
      tentTransform r (ξ-u) +
        (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i, f i j ξ) / countD T := by
    rw [rawPower_eq hd,offDiagonal,mul_add,mul_one,← mul_div_assoc]
    simp only [Finset.mul_sum,f]
  simp_rw [he]
  have h := (transform_integrable r).comp_sub_right u
  refine ⟨h.add (hk.div_const _),?_⟩
  rw [integral_add h (hk.div_const _),integral_sub_right_eq_self,integral_transform hr,
    integral_div,integral_finsetSum _ (fun i _ => hj i),factorial,pairs]
  refine congrArg (fun x => r + x / countD T) (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => (shifted_phase hr u _).2

theorem shifted_power_le {T r : ℝ} (hd : 0 < countD T) (hr : 0 ≤ r) (u : ℝ) :
    (∫ ξ, tentTransform r (ξ-u) * rawPower T ξ) ≤ r + factorial T (tent r) := by
  rw [(shifted_power hd hr u).2]
  refine add_le_add le_rfl ?_
  unfold factorial pairs
  apply div_le_div_of_nonneg_right _ hd.le
  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
  exact mul_le_of_le_one_right (le_max_right _ _) (Real.cos_le_one _)

theorem localized_power {T r : ℝ} (hd : 0 < countD T) (hr : 0 ≤ r)
    (u : ℝ) {s : Set ℝ} (hs : ∀ ξ ∈ s, r * |ξ - u| ≤ 1 / 2) :
    r^2 * (∫ ξ in s, rawPower T ξ) ≤ 4 * (r + factorial T (tent r)) := by
  have hi := (shifted_power hd hr u).1.const_mul 4
  rw [← integral_const_mul]
  have hp (ξ : ℝ) : 0 ≤ 4 * (tentTransform r (ξ-u) * rawPower T ξ) :=
    mul_nonneg (by norm_num) (mul_nonneg (tentTransform_nonneg _ _) (rawPower_nonneg _ _))
  have hx (ξ : ℝ) (hξ : ξ ∈ s) :
      r^2 * rawPower T ξ ≤ 4 * (tentTransform r (ξ-u) * rawPower T ξ) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (FractionalFejer.tentTransform_lower hr (hs ξ hξ))
      (rawPower_nonneg _ _)
  refine (setIntegral_mono_of_nonneg (fun ξ _ => mul_nonneg (sq_nonneg _) (rawPower_nonneg _ _))
    hx hi.integrableOn).trans ((setIntegral_le_integral hi (ae_of_all _ hp)).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (shifted_power_le hd hr u) (by norm_num)

theorem unit_power :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      (∫ ξ in Icc u (u+1), rawPower T ξ) ≤ C := by
  obtain ⟨C,hC,h⟩ := triangle_envelope
  refine ⟨4*(2*C+2),by positivity,?_⟩
  filter_upwards [countD_atTop.eventually (eventually_gt_atTop 0),
    h 1 zero_le_one,(factorial_sub_triangle zero_le_one).eventually_lt_const zero_lt_one]
    with T hd hu hf
  intro u
  change factorial T (tent 1) - triangle T 1 < 1 at hf
  have hh := localized_power hd zero_le_one (u+1/2) (s:=Icc u (u+1)) (by
    intro ξ hξ
    rw [one_mul,abs_le]
    constructor <;> linarith [hξ.1,hξ.2])
  rw [one_pow,one_mul] at hh
  linarith only [hh,hu,hf]

end RiemannResearch.Analysis.ExactDyadicUnfolding
