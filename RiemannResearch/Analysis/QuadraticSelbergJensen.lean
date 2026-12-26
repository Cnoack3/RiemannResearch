/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergSine
import RiemannResearch.Analysis.OrdinateFourierRigidity
import RiemannResearch.RH.CompactFrequencyMellinEntire
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A linear count for vanishing sine responses

The difference of the two reflected Fourier transforms is entire of exponential
type. On the real axis it vanishes exactly at the zeros of the imaginary part of
the response. Positive second moment excludes the identically zero case.
-/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
open RiemannResearch.RH.Pareto.SpectralObstruction
open RiemannResearch.Analysis.OrdinateRigidity
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

/-- The constants are independent of the frequency cutoff and of the finite
set of distinct positive frequencies. -/
theorem sine_zero_bound {B : ℝ} (μ : Measure (Set.Icc (-B) B)) [IsFiniteMeasure μ]
    (h₂ : 0 < ∫ x, (x : ℝ)^2 ∂μ) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ T : ℝ, 0 ≤ T → ∀ S : Finset ℝ,
      (∀ t ∈ S, 0 < t ∧ t ≤ T ∧
        (∫ x, ((x : ℝ) : ℂ) * Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * Complex.I) ∂μ).im = 0) →
      (S.card : ℝ) ≤ C * (H + T) := by
  let ν := μ.map (fun x : Set.Icc (-B) B => (x : ℝ))
  let b : ℝ → ℂ := Complex.ofReal
  let f : ℂ → ℂ := fun z => densityFourier ν b (-z) - densityFourier ν b z
  let L := max B 0
  have hL : 0 ≤ L := le_max_right _ _
  have hm : AEMeasurable (fun x : Set.Icc (-B) B => (x : ℝ)) μ :=
    continuous_subtype_val.measurable.aemeasurable
  have hsupp : ∀ᵐ u ∂ν, |u| ≤ L := by
    apply (ae_map_iff hm (show MeasurableSet {u : ℝ | |u| ≤ L} from
      measurableSet_le measurable_id.abs measurable_const)).mpr
    exact Filter.Eventually.of_forall fun x =>
      (abs_le.mpr x.property).trans (le_max_left B 0)
  have hb : Integrable b ν := by
    refine (integrable_const L).mono' Complex.continuous_ofReal.aestronglyMeasurable ?_
    filter_upwards [hsupp] with u hu
    simpa only [b, Complex.norm_real, Real.norm_eq_abs] using hu
  have hd := densityFourier_differentiable L hL ν b hb hsupp
  have hf : Differentiable ℂ f := (hd.comp differentiable_id.neg).sub hd
  let A := ∫ u, ‖b u‖ ∂ν
  have hg (z : ℂ) : ‖f z‖ ≤ max 1 (A + A) * Real.exp (L * ‖z‖) := by
    apply (norm_sub_le _ _).trans
    have hn := densityFourier_norm_le_exp L ν b hb hsupp (-z)
    rw [norm_neg] at hn
    apply (add_le_add hn (densityFourier_norm_le_exp L ν b hb hsupp z)).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  let R (t : ℝ) := ∫ x, ((x : ℝ) : ℂ) *
    Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * Complex.I) ∂μ
  have hz (t : ℝ) : f t = 0 ↔ (R t).im = 0 := by
    have h₁ : densityFourier ν b (-(t : ℂ)) = R t := by
      unfold densityFourier ν R
      rw [integral_map hm (by unfold b; fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change ((x : ℝ) : ℂ) * _ = _
      congr 2
      ring
    have h₂' : densityFourier ν b (t : ℂ) = conj (R t) := by
      unfold densityFourier ν R
      rw [integral_map hm (by unfold b; fun_prop), ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [b, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
      congr 2
      ring
    rw [show f t = R t - conj (R t) by unfold f; rw [h₁, h₂'], sub_eq_zero,
      eq_comm, Complex.conj_eq_iff_im]
  have ha : ∃ a : ℂ, f a ≠ 0 := by
    by_contra! hzero
    apply h₂.ne'
    apply log_prime_sine
    intro p _
    exact (hz (Real.log (p : ℝ))).mp (hzero _)
  obtain ⟨a, ha⟩ := ha
  obtain ⟨C,H,hC,hH,hbound⟩ := positive_zero_bound f hf (le_max_left _ _) hL hg ha
  refine ⟨C,H,hC,hH,fun T hT S hS => hbound (H + T) (le_add_of_nonneg_right hT) S ?_⟩
  intro t ht
  obtain ⟨hp,hle,he⟩ := hS t ht
  exact ⟨hp, hle.trans (le_add_of_nonneg_left hH.le), (hz t).mpr he⟩

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sine_zero_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sine_zero_bound

end RiemannResearch.Analysis.QuadraticSelbergWindow
