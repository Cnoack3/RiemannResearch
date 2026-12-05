/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandContourSplit
import RiemannResearch.Analysis.FourierL1L2Plancherel

/-! # Band energy of a finite transform on the physical height interval

At phase frequency α log T the band energy is bounded by the physical
squared density divided by the unfolding scale. The constant is independent
of the band radius and the density may depend on the cutoff. This is
Plancherel after extension by zero and a change of frequency variable.
Source for the normalization and strategy is the project's
`MontgomeryPrimeProbePlancherel` and `FourierL1L2Plancherel`.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology FourierTransform ENNReal
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate MontgomeryPositiveGap ZeroOrdinate

def bandTransform (f : ℝ → ℝ) (a b T α : ℝ) : ℂ :=
  ∫ t in a..b, ZeroOrdinate.phase (α * Real.log T) t * (f t : ℂ)

private theorem bandTransform_fourier (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (T α : ℝ) :
    bandTransform f a b T α =
      𝓕 ((Ioc a b).indicator (fun t => (f t : ℂ))) (-unfoldingScale T * α) := by
  rw [Real.fourier_real_eq_integral_exp_smul, bandTransform, intervalIntegral.integral_of_le hab,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioc a b
  · simp only [indicator_of_mem ht, smul_eq_mul, ZeroOrdinate.phase, unfoldingScale]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]
  · simp [ht]

private theorem bandInput_memLp {f : ℝ → ℝ} (hf : Measurable f) {a b E : ℝ}
    (he : ∀ t ∈ Ioc a b, |f t| ≤ E) (p : ENNReal) :
    MemLp ((Ioc a b).indicator (fun t => (f t : ℂ))) p := by
  let g := (Ioc a b).indicator fun t => (f t : ℂ)
  let m := (Ioc a b).indicator fun _ => E
  have hm : MemLp m p := by apply memLp_indicator_const p measurableSet_Ioc; exact Or.inr (by simp)
  have hg : Measurable g :=
    (Complex.continuous_ofReal.measurable.comp hf).indicator measurableSet_Ioc
  have hle (t : ℝ) : ‖g t‖ ≤ m t := by
    by_cases ht : t ∈ Ioc a b
    · simpa [g,m,ht,Real.norm_eq_abs] using he t ht
    · simp [g,m,ht]
  exact hm.mono' hg.aestronglyMeasurable (Eventually.of_forall hle)

theorem bandTransform_energy_le {f : ℝ → ℝ} (hf : Measurable f) {a b T B E : ℝ}
    (hab : a ≤ b) (he : ∀ t ∈ Ioc a b, |f t| ≤ E) (hT : 1 < T) (hB : 0 ≤ B) :
    (∫ α in (-B)..B, ‖bandTransform f a b T α‖^2) ≤ (∫ t in a..b, f t ^ 2) / unfoldingScale T := by
  let g := (Ioc a b).indicator fun t => (f t : ℂ)
  have hi := memLp_one_iff_integrable.mp (bandInput_memLp hf he 1)
  have h2 := bandInput_memLp hf he 2
  have hf2 : MemLp (𝓕 g) 2 :=
    (Lp.memLp (𝓕 (h2.toLp g) : Lp ℂ 2 (volume : Measure ℝ))).ae_eq
      (RiemannResearch.Analysis.fourier_toLp_ae_eq_of_integrable hi h2)
  have hFi := (memLp_two_iff_integrable_sq_norm hf2.1).mp hf2
  let s := unfoldingScale T
  have hs : 0 < s := div_pos (Real.log_pos hT) (by positivity)
  let F := fun u : ℝ => ‖𝓕 g u‖^2
  have hu : (∫ α in (-B)..B, F (-s * α)) = (∫ u in (-(s*B))..(s*B), F u) / s := by
    rw [intervalIntegral.integral_comp_mul_left F (neg_ne_zero.mpr hs.ne'), neg_mul_neg, neg_mul,
      intervalIntegral.integral_symm]
    simp only [smul_eq_mul, inv_neg, neg_mul_neg, div_eq_mul_inv, mul_comm]
  have hh : (∫ u in (-(s*B))..(s*B), F u) ≤ ∫ t in a..b, f t^2 := by
    rw [intervalIntegral.integral_of_le (neg_le_self (mul_nonneg hs.le hB))]
    apply (setIntegral_le_integral hFi (Eventually.of_forall fun _ => sq_nonneg _)).trans
    rw [RiemannResearch.Analysis.integral_norm_sq_fourier_of_integrable hi h2]
    change (∫ t, ‖g t‖^2) ≤ _
    have hgs (t : ℝ) : ‖g t‖^2 = (Ioc a b).indicator (fun x => f x^2) t := by
      by_cases ht : t ∈ Ioc a b <;> simp [g,ht,Real.norm_eq_abs]
    simp only [hgs, integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le hab, le_refl]
  simp_rw [bandTransform_fourier f hab]
  exact hu.le.trans (div_le_div_of_nonneg_right hh hs.le)

theorem bandTransform_energy_le_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {a b T B : ℝ}
    (hab : a ≤ b) (hT : 1 < T) (hB : 0 ≤ B) :
    (∫ α in (-B)..B, ‖bandTransform f a b T α‖^2) ≤ (∫ t in a..b, f t ^ 2) / unfoldingScale T := by
  obtain ⟨t,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hf.abs.continuousOn
  exact bandTransform_energy_le hf.measurable hab (fun t ht => hmax ⟨ht.1.le, ht.2⟩) hT hB

end RiemannResearch.Analysis.MontgomeryPrimeTrace
