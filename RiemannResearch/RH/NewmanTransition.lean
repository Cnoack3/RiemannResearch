/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.LiCriterionImport.Lc.XiZeros
import RiemannResearch.RH.DeBruijnNewmanObstructions
import RiemannResearch.RH.LiCoefficientObstructions
import RiemannResearch.RH.RiemannHypothesisStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real-zero times under RH

For the actual heat family the identification at time zero, the threshold
theorem and Rodgers–Tao nonnegativity (https://arxiv.org/abs/1801.05914)
are explicit inputs.
-/

set_option autoImplicit false
noncomputable section

namespace RiemannResearch.RH.ClassicalObstruction

theorem liXi_zero_iff_strip_zero (s : ℂ) :
    liXi s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  have h : liXi s = XiZeros.riemannXi s := by
    unfold liXi XiZeros.riemannXi
    ring
  rw [h, XiZeros.xi_zeros_are_nontrivial_zeros]
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ρ.property
  · intro hs
    exact ⟨⟨s, hs⟩, rfl⟩

/-- Both directions use the normalization s = (1 + iz)/2. -/
theorem newman_zero_time_iff_RH (hid : NewmanZeroTimeIdentificationTarget) :
    newmanAllZerosReal 0 ↔ RiemannHypothesis := by
  rw [riemannHypothesis_iff_strip_zeros_on_line]
  constructor
  · intro h s hz h₀ h₁
    have he : (1 : ℂ) / 2 + Complex.I * (-Complex.I * (2*s-1)) / 2 = s := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I]
      ring
    have ha := h (-Complex.I * (2*s-1)) ((hid _).mpr (by
      rw [he, liXi_zero_iff_strip_zero]
      exact ⟨hz, h₀, h₁⟩))
    norm_num [Complex.mul_im, Complex.mul_re] at ha
    linarith
  · intro h z hz
    obtain ⟨hs,h₀,h₁⟩ := (liXi_zero_iff_strip_zero _).mp ((hid z).mp hz)
    have ha := h _ hs h₀ h₁
    norm_num [Complex.div_re, Complex.normSq_apply, Complex.mul_re] at ha
    linarith

/-- Sharp transition at time zero, including an actual nonreal root at
each strictly negative time. No simplicity assumption is used. -/
theorem newman_transition_of_RH (hRH : RiemannHypothesis)
    (hid : NewmanZeroTimeIdentificationTarget) (hth : NewmanThresholdTarget)
    (hrt : 0 ≤ deBruijnNewmanConstant) :
    deBruijnNewmanConstant = 0 ∧ (∀ t : ℝ, newmanAllZerosReal t ↔ 0 ≤ t) ∧
      ∀ t : ℝ, t < 0 → ∃ z : ℂ, newmanHeat t z = 0 ∧ z.im ≠ 0 := by
  have he := le_antisymm ((hth.2.2 0).mp ((newman_zero_time_iff_RH hid).mpr hRH)) hrt
  have ht (t : ℝ) : newmanAllZerosReal t ↔ 0 ≤ t := by rw [hth.2.2 t, he]
  refine ⟨he, ht, ?_⟩
  intro t htneg
  have hn : ¬ newmanAllZerosReal t := mt (ht t).mp (not_le.mpr htneg)
  unfold newmanAllZerosReal at hn
  obtain ⟨z, hz⟩ := Classical.not_forall.mp hn
  refine ⟨z, ?_, fun he => hz fun _ => he⟩
  by_contra h
  exact hz fun hz' => (h hz').elim

#print axioms newman_transition_of_RH

end RiemannResearch.RH.ClassicalObstruction
