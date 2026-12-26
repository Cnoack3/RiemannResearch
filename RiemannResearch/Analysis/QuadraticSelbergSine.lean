/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergPrimeRigidity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FunProp
import Lean.Util.CollectAxioms

/-!
# Sine samples at the logarithms of primes

Reflection sends the weighted exponential to its negative conjugate.
Adding the reflected measure lets the imaginary part alone detect a
nonzero second moment.
-/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

theorem log_prime_sine {B : ℝ} (μ : Measure (Set.Icc (-B) B)) [IsFiniteMeasure μ]
    (hp : ∀ p : ℕ, p.Prime →
      (∫ x, ((x : ℝ) : ℂ) * Complex.exp (Real.log (p : ℝ) * ((x : ℝ) : ℂ) * Complex.I) ∂μ).im = 0) :
    (∫ x, (x : ℝ) ^ 2 ∂μ) = 0 := by
  let τ : Set.Icc (-B) B → Set.Icc (-B) B := fun x =>
    ⟨-(x : ℝ), neg_le_neg x.property.2, by simpa only [neg_neg] using neg_le_neg x.property.1⟩
  have ht : Continuous τ := continuous_subtype_val.neg.subtype_mk _
  have hz : (fun x : Set.Icc (-B) B => (x : ℝ)) =ᵐ[μ + μ.map τ] 0 := by
    refine log_prime_rigidity_ae _ _ continuous_subtype_val ?_
    intro p h
    let g : Set.Icc (-B) B → ℂ := fun x =>
      ((x : ℝ) : ℂ) * Complex.exp (Real.log (p : ℝ) * ((x : ℝ) : ℂ) * Complex.I)
    have hc : Continuous g := by unfold g; fun_prop
    have hi (ν : Measure (Set.Icc (-B) B)) [IsFiniteMeasure ν] : Integrable g ν :=
      integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
    have hg : (fun x => g (τ x)) = (fun x => -conj (g x)) := by
      funext x
      change (((-(x : ℝ)) : ℝ) : ℂ) * Complex.exp
        (Real.log (p : ℝ) * (((-(x : ℝ)) : ℝ) : ℂ) * Complex.I) = -conj (g x)
      unfold g
      rw [Complex.ofReal_neg, map_mul, ← Complex.exp_conj, map_mul, map_mul,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, mul_neg,
        neg_mul]
    change (∫ x, g x ∂(μ + μ.map τ)) = 0
    rw [integral_add_measure (hi μ) (hi (μ.map τ)),
      integral_map ht.measurable.aemeasurable hc.aestronglyMeasurable, hg,
      integral_neg, integral_conj]
    have him : (∫ x, g x ∂μ).im = 0 := hp p h
    apply Complex.ext <;> simp [him]
  have ha : (fun x : Set.Icc (-B) B => (x : ℝ)) =ᵐ[μ] 0 :=
    hz.filter_mono (ae_mono (Measure.le_add_right le_rfl))
  have h : (fun t : Set.Icc (-B) B => (t : ℝ)^2) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [ha] with t ht'
    simp [ht']
  rw [integral_congr_ae h, integral_zero]

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.log_prime_sine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_prime_sine

end RiemannResearch.Analysis.QuadraticSelbergWindow
