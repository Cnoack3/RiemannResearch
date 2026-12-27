/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# One weak limit for the Fourier responses and the second moment

For a bounded real sequence, take probability measures of the first M+1
observations, counting repetitions. Compactness gives a single subsequence
valid for all continuous test functions, even when the input lengths are
prescribed. We use this for the derivative of the Fourier transform at
logarithms of positive integers and for the square function.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

/-- The empirical Fourier response at the frequency log p. -/
def primeResponse (b : ℕ → ℝ) (p M : ℕ) : ℂ :=
  (∑ j ∈ Finset.range (M + 1), (b j : ℂ) *
    Complex.exp (Real.log (p : ℝ) * (b j : ℂ) * Complex.I)) / ((M + 1 : ℕ) : ℂ)

/-- The empirical probability law of a finite prefix, counting repeated values. -/
def empiricalLaw {X : Type*} [MeasurableSpace X] (x : ℕ → X) (M : ℕ) :
    ProbabilityMeasure X := by
  let N : ℝ≥0∞ := ((M + 1 : ℕ) : ℝ≥0∞)
  refine ⟨N⁻¹ • ∑ j ∈ Finset.range (M + 1), Measure.dirac (x j), ⟨?_⟩⟩
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  have h : (∑ j ∈ Finset.range (M + 1), Measure.dirac (x j) Set.univ) = N := by
    simp [N]
  rw [h, ENNReal.inv_mul_cancel (by unfold N; positivity) (by simp [N])]

/-- Its integral is the ordinary arithmetic mean on the prefix. -/
theorem integral_empiricalLaw {X E : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : ℕ → X) (M : ℕ) (f : X → E) :
    (∫ t, f t ∂(empiricalLaw x M : Measure X)) =
      ((M + 1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (M + 1), f (x j) := by
  change (∫ t, f t ∂(((M + 1 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ j ∈ Finset.range (M + 1), Measure.dirac (x j))) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

/-- Simultaneous convergence along a subsequence of arbitrary input lengths.
No growth assumption on L is needed. -/
theorem empirical_subseq (b : ℕ → ℝ) {B : ℝ} (hb : ∀ j, |b j| ≤ B) (L : ℕ → ℕ) :
    ∃ μ : ProbabilityMeasure (Set.Icc (-B) B), ∃ n : ℕ → ℕ, StrictMono n ∧
      (∀ p : ℕ, Tendsto (fun k => primeResponse b p (L (n k))) atTop
        (𝓝 (∫ x, ((x : ℝ) : ℂ) * Complex.exp (Real.log (p : ℝ) *
          ((x : ℝ) : ℂ) * Complex.I) ∂(μ : Measure (Set.Icc (-B) B))))) ∧
      Tendsto (fun k => (∑ j ∈ Finset.range (L (n k) + 1), (b j) ^ 2) /
        ((L (n k) + 1 : ℕ) : ℝ)) atTop
        (𝓝 (∫ x, (x : ℝ) ^ 2 ∂(μ : Measure (Set.Icc (-B) B)))) := by
  let x : ℕ → Set.Icc (-B) B := fun j => ⟨b j, abs_le.mp (hb j)⟩
  let P := fun k => empiricalLaw x (L k)
  obtain ⟨μ, n, hn, h⟩ := CompactSpace.tendsto_subseq P
  refine ⟨μ, n, hn, ?_, ?_⟩
  · intro p
    let F (t : Set.Icc (-B) B) := ((t : ℝ) : ℂ) *
      Complex.exp (Real.log (p : ℝ) * ((t : ℝ) : ℂ) * Complex.I)
    have hc : Continuous F := by unfold F; fun_prop
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
      (BoundedContinuousFunction.mkOfCompact ⟨F, hc⟩)
    apply ht.congr'
    filter_upwards [] with k
    change (∫ t, F t ∂(empiricalLaw x (L (n k)) : Measure (Set.Icc (-B) B))) = _
    rw [integral_empiricalLaw, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, primeResponse, div_eq_mul_inv, mul_comm]
  · let F (t : Set.Icc (-B) B) := (t : ℝ) ^ 2
    have hc : Continuous F := by unfold F; fun_prop
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
      (BoundedContinuousFunction.mkOfCompact ⟨F, hc⟩)
    apply ht.congr'
    filter_upwards [] with k
    change (∫ t, F t ∂(empiricalLaw x (L (n k)) : Measure (Set.Icc (-B) B))) = _
    rw [integral_empiricalLaw, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.empirical_subseq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms empirical_subseq

end RiemannResearch.Analysis.QuadraticSelbergWindow
