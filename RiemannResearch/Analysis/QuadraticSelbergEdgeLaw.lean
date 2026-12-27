/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergEmpirical
import RiemannResearch.Analysis.QuadraticSelbergExcess
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergFixedPrime
import RiemannResearch.Analysis.QuadraticSelbergHarmonic
import RiemannResearch.Analysis.QuadraticSelbergPairSeries
import RiemannResearch.Analysis.QuadraticSelbergPeakMass
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.Analysis.QuadraticSelbergParseval
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.Analysis.QuadraticSelbergWindow
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# The exact upper endpoint of the localized Selberg law

Build a weak limit of the cosine sums on the sharp interval
[-Q,Q], with Q the total charge. Uniform continuity transfers every
continuous real test from these sums to the arithmetic residual.
In particular, a single compact probability law represents all sine
limits. The positive lower density of high readings gives a common
positive prefactor in the lower bound on all even moments.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

private theorem compact_test_error {a b : ℕ → ℝ} {A B : ℝ}
    (ha : ∀ j, |a j| ≤ A) (hb : ∀ j, |b j| ≤ B)
    (he : Tendsto (fun j => a j - b j) atTop (𝓝 0))
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun j => f (a j) - f (b j)) atTop (𝓝 0) := by
  let C := max A B
  have hu : UniformContinuousOn f (Set.Icc (-C) C) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hc⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [Metric.tendsto_nhds.mp he δ hδ] with j hj
  rw [dist_zero_right, ← dist_eq_norm] at hj ⊢
  have h₁ : a j ∈ Set.Icc (-C) C := abs_le.mp ((ha j).trans (le_max_left _ _))
  have h₂ : b j ∈ Set.Icc (-C) C := abs_le.mp ((hb j).trans (le_max_right _ _))
  exact hc (a j) h₁ (b j) h₂ hj

/-- One subsequence transfers every continuous real test of the actual
arithmetic residual to a measure on the sharp closed interval. -/
theorem edge_subsequence (rh : RiemannHypothesis) :
    ∃ μ : ProbabilityMeasure (Set.Icc (-totalCharge) totalCharge),
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ f : ℝ → ℝ, Continuous f →
        Tendsto (fun k => (∑ j ∈ Finset.range (n k + 1), f (residual j)) /
          ((n k + 1 : ℕ) : ℝ)) atTop
          (𝓝 (∫ x, f (x : ℝ) ∂(μ : Measure (Set.Icc (-totalCharge) totalCharge)))) := by
  let g (j : ℕ) := ∑' ρ, cosTerm j ρ
  have hg (j : ℕ) : |g j| ≤ totalCharge := by
    rw [← Real.norm_eq_abs]
    have hn := (summable_cosTerm j).norm
    refine (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum ?_ summable_charge)
    intro ρ
    simp only [cosTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (charge_nonneg ρ)]
    exact mul_le_of_le_one_right (charge_nonneg _) (Real.abs_cos_le_one _)
  let x : ℕ → Set.Icc (-totalCharge) totalCharge := fun j => ⟨g j, abs_le.mp (hg j)⟩
  obtain ⟨μ, n, hn, h⟩ := CompactSpace.tendsto_subseq (empiricalLaw x)
  refine ⟨μ, n, hn, ?_⟩
  intro f hf
  let F (t : Set.Icc (-totalCharge) totalCharge) := f (t : ℝ)
  have hc : Continuous F := hf.comp continuous_subtype_val
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
    (BoundedContinuousFunction.mkOfCompact ⟨F, hc⟩)
  obtain ⟨A, ha⟩ := residual_bounded rh
  have he := (cesaro_zero (compact_test_error ha hg (mellin_expansion rh) f hf)).comp
    hn.tendsto_atTop
  have hh := he.add ht
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [] with k
  change (∑ j ∈ Finset.range (n k + 1), (f (residual j) - f (g j))) /
      ((n k + 1 : ℕ) : ℝ) +
    (∫ t, F t ∂(empiricalLaw x (n k) : Measure (Set.Icc (-totalCharge) totalCharge))) = _
  rw [integral_empiricalLaw, smul_eq_mul, Finset.sum_sub_distrib, sub_div, mul_comm]
  simp only [F, x, ← div_eq_mul_inv, sub_add_cancel]

/-- Real integral formula for the weighted sine response at any real frequency. -/
theorem sineSignal_real {B : ℝ} (μ : Measure (Set.Icc (-B) B)) [IsFiniteMeasure μ]
    (t : ℝ) : sineSignal μ t = ∫ x, (x : ℝ) * Real.sin (t * (x : ℝ)) ∂μ := by
  let F (x : Set.Icc (-B) B) := ((x : ℝ) : ℂ) *
    Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * Complex.I)
  have hc : Continuous F := by unfold F; fun_prop
  have hi : Integrable F μ :=
    integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  change (∫ x, F x ∂μ).im = _
  have him : (∫ x, (F x).im ∂μ) = (∫ x, F x ∂μ).im := integral_im hi
  rw [← him]
  simp only [F, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  simp only [Complex.exp_im, ← Complex.ofReal_mul, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, Real.exp_zero, one_mul]

private theorem edge_mass (rh : RiemannHypothesis)
    (μ : Measure (Set.Icc (-totalCharge) totalCharge)) {n : ℕ → ℕ}
    (hn : StrictMono n) {b : ℝ} (hb : b < totalCharge)
    (ht : Tendsto (fun k => (∑ j ∈ Finset.range (n k + 1), max (residual j - b) 0) /
      ((n k + 1 : ℕ) : ℝ)) atTop
      (𝓝 (∫ x, max ((x : ℝ) - b) 0 ∂μ))) :
    0 < μ {x | b < (x : ℝ)} := by
  by_contra h
  have he : (fun x : Set.Icc (-totalCharge) totalCharge =>
      max ((x : ℝ) - b) 0) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    have ha : ∀ᵐ (x : Set.Icc (-totalCharge) totalCharge) ∂μ, ¬ b < (x : ℝ) := by
      rw [ae_iff]
      simp only [not_not]
      exact le_antisymm (le_of_not_gt h) bot_le
    filter_upwards [ha] with x hx
    exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))
  rw [integral_congr_ae he, integral_zero] at ht
  have hsmall : SmallMean (fun j => residual j - b) := by
    intro ε hε hneg
    obtain ⟨k, hk, hn'⟩ := ((ht.eventually (ge_mem_nhds hε)).and
      (((tendsto_add_atTop_nat 1).comp hn.tendsto_atTop).eventually hneg)).exists
    exact hn' ((div_le_iff₀ (by positivity : 0 < ((n k + 1 : ℕ) : ℝ))).mp hk)
  apply (not_le_of_gt hb)
  apply (sharp_threshold rh b).mp
  intro ε hε H N
  obtain ⟨k, hk, hrow⟩ := smallMean_cap hsmall ε hε H N
  refine ⟨k, hk, fun r hr hrH => ?_⟩
  have hu : residual (k * r) - b ≤ 0 + ε := hrow r hr hrH
  linarith only [hu]

/-- The limiting sample law reaches the spectral endpoint in every
even moment. The coefficient c may depend on b but works for all n. -/
theorem edge_law (rh : RiemannHypothesis) :
    ∃ μ : ProbabilityMeasure (Set.Icc (-totalCharge) totalCharge),
      (∀ p : ℕ, sineLimit p =
        sineSignal (μ : Measure (Set.Icc (-totalCharge) totalCharge)) (Real.log (p : ℝ))) ∧
      energy = (∫ x, (x : ℝ)^2 ∂(μ : Measure (Set.Icc (-totalCharge) totalCharge))) ∧
      (∀ b : ℝ, b < totalCharge →
        0 < (μ : Measure (Set.Icc (-totalCharge) totalCharge)) {x | b < (x : ℝ)}) ∧
      ∀ b : ℝ, 0 < b → b < totalCharge → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
        c * b ^ (2 * n) ≤ ∫ x, (x : ℝ) ^ (2 * n)
          ∂(μ : Measure (Set.Icc (-totalCharge) totalCharge)) := by
  obtain ⟨μ, n, hn, ht⟩ := edge_subsequence rh
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [sineSignal_real]
    exact tendsto_nhds_unique ((tendsto_sineLimit rh p).comp hn.tendsto_atTop)
      (ht (fun x : ℝ => x * Real.sin (Real.log (p : ℝ) * x)) (by fun_prop))
  · exact tendsto_nhds_unique ((energy_limit rh).comp hn.tendsto_atTop)
      (ht (fun x => x ^ 2) (by fun_prop))
  · intro b hb
    exact edge_mass rh (μ : Measure (Set.Icc (-totalCharge) totalCharge)) hn hb
      (ht (fun x => max (x - b) 0) (by fun_prop))
  · intro b hb hb'
    obtain ⟨c, hc, hl⟩ := peak_even_powers rh hb hb'
    refine ⟨c, hc, fun m => ?_⟩
    exact ge_of_tendsto (ht (fun x => x ^ (2 * m)) (by fun_prop))
      ((hn.tendsto_atTop.eventually hl).mono fun _ h => h m)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.edge_subsequence' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge_subsequence

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.edge_law' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge_law

end RiemannResearch.Analysis.QuadraticSelbergWindow
