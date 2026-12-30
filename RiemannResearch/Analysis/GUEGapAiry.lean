/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/

import RiemannResearch.Analysis.GUEGapRigidity
import RiemannResearch.Analysis.ConsecutiveOrdinateAiryGaps
import RiemannResearch.Probability.SineProcessExistence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sampling a chronological field with an inverse-square weight on its forward gap

A fixed bounded weight on the gap preserves the limiting field marginal of a
product law. For the growing weight n/(1+n g²), convergence of its mean to
the limiting model mass suffices. We first bound the error of truncation by
the missing mass. The specialization to the sheet retains the strong row,
Brownian limit and forward spacing hypotheses of ConsecutiveOrdinateAiryGaps.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators BoundedContinuousFunction
namespace RiemannResearch.Analysis.PrimePhasePassage.Chronological
open SharedArray ThreePrimeFirstGap RiemannResearch.Probability

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
  [SecondCountableTopology C(K, ℝ)] (order : RowOrder)

set_option maxHeartbeats 800000 in
/-- For the continuum sine realization, the ordinary unit shift is ergodic
by the separated Fredholm limits and the Palm law is the unit-window measure.
The arithmetic, strong-row and Brownian inputs are explicit. -/
theorem consecutive_airy_independent_of_sine_realization
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (brownian : ℝ → ProbabilityMeasure C(K, ℝ))
    (sheet : ProbabilityMeasure C(K, ℝ)) (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hB : Tendsto brownian atTop (𝓝 sheet))
    (hforward : GUESpacings (OrderedPalm.sinePalmPositions.map
      continuous_forwardPositions.measurable.aemeasurable)) :
    Tendsto (fun T => UniformLabels.law (starts T) (fun j => (actualField K order T j,gapsAt j)))
      atTop (𝓝 (sheet.prod (gapLaw OrderedPalm.sinePalmPositions))) ∧
      ProbabilityTheory.IndepFun Prod.fst Prod.snd
        ((sheet.prod (gapLaw OrderedPalm.sinePalmPositions)) :
          Measure (C(K, ℝ) × (ℤ → ℝ))) := by
  let P : Measure OrderedPalm.Config := (OrderedPalm.ordinarySine : Measure _)
  letI : IsProbabilityMeasure P := OrderedPalm.ordinarySine.property
  have hI : (∫⁻ x, (OrderedPalm.count x : ENNReal) ∂P) = 1 :=
    (OrderedPalm.ordinarySine_spec).2
  have hm : OrderedPalm.UnitMixing P :=
    @OrderedPalm.SineVoidLaw.unitMixing P inferInstance (OrderedPalm.ordinarySine_spec).1
  simp only [OrderedPalm.sinePalmPositions] at hforward ⊢
  exact consecutive_airy_of_ordered_window_law K order μ brownian sheet s hB P hI hm hforward

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Chronological.consecutive_airy_independent_of_sine_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms consecutive_airy_independent_of_sine_realization

/-- Chronological product limit with the fixed Janossy position law and its
Campbell Palm sequence. The ordinary sine realization identifies all finite rational-cut tests
of this trajectory through its single-window void probabilities. -/
theorem consecutive_airy_independent_of_janossy_positions
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (brownian : ℝ → ProbabilityMeasure C(K, ℝ))
    (sheet : ProbabilityMeasure C(K, ℝ)) (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hB : Tendsto brownian atTop (𝓝 sheet))
    (hforward : GUESpacings (OrderedPalm.Janossy.palmPositions.map
      continuous_forwardPositions.measurable.aemeasurable)) :
    Tendsto (fun T => UniformLabels.law (starts T) (fun j => (actualField K order T j,gapsAt j)))
      atTop (𝓝 (sheet.prod (gapLaw OrderedPalm.Janossy.palmPositions))) ∧
      ProbabilityTheory.IndepFun Prod.fst Prod.snd
        ((sheet.prod (gapLaw OrderedPalm.Janossy.palmPositions)) :
          Measure (C(K, ℝ) × (ℤ → ℝ))) := by
  let P : Measure OrderedPalm.Config := (OrderedPalm.Janossy.positionLaw : Measure _)
  letI : IsProbabilityMeasure P := OrderedPalm.Janossy.positionLaw.property
  have hs := OrderedPalm.Janossy.positionLaw_spec
  exact consecutive_airy_of_ordered_window_law K order μ brownian sheet s hB P hs.2
    (@OrderedPalm.SineVoidLaw.unitMixing P inferInstance hs.1) hforward

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Chronological.consecutive_airy_independent_of_janossy_positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms consecutive_airy_independent_of_janossy_positions

end RiemannResearch.Analysis.PrimePhasePassage.Chronological

namespace RiemannResearch.Analysis.GUEGapAiry
open GapResolvent GUEGapRigidity ThreePrimeFirstGap
open PrimePhasePassage PrimePhasePassage.Chronological

/-- The numerator uses the same normalization as the mean resolvent. -/
def weighted (f : ℕ → ℝ) (k n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, f j * kernel k (gap j)) / n

theorem weighted_const (c : ℝ) (k n : ℕ) :
    weighted (fun _ => c) k n = c * mean gap k n := by
  simp only [weighted, mean, ← Finset.mul_sum, mul_div_assoc]

theorem weighted_sub (f h : ℕ → ℝ) (k n : ℕ) :
    weighted (fun j => f j - h j) k n = weighted f k n - weighted h k n := by
  simp only [weighted, sub_mul, Finset.sum_sub_distrib, sub_div]

theorem weighted_error (f : ℕ → ℝ) (C : ℝ) (hf : ∀ j, |f j| ≤ C) {k n : ℕ} (h : k ≤ n) :
    |weighted f n n - weighted f k n| ≤ C * (mean gap n n - mean gap k n) := by
  let d := fun j => kernel n (gap j) - kernel k (gap j)
  have hd (j : ℕ) : 0 ≤ d j := sub_nonneg.mpr (kernel_mono h _)
  have hl : |∑ j ∈ Finset.range n, f j * d j| ≤ C * ∑ j ∈ Finset.range n, d j := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hd j)]
    exact mul_le_mul_of_nonneg_right (hf j) (hd j)
  simp only [weighted, mean, ← sub_div, ← Finset.sum_sub_distrib, ← mul_sub,
    abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)

variable {P : ProbabilityMeasure (ℕ → ℝ)}

def mass (P : ProbabilityMeasure (ℕ → ℝ)) : ℝ := ⨆ k, reference P k

theorem mass_pos (h : GUESpacings P) : 0 < mass P := by
  have hp : 0 < ∫ x, kernel 1 x ∂firstPalmLaw P := by
    have hp' (x : ℝ) : 0 < kernel 1 x := by unfold kernel; positivity
    have hi : Integrable (kernel 1) (firstPalmLaw P) := (test 1).integrable _
    refine lt_of_le_of_ne (integral_nonneg (fun x => (hp' x).le)) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg (fun x => (hp' x).le) hi).mp he.symm
    obtain ⟨x, hx⟩ := hz.exists
    exact (hp' x).ne' hx
  exact hp.trans_le (le_ciSup (SinePalmGapResolvent.model_bdd h) 1)

/-- Convergence of the total mass suffices for passing from fixed weights to
the full inverse-square regularization in all bounded centered observables. -/
theorem weighted_tendsto_zero {M : ℝ → ℕ} (hm : Tendsto M atTop atTop) (hG : GUESpacings P)
    (hs : Tendsto (fun T => energy gap (M T)) atTop (𝓝 (mass P)))
    (f : ℝ → ℕ → ℝ) (C : ℝ) (hf : ∀ T j, |f T j| ≤ C)
    (hk : ∀ k, Tendsto (fun T => weighted (f T) k (M T)) atTop (𝓝 0)) :
    Tendsto (fun T => weighted (f T) (M T) (M T)) atTop (𝓝 0) := by
  have hm' : Tendsto (reference P) atTop (𝓝 (mass P)) := SinePalmGapResolvent.model_tendsto hG
  have hb := ((tendsto_const_nhds (x := mass P)).sub hm').const_mul C
  simp only [sub_self, mul_zero] at hb
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k, hh⟩ := (hb.eventually_lt_const he).exists
  have ht := (hk k).abs.add ((hs.sub ((fixed_test_tendsto hG k).comp hm)).const_mul C)
  simp only [abs_zero, zero_add, Function.comp_apply] at ht
  filter_upwards [hm.eventually_ge_atTop k, ht.eventually_lt_const hh] with T hT hh'
  rw [Real.dist_eq, sub_zero]
  have hd := weighted_error (f T) C (hf T) hT
  rw [← energy_eq_mean] at hd
  have ha := abs_add_le (weighted (f T) (M T) (M T) - weighted (f T) k (M T))
    (weighted (f T) k (M T))
  rw [sub_add_cancel] at ha
  linarith only [hd, ha, hh']

theorem gap_at_zero (j : ℕ) : gapsAt j 0 = gap j := by
  have hz : centeredPositions j 0 = 0 := by
    let y := fun i => ActualZeroDiscrepancy.smoothCount (ordinate i)
    change (if (j : ℤ) + 0 < 0 then 0 else y ((j : ℤ) + 0).toNat) - y j = 0
    simp [show ¬ (j : ℤ) < 0 by omega]
  rw [gapsAt, centeredGapPatch, hz, sub_zero]
  exact congrFun (forwardPositions_centeredPositions j) 0

section Product
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private def probe (f : E →ᵇ ℝ) (c : ℝ) (k : ℕ) : E × (ℤ → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : E × (ℤ → ℝ) => (f z.1 - c) * test k (z.2 0)) (by fun_prop)
    ((‖f‖ + |c|) * k) (fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add_left (f.norm_coe_le_norm _) _))
        (by change |kernel k _| ≤ _; rw [abs_of_nonneg (kernel_nonneg _ _)]; apply kernel_le)
        (abs_nonneg _) (by positivity))

/-- With the total mass hypothesis the normalized tilted law has the same
field marginal as the product limit for the original uniform labels. -/
theorem tilted_of_product {M : ℝ → ℕ} (hm : Tendsto M atTop atTop) (hG : GUESpacings P)
    (hs : Tendsto (fun T => energy gap (M T)) atTop (𝓝 (mass P)))
    (X : ℝ → ℕ → E) (a : ProbabilityMeasure E) (b : ProbabilityMeasure (ℤ → ℝ))
    (hjoint : Tendsto (fun T => UniformLabels.law (M T) (fun j => (X T j, gapsAt j)))
      atTop (𝓝 (a.prod b))) (f : E →ᵇ ℝ) :
    Tendsto (fun T => weighted (fun j => f (X T j)) (M T) (M T) / energy gap (M T))
      atTop (𝓝 (∫ x, f x ∂a)) := by
  let c := ∫ x, f x ∂a
  let z := fun T j => f (X T j) - c
  have hf (T j) : |z T j| ≤ ‖f‖ + |c| :=
    (abs_sub _ _).trans (add_le_add_left (f.norm_coe_le_norm _) _)
  have hk (k : ℕ) : Tendsto (fun T => weighted (z T) k (M T)) atTop (𝓝 0) := by
    have hi := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp
      hjoint (probe f c k)
    have hz : (∫ y, probe f c k y ∂a.prod b) = 0 := by
      change (∫ y : E × (ℤ → ℝ), (f y.1 - c) * test k (y.2 0)
        ∂(a : Measure E).prod (b : Measure _)) = 0
      rw [integral_prod_mul (fun x => f x - c) (fun y : ℤ → ℝ => test k (y 0)),
        integral_sub (f.integrable _) (integrable_const _)]
      simp [c]
    rw [hz] at hi
    apply hi.congr'
    filter_upwards [hm.eventually_gt_atTop 0] with T hT
    rw [UniformLabels.integral_law (M T) hT _ _ (probe f c k).continuous.measurable]
    change (∑ j ∈ Finset.range (M T), z T j * kernel k (gapsAt j 0)) / (M T : ℝ) = _
    simp only [gap_at_zero, weighted]
  have hz := weighted_tendsto_zero hm hG hs z _ hf hk
  have ht := (hz.add (hs.const_mul c)).div hs (mass_pos hG).ne'
  rw [zero_add, mul_div_cancel_right₀ _ (mass_pos hG).ne'] at ht
  refine ht.congr fun T => ?_
  dsimp only [Pi.div_apply, z]
  rw [weighted_sub, weighted_const, ← energy_eq_mean, sub_add_cancel]

end Product

open SharedArray RiemannResearch.Probability

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
  [SecondCountableTopology C(K, ℝ)] (order : RowOrder)

/-- The field retains its Airy target when labels are sampled in proportion
to 1/(1+n g²), provided the uncorrected mass matches the Palm limit. -/
theorem airy_tilted_by_gap
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (brownian : ℝ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hB : Tendsto brownian atTop (𝓝 sheet))
    (hforward : GUESpacings (OrderedPalm.Janossy.palmPositions.map
      continuous_forwardPositions.measurable.aemeasurable))
    (hs : Tendsto (fun T => energy gap (starts T)) atTop
      (𝓝 (mass (OrderedPalm.Janossy.palmPositions.map
        continuous_forwardPositions.measurable.aemeasurable))))
    (f : C(K, ℝ) →ᵇ ℝ) :
    Tendsto (fun T => weighted (fun j => f (actualField K order T j)) (starts T) (starts T) /
      energy gap (starts T)) atTop (𝓝 (∫ x, f x ∂sheet)) :=
  tilted_of_product starts_atTop hforward hs (actualField K order) sheet _
    (consecutive_airy_independent_of_janossy_positions K order μ brownian sheet s hB
      hforward).1 f

/-- info: 'RiemannResearch.Analysis.GUEGapAiry.airy_tilted_by_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_tilted_by_gap

end RiemannResearch.Analysis.GUEGapAiry
