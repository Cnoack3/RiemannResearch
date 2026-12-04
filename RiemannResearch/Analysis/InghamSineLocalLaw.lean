/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualDistinctLocalLaw
import RiemannResearch.Analysis.InghamMovingBandDistinctOrdinates
import RiemannResearch.Probability.SineCountSupport

/-!
# A unit-intensity sine-law criterion for the actual Ingham band

Retain one representative for each distinct ordinate in the closed Ingham
band. Local count-vector convergence on rational bounded intervals forces
density one of simple critical zeros and transfers all local count laws to
the critical-line occurrence process. The sine-field input is the repository
factorial-moment model. The remaining arithmetic assumption is the stated
convergence of the retained distinct ordinates to this model.
-/

noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualDistinctWindowDensity
open ActualZeroOrdinate ActualZeroCollisionCertificate PrimeCountingWindow TranslatedZeroWindow
open RiemannResearch.Probability.OrderedPalm

/-- A closed rational interval in the sine point-set model. -/
def rationalWindow (a b : ℚ) : Window :=
  ⟨Icc (a : ℝ) (b : ℝ), measurableSet_Icc, (a : ℝ), (b : ℝ), Subset.rfl⟩

/-- Joint expectation for the repository's sine-model counts with a single
point set supplying every coordinate. -/
def modelBoxMean {m : ℕ} (μ : ProbabilityMeasure PointSet) (a b : Fin m → ℚ)
    (test : (Fin m → ℝ) → ℝ) : ℝ :=
  ∫ S, test (fun i => (particles S (rationalWindow (a i) (b i)) : ℝ)) ∂(μ : Measure PointSet)

/-- A count-vector formulation of local sine-law convergence. Test windows
may overlap. One center is used jointly for every coordinate. -/
def RationalCountLaw (K : (T : ℝ) → Finset (Copies T)) (u V : ℝ → ℝ)
    (μ : ProbabilityMeasure PointSet) : Prop :=
  ∀ (m : ℕ) (a b : Fin m → ℚ), (∀ i, a i ≤ b i) →
    ∀ test : (Fin m → ℝ) → ℝ, Measurable test → (∀ x, test x ∈ Icc (0 : ℝ) 1) →
      Tendsto (fun T => boxMean u T (V T) (K T) (fun i => a i) (fun i => b i) test)
        atTop (𝓝 (modelBoxMean μ a b test))

private theorem unit_model_clips (μ : ProbabilityMeasure PointSet) (hm : SineCountMoments μ) :
    Tendsto (fun k : ℕ => ∫ S, min (particles S (rationalWindow 0 1) : ℝ) (k : ℝ)
      ∂(μ : Measure PointSet)) atTop (𝓝 1) := by
  let X := fun S => (particles S (rationalWindow 0 1) : ℝ)
  have hv := hm.window_variance (rationalWindow 0 1)
  have hmean : (∫ S, X S ∂(μ : Measure PointSet)) = 1 := by
    simpa [X, Window.length, rationalWindow, Real.volume_real_Icc] using hv.2.1
  have hi : Integrable X (μ : Measure PointSet) := by
    by_contra h
    rw [integral_undef h] at hmean
    norm_num at hmean
  rw [← hmean]
  apply tendsto_integral_of_dominated_convergence X
  · intro k
    exact hi.aestronglyMeasurable.inf aestronglyMeasurable_const
  · exact hi
  · intro k
    refine ae_of_all _ fun S => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_left _ _
  · refine ae_of_all _ fun S => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (particles S (rationalWindow 0 1))] with k hk
    exact (min_eq_left (by exact_mod_cast hk : (particles S (rationalWindow 0 1) : ℝ) ≤ k)).symm

private theorem centerMean_mul (V c : ℝ) (f : ℝ → ℝ) :
    c * centerMean V f = centerMean V (fun x => c * f x) := by
  simp only [centerMean, integral_const_mul, mul_div_assoc]

/-- Any retained band whose distinct heights have the rational sine count
law exhausts the occurrence density. The critical-line occurrences inherit
the same joint sine count law. -/
theorem sine_count_law_transfer (s : (T : ℝ) → Finset (Copies T)) (u V : ℝ → ℝ)
    (μ : ProbabilityMeasure PointSet) (hm : SineCountMoments μ)
    (hV : ∀ᶠ T : ℝ in atTop, 0 < V T)
    (hn : Tendsto (fun T => (Ncount 0 T : ℝ) / V T) atTop (𝓝 1))
    (hlocal : RationalCountLaw (fun T => representatives T (s T)) u V μ) :
    DensityLimits s V ∧ RationalCountLaw lineLabels u V μ := by
  let clip (k : ℕ) (T : ℝ) := centerMean (V T) (fun z =>
    min (windowCount (position u T) (representatives T (s T)) 0 1 z) (k : ℝ))
  have hclip (k : ℕ) : Tendsto (clip k) atTop
      (𝓝 (∫ S, min (particles S (rationalWindow 0 1) : ℝ) (k : ℝ) ∂(μ : Measure PointSet))) := by
    let c := (k : ℝ) + 1
    have hc : 0 < c := by dsimp [c]; positivity
    let φ (x : Fin 1 → ℝ) := min (max 0 (x 0)) (k : ℝ) / c
    have hmφ : Measurable φ := by dsimp [φ]; fun_prop
    have hφ (x : Fin 1 → ℝ) : φ x ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (le_min (le_max_left _ _) (Nat.cast_nonneg _)) hc.le, ?_⟩
      apply (div_le_iff₀ hc).mpr
      have hk := min_le_right (max 0 (x 0)) (k : ℝ)
      dsimp [c]
      linarith
    have ht := (hlocal 1 (fun _ => 0) (fun _ => 1) (fun _ => by norm_num) φ hmφ hφ).const_mul c
    have hnz (T z : ℝ) : 0 ≤ windowCount (position u T) (representatives T (s T)) 0 1 z := by
      rw [windowCount_eq_card]
      positivity
    have hcancel (x : ℝ) : c * (x / c) = x := by field_simp [hc.ne']
    simpa only [boxMean, modelBoxMean, φ, clip, Rat.cast_zero, Rat.cast_one,
      centerMean_mul, ← integral_const_mul, max_eq_right (hnz _ _),
      max_eq_right (Nat.cast_nonneg _), hcancel] using ht
  have hd := density_of_clipped_lower_bounds s V hV hn clip
    (fun k => ∫ S, min (particles S (rationalWindow 0 1) : ℝ) (k : ℝ) ∂(μ : Measure PointSet))
    hclip (unit_model_clips μ hm) (fun k => by
      filter_upwards [hV] with T hv
      simpa only [clip, sub_zero, mul_one] using translatedWindow_clipped_count_le
        (position u T) (representatives T (s T)) (by norm_num : (0 : ℝ) ≤ 1) hv (k : ℝ))
  refine ⟨hd, ?_⟩
  intro m a b hab test htest hrange
  obtain ⟨l,hl⟩ := (Set.finite_range (fun i : Fin m => (a i : ℝ))).bddBelow
  obtain ⟨r,hr⟩ := (Set.finite_range (fun i : Fin m => (b i : ℝ))).bddAbove
  exact critical_boxMean_tendsto s u V hV hn hd _ _ ((min_le_left l r).trans (le_max_left l r))
    (fun i => (min_le_left l r).trans (hl (Set.mem_range_self i)))
    (fun i => (hr (Set.mem_range_self i)).trans (le_max_right l r))
    test htest hrange (hlocal m a b hab test htest hrange)

/-- Riemann–von Mangoldt leading-term unfolding and its sampling length. -/
def leadingUnfold (t : ℝ) : ℝ := t * Real.log t / (2 * Real.pi)

/-- A concrete Ingham-band sine criterion on the actual zeta zeros. The
model's first determinant gives the unit-window mean. The occurrence
normalization follows from the unconditional Riemann–von Mangoldt theorem.
The conclusion holds for any margin whose retained distinct count law
satisfies the arithmetic premise. -/
theorem ingham_sine_law_implies_simpleCritical_density_and_line_law
    (margin : ℝ → ℝ) (μ : ProbabilityMeasure PointSet) (hm : SineCountMoments μ)
    (hlocal : RationalCountLaw (fun T => representatives T (inghamDensityBandCopies T (margin T)))
      leadingUnfold leadingUnfold μ) :
    Tendsto (fun T => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T => (criticalLineCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    RationalCountLaw lineLabels leadingUnfold leadingUnfold μ := by
  have hU : ∀ᶠ T : ℝ in atTop, 0 < leadingUnfold T := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  obtain ⟨hd,hline⟩ := sine_count_law_transfer (fun T => inghamDensityBandCopies T (margin T))
    leadingUnfold leadingUnfold μ hm hU tendsto_count_div_mainTerm hlocal
  exact ⟨hd.simpleCritical,hd.critical,hline⟩

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.sine_count_law_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sine_count_law_transfer

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.ingham_sine_law_implies_simpleCritical_density_and_line_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ingham_sine_law_implies_simpleCritical_density_and_line_law

end RiemannResearch.Analysis.ActualDistinctWindowDensity
