/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/

import RiemannResearch.Analysis.GapResolvent
import RiemannResearch.Analysis.SinePalmGapResolvent
import RiemannResearch.Analysis.AriasRodgersSpacingCondition
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.ActualConsecutiveTieDensity
import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.ActualConsecutiveGapCriterion
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.UniformLabelLimits

/-!
# Density and a pointwise threshold from direct GUE spacings

Arias de Reyna and Rodgers, Theorem 2(iv), https://arxiv.org/abs/2311.13441,
give the forward spacing formulation with analytic multiplicities. Here we
use only its first marginal. The density conclusion needs no rate estimate.
For a finite height cutoff we remove the final gap crossing the cutoff.
In the regularized inverse-square sum each genuine tie contributes one.
Subtracting the number of repeated copies of single complex roots leaves
a statistic sensitive to distinct roots at the same ordinate. The remaining
cofinal one-sided bound is an additional open arithmetic hypothesis.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GUEGapRigidity
open ActualZeroOrdinate ActualZeroCollisionCertificate ThreePrimeFirstGap AriasRodgersSpacing

def gap (j : ℕ) : ℝ := positions j 0

def tied (j : ℕ) : Prop := ordinate (j + 1) = ordinate j

theorem gap_eq_zero_of_tied (j : ℕ) (h : tied j) : gap j = 0 := by
  unfold tied at h
  simp only [gap, positions, Nat.add_zero, h, sub_self]

def size (T : ℝ) := Ncount 0 T - 1

theorem size_tendsto : Tendsto size atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro j
  obtain ⟨H, hH, _⟩ := exists_cutoff_ordinate j
  filter_upwards [eventually_ge_atTop H] with T hT
  have hl := hH.trans_le (Ncount_mono le_rfl hT)
  unfold size
  omega

theorem ties_eq_cutoff (T : ℝ) :
    GapResolvent.ties tied (size T) = zeroInteriorGapCount T := by
  classical
  unfold GapResolvent.ties zeroInteriorGapCount size
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp only [tied, cutoffGap, sub_eq_zero,
    ordinate_eq_cutoff (show j < Ncount 0 T by omega),
    ordinate_eq_cutoff (show j + 1 < Ncount 0 T by omega)]

/-- The model value for the bounded test k/(1+k x²) of the first gap. -/
def reference (P : ProbabilityMeasure (ℕ → ℝ)) : ℕ → ℝ :=
  GapResolvent.model (firstPalmLaw P)

variable {P : ProbabilityMeasure (ℕ → ℝ)}

/-- Ordinary direct GUE controls each fixed regularization. -/
theorem fixed_test_tendsto (h : GUESpacings P) (k : ℕ) :
    Tendsto (GapResolvent.mean gap k) atTop (𝓝 (reference P k)) := by
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp
    (actual_firstGap_tendsto h) (GapResolvent.test k)
  apply (Filter.tendsto_add_atTop_iff_nat 1).mp
  refine ht.congr fun n => ?_
  have he := UniformLabels.integral_law (n + 1) (Nat.zero_lt_succ n) gap (GapResolvent.test k)
    (GapResolvent.test k).continuous.measurable
  exact he

theorem tied_label_density (h : GUESpacings P) :
    Tendsto (fun n => (GapResolvent.ties tied n : ℝ) / n) atTop (𝓝 0) :=
  GapResolvent.tie_density gap_eq_zero_of_tied (SinePalmGapResolvent.model_bdd h)
    (fixed_test_tendsto h)

/-- The first marginal of GUE implies density one of simple critical zeros. -/
theorem simple_critical_density_of_gue (h : GUESpacings P) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one.mp
  have hz := (tied_label_density h).comp size_tendsto
  simp only [Function.comp_def, ties_eq_cutoff] at hz
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ hz
  filter_upwards [size_tendsto.eventually_gt_atTop 0] with T ht
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr ht)
    (Nat.cast_le.mpr (Nat.sub_le _ _))

/-- The score is in units of a single tied adjacent pair. -/
def excess (P : ProbabilityMeasure (ℕ → ℝ)) (T : ℝ) : ℝ :=
  GapResolvent.energy gap (size T) - reference P (size T)

/-- Every repeated copy of a single complex zero after the first. -/
def repeats (T : ℝ) : ℕ := Ncount 0 T - (cutoff T).card

/-- Every distinct complex root after the first at a given ordinate. -/
def distinctExcess (T : ℝ) : ℕ := (cutoff T).card - ((cutoff T).image Complex.im).card

def correctedExcess (P : ProbabilityMeasure (ℕ → ℝ)) (T : ℝ) : ℝ :=
  excess P T - repeats T

theorem image_eq_support (T : ℝ) : (cutoff T).image Complex.im = actualOrdinateSupport T := by
  classical
  ext y
  change y ∈ (cutoff T).image Complex.im ↔ y ∈ Finset.univ.image (copyOrdinate T)
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨z, hz, he⟩ => ⟨⟨⟨z, hz⟩, ⟨0, multiplicity_pos hz⟩⟩, he⟩,
    fun ⟨c, he⟩ => ⟨c.1.1, c.1.2, he⟩⟩

theorem tie_split (T : ℝ) : zeroInteriorGapCount T = repeats T + distinctExcess T := by
  classical
  have hle : (cutoff T).card ≤ Ncount 0 T := by
    rw [count_eq_sum, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun ρ hρ => multiplicity_pos hρ
  have him : ((cutoff T).image Complex.im).card ≤ (cutoff T).card := Finset.card_image_le
  have h := zeroInteriorGapCount_add_support T
  rw [← image_eq_support] at h
  unfold repeats distinctExcess
  omega

theorem distinctExcess_eq_zero_iff (T : ℝ) :
    distinctExcess T = 0 ↔ ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  classical
  have him : ((cutoff T).image Complex.im).card ≤ (cutoff T).card := Finset.card_image_le
  have he : distinctExcess T = 0 ↔ ((cutoff T).image Complex.im).card = (cutoff T).card := by
    unfold distinctExcess
    omega
  rw [he, Finset.card_image_iff]
  constructor
  · intro h ρ hρ
    have hh := congrArg Complex.re (h (reflect_mem hρ) hρ (reflect_im _))
    rw [reflect_re] at hh
    linarith
  · intro h x hx y hy heq
    exact Complex.ext ((h x hx).trans (h y hy).symm) heq

/-- Exact decomposition with the analytic repetitions removed. -/
theorem correctedExcess_eq (P : ProbabilityMeasure (ℕ → ℝ)) (T : ℝ) :
    correctedExcess P T = distinctExcess T +
      (GapResolvent.otherMean tied gap (size T) (size T) - reference P (size T)) := by
  rw [correctedExcess, excess, GapResolvent.energy_split gap_eq_zero_of_tied,
    ties_eq_cutoff, tie_split, Nat.cast_add]
  ring

/-- The moving score exceeds the entire physical tie count up to a vanishing
one-sided error. The lower estimate follows from GUE at fixed test functions. -/
theorem eventually_excess_gt_ties_sub (h : GUESpacings P) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (zeroInteriorGapCount T : ℝ) - ε < excess P T := by
  have hv := GapResolvent.eventually_model_add_ties_sub_lt gap_eq_zero_of_tied
    (SinePalmGapResolvent.model_bdd h) (fixed_test_tendsto h) he
  filter_upwards [size_tendsto.eventually hv] with T hT
  rw [ties_eq_cutoff] at hT
  unfold excess reference
  linarith only [hT]

theorem eventually_correctedExcess_gt_distinct_sub (h : GUESpacings P) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (distinctExcess T : ℝ) - ε < correctedExcess P T := by
  filter_upwards [eventually_excess_gt_ties_sub h he] with T hT
  rw [tie_split, Nat.cast_add] at hT
  unfold correctedExcess
  linarith only [hT]

/-- An off-line zero forces at least one unit above the model in the lower
limit, allowing any number of critical multiple zeros. -/
theorem eventually_correctedExcess_gt_of_not_rh (h : GUESpacings P) (hn : ¬ RiemannHypothesis)
    {b : ℝ} (hb : b < 1) : ∀ᶠ T : ℝ in atTop, b < correctedExcess P T := by
  have hf := mt (MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH).mp hn
  push Not at hf
  obtain ⟨H, ρ, hρ, hoff⟩ := hf
  obtain ⟨hz, hpos, hle⟩ := mem_cutoff.mp hρ
  filter_upwards [eventually_ge_atTop H,
    eventually_correctedExcess_gt_distinct_sub h (sub_pos.mpr hb)]
    with T hT he
  have hd : 1 ≤ distinctExcess T := Nat.pos_of_ne_zero fun hd =>
    hoff ((distinctExcess_eq_zero_iff T).mp hd ρ (mem_cutoff.mpr ⟨hz, hpos, hle.trans hT⟩))
  have hd' : (1 : ℝ) ≤ distinctExcess T := by exact_mod_cast hd
  linarith

/-- Conditional reduction for pointwise RH. Open inputs are direct GUE and
a strict fixed margin below one at arbitrarily large full-prefix cutoffs. -/
theorem rh_of_gue_of_corrected_resolvent (h : GUESpacings P) {b : ℝ} (hb : b < 1)
    (hu : ∃ᶠ T : ℝ in atTop, correctedExcess P T ≤ b) : RiemannHypothesis := by
  by_contra hn
  obtain ⟨_, hle, hgt⟩ :=
    (hu.and_eventually (eventually_correctedExcess_gt_of_not_rh h hn hb)).exists
  exact hgt.not_ge hle

/-- Without subtracting analytic repetitions the same criterion gives simplicity as well. -/
theorem rh_and_simple_of_gue_of_resolvent (h : GUESpacings P) {b : ℝ} (hb : b < 1)
    (hu : ∃ᶠ T : ℝ in atTop, excess P T ≤ b) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  apply rh_and_simple_iff_cofinal_zeroGapCount.mpr
  apply frequently_atTop.mp
  refine (hu.and_eventually (eventually_excess_gt_ties_sub h (sub_pos.mpr hb))).mono ?_
  rintro T ⟨hle, hgt⟩
  have hr : (zeroInteriorGapCount T : ℝ) < 1 := by linarith
  have hn : zeroInteriorGapCount T < 1 := by exact_mod_cast hr
  omega

/--
info: 'RiemannResearch.Analysis.GUEGapRigidity.simple_critical_density_of_gue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_critical_density_of_gue

/--
info: 'RiemannResearch.Analysis.GUEGapRigidity.rh_of_gue_of_corrected_resolvent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_gue_of_corrected_resolvent

/--
info: 'RiemannResearch.Analysis.GUEGapRigidity.rh_and_simple_of_gue_of_resolvent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_and_simple_of_gue_of_resolvent

end RiemannResearch.Analysis.GUEGapRigidity
