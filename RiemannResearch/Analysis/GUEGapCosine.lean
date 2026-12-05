/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/

import RiemannResearch.Analysis.GUEGapRigidity
import RiemannResearch.Analysis.SineGapResolventBand
import RiemannResearch.Analysis.AriasRodgersPrimeHeight
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A signed cosine comparison of actual chronological gaps with the GUE model

The frequency window is compact in the unfolded gap variable. The limiting
reference uses the first forward point of the sine Palm process, as specified
by Theorem 2(iv) of Arias de Reyna and Rodgers, https://arxiv.org/abs/2311.13441.
The cutoff can itself be averaged at a uniform physical height in (T,2T)
while retaining the entire prefix below that height. This observable is
different from a fixed local translation test of Theorem 2(i).
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GUEGapCosine
open ThreePrimeFirstGap ActualZeroOrdinate GUEGapRigidity SineGapResolventBand

variable {P : ProbabilityMeasure (ℕ → ℝ)}

/-- The characteristic cosine sum over all interior adjacent gaps, subtracting
the matching sine–Palm average and the repetitions at each individual root. -/
def discrepancy (P : ProbabilityMeasure (ℕ → ℝ)) (T ω : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (size T), Real.cos (ω * gap j)) -
    (size T : ℝ) * (∫ x, Real.cos (ω * x) ∂firstPalmLaw P) - repeats T

def bandScore (P : ProbabilityMeasure (ℕ → ℝ)) (T : ℝ) : ℝ :=
  energy gap (size T) - model (firstPalmLaw P) (size T) - repeats T

private theorem integrable_cosine_prod (μ : ProbabilityMeasure ℝ) (a : ℝ) :
    Integrable (fun z : ℝ × ℝ => 4 * (1 - z.2) ^ 3 * Real.cos (a * z.1 * z.2))
      ((μ : Measure ℝ).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  let v := fun t : ℝ => |4 * (1 - t) ^ 3|
  have hv : Integrable v (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (by fun_prop : Continuous (fun t : ℝ => |4 * (1 - t) ^ 3|)).intervalIntegrable 0 1 |>.1
  have h := (integrable_const (μ := (μ : Measure ℝ)) (1 : ℝ)).mul_prod hv
  refine h.mono' (by fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, one_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem model_eq_cosine (μ : ProbabilityMeasure ℝ) (n : ℕ) :
    model μ n =
      ∫ t in (0 : ℝ)..1, 4 * (1 - t) ^ 3 * ((n : ℝ) * ∫ x, Real.cos (2 * scale n * t * x) ∂μ) := by
  let a := 2 * scale n
  have he := integral_integral_swap (f := fun x t : ℝ => 4 * (1 - t) ^ 3 * Real.cos (a * x * t))
    (integrable_cosine_prod μ a)
  unfold model
  rw [integral_const_mul]
  simp_rw [band_eq_cosine, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp_rw [show ∀ x t : ℝ, 2 * (scale n * x) * t = a * x * t by intros; dsimp [a]; ring]
  rw [he, ← integral_const_mul]
  congr 1
  funext t
  rw [integral_const_mul]
  simp_rw [show ∀ x : ℝ, a * x * t = 2 * scale n * t * x by intro; dsimp [a]; ring]
  ring

private theorem cosine_model_integrable (μ : ProbabilityMeasure ℝ) (n : ℕ) :
    IntervalIntegrable
      (fun t : ℝ => 4 * (1 - t) ^ 3 * ((n : ℝ) * ∫ x, Real.cos (2 * scale n * t * x) ∂μ))
      volume 0 1 := by
  have hi := ((integrable_cosine_prod μ (2 * scale n)).integral_prod_right).const_mul (n : ℝ)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine hi.congr (.of_forall fun t => ?_)
  dsimp only
  rw [integral_const_mul]
  simp_rw [show ∀ x : ℝ, 2 * scale n * x * t = 2 * scale n * t * x by intro; ring]
  ring

/-- Both signed differences are retained inside the frequency integral. -/
theorem bandScore_eq_integral (P : ProbabilityMeasure (ℕ → ℝ)) (T : ℝ) :
    bandScore P T =
      ∫ t in (0 : ℝ)..1, 4 * (1 - t) ^ 3 * discrepancy P T (2 * scale (size T) * t) := by
  let n := size T
  have hc : Continuous (fun t : ℝ => 4 * (1 - t) ^ 3 *
      (∑ j ∈ Finset.range n, Real.cos (2 * scale n * t * gap j))) := by fun_prop
  have hi := hc.intervalIntegrable (μ := volume) 0 1
  have hm := cosine_model_integrable (firstPalmLaw P) n
  have hv :=
    (by fun_prop : Continuous (fun t : ℝ => 4 * (1 - t) ^ 3 * (repeats T : ℝ))).intervalIntegrable
      (μ := volume) 0 1
  have hmass : (∫ t in (0 : ℝ)..1, 4 * (1 - t) ^ 3) = 1 := by simpa using (band_eq_cosine 0).symm
  simp only [bandScore, energy_eq_cosine, model_eq_cosine, discrepancy, mul_sub]
  rw [intervalIntegral.integral_sub (hi.sub hm) hv, intervalIntegral.integral_sub hi hm,
    intervalIntegral.integral_mul_const, hmass, one_mul]
  simp_rw [show ∀ j t, 2 * (scale (size T) * gap j) * t =
    2 * scale (size T) * t * gap j by intros; ring]
  rfl

theorem eventually_bandScore_gt_distinct_sub (h : GUESpacings P) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (distinctExcess T : ℝ) - ε < bandScore P T := by
  have hm := (model_tendsto (firstPalmLaw P) (SinePalmGapResolvent.model_bdd h)).sub
    (SinePalmGapResolvent.model_tendsto h)
  rw [sub_self] at hm
  filter_upwards [eventually_correctedExcess_gt_distinct_sub h (half_pos he),
    (hm.comp size_tendsto).eventually_lt_const (half_pos he)] with T hT hh
  have hl := energy_ge gap (size T)
  dsimp only [correctedExcess, excess, reference, bandScore, Function.comp_apply] at *
  linarith only [hT, hh, hl]

theorem eventually_bandScore_gt_of_not_rh (h : GUESpacings P) (hn : ¬ RiemannHypothesis)
    {b : ℝ} (hb : b < 1) : ∀ᶠ T : ℝ in atTop, b < bandScore P T := by
  have hm := (model_tendsto (firstPalmLaw P) (SinePalmGapResolvent.model_bdd h)).sub
    (SinePalmGapResolvent.model_tendsto h)
  rw [sub_self] at hm
  filter_upwards [eventually_correctedExcess_gt_of_not_rh h hn (show (1 + b) / 2 < 1 by linarith),
    (hm.comp size_tendsto).eventually_lt_const (show 0 < (1 - b) / 2 by linarith)] with T hT hh
  have hl := energy_ge gap (size T)
  dsimp only [correctedExcess, excess, reference, bandScore, Function.comp_apply] at *
  linarith only [hT, hh, hl]

/-- A one-sided bound for the signed, compactly supported cosine average
at cofinal cutoffs, together with ordinary GUE, implies pointwise RH. -/
theorem rh_of_gue_of_cosine_upper (h : GUESpacings P) {b : ℝ} (hb : b < 1)
    (hu : ∃ᶠ T : ℝ in atTop,
      (∫ t in (0 : ℝ)..1, 4 * (1 - t) ^ 3 * discrepancy P T (2 * scale (size T) * t)) ≤ b) :
    RiemannHypothesis := by
  by_contra hn
  obtain ⟨T, hle, hgt⟩ := (hu.and_eventually (eventually_bandScore_gt_of_not_rh h hn hb)).exists
  rw [bandScore_eq_integral] at hgt
  exact hgt.not_ge hle

/-- The prime reading decodes the exact angular statistic for the same
chronologically ordered roots. This identity supplies no bound on it. -/
theorem actual_phase_sum_eq {p q r : Nat.Primes} (hpq : (p : ℕ) < q) (hqr : (q : ℕ) < r)
    (n : ℕ) (ω : ℝ) :
    (∑ j ∈ Finset.range n,
      Real.cos (ω * AriasRodgersPrimeHeight.primeForwardBlock p q r 0 (j + 1) 0)) =
      ∑ j ∈ Finset.range n, Real.cos (ω * gap j) := by
  simp only [AriasRodgersPrimeHeight.primeForwardBlock_eq hpq hqr,
    AriasRodgersSpacing.forwardBlock_succ, Fin.val_zero, gap]

/-- The cutoff is uniformly sampled in (T,2T). Its statistic uses each
genuine interior gap in the full prefix ending at that cutoff. -/
def dyadicBandScore (P : ProbabilityMeasure (ℕ → ℝ)) (T : ℝ) : ℝ :=
  ∫ t, bandScore P t ∂AriasRodgersHeight.heightMeasure T

private theorem prefix_function_integrable {f : ℝ → ℕ} (hf : Monotone f) (g : ℕ → ℝ) (a b : ℝ) :
    IntegrableOn (fun t => g (f t)) (Ioc a b) := by
  let C := ∑ k ∈ Finset.range (f b + 1), |g k|
  have hgm : Measurable g := .of_discrete
  refine (integrableOn_const (C := C) (by simp [Real.volume_Ioc])).mono'
    (hgm.comp hf.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun k _ => abs_nonneg (g k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hf ht.2)))

theorem bandScore_integrable (P : ProbabilityMeasure (ℕ → ℝ)) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (bandScore P) volume a b := by
  have hc : Monotone (fun t : ℝ => Ncount 0 t) := fun _ _ h => Ncount_mono le_rfl h
  have hd : Monotone (fun t : ℝ => (cutoff t).card) := by
    intro x y hxy
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hu, hp, hl⟩ := mem_cutoff.mp hz
    exact mem_cutoff.mpr ⟨hu, hp, hl.trans hxy⟩
  have hle (t : ℝ) : (cutoff t).card ≤ Ncount 0 t := by
    rw [count_eq_sum, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun ρ hρ => multiplicity_pos hρ
  let g := fun k : ℕ => energy gap (k - 1) - model (firstPalmLaw P) (k - 1) - (k : ℝ)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine ((prefix_function_integrable hc g a b).add
    (prefix_function_integrable hd (fun k => (k : ℝ)) a b)).congr (.of_forall fun t => ?_)
  dsimp [bandScore, size, repeats, g]
  rw [Nat.cast_sub (hle t)]
  ring

theorem rh_of_gue_of_dyadic_cosine_upper (h : GUESpacings P) {b : ℝ} (hb : b < 1)
    (hu : ∃ᶠ T : ℝ in atTop, dyadicBandScore P T ≤ b) : RiemannHypothesis := by
  by_contra hn
  let c := (1 + b) / 2
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (eventually_bandScore_gt_of_not_rh h hn (show c < 1 by dsimp [c]; linarith))
  obtain ⟨T, hT, hs⟩ := frequently_atTop.mp hu (max M 1)
  have hp : 0 < T := zero_lt_one.trans_le ((le_max_right _ _).trans hT)
  have hle : T ≤ 2 * T := by linarith
  have hi := intervalIntegral.integral_mono_on hle intervalIntegrable_const
    (bandScore_integrable P hle) (fun t ht => (hM t (((le_max_left _ _).trans hT).trans ht.1)).le)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [dyadicBandScore, AriasRodgersHeight.expected_eq_intervalMean hp, div_le_iff₀ hp] at hs
  have hh : c ≤ b := (mul_le_mul_iff_right₀ hp).mp (by linarith only [hi, hs])
  dsimp [c] at hh
  linarith

/--
info: 'RiemannResearch.Analysis.GUEGapCosine.rh_of_gue_of_dyadic_cosine_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_gue_of_dyadic_cosine_upper

end RiemannResearch.Analysis.GUEGapCosine
