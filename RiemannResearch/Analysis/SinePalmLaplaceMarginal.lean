/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SinePalmLaplaceTest
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.Analysis.ActualFirstGapMarginal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! # Sharp cubic bounds for both marginal Laplace transforms

Source: user-provided argument. Only the order-one count identity of the
two-sided reference process is needed. There is no process assumption on
the competing gaps. The gamma integral keeps the factor 3! exactly.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GapLaplace
open SinePalmJointGap AriasRodgersSpacing PrimeCountingWindow ActualZeroOrdinate
open MontgomeryPositiveGap ThreePrimeFirstGap

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The probability of any non-root point in the window is bounded by
its expected count, with different thresholds allowed on the two sides. -/
theorem palm_window_le {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (palm Q : Measure Plane).real {x | x 0 ≤ a ∨ x 1 ≤ b} ≤ sineGapMass a + sineGapMass b := by
  let E := {z : ℤ → ℝ | -z (-1) ≤ a ∨ z 1 ≤ b}
  have hE : MeasurableSet E := by unfold E; measurability
  have he : (palm Q : Measure Plane).real {x | x 0 ≤ a ∨ x 1 ≤ b} =
      (Q : Measure (ℤ → ℝ)).real E := by
    rw [palm, ProbabilityMeasure.toMeasure_map, measureReal_def,
      Measure.map_apply continuous_embedPair.measurable (by measurability),
      palmGapPairLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply continuous_adjacentPair.measurable
        (continuous_embedPair.measurable (by measurability))]
    rfl
  obtain ⟨hi, hm⟩ := hQ.factorial (-a) b (by linarith) 1
  simp only [Nat.choose_one_right, neg_neg, palmWindowMoment_one ha hb] at hi hm
  rw [he, ← hm, ← integral_indicator_one hE]
  apply integral_mono_ae ((integrable_const (1 : ℝ)).indicator hE) hi
  filter_upwards [hQ.ordered, hQ.finite (-a) b] with z hz hf
  by_cases h : z ∈ E
  · rw [Set.indicator_of_mem h]
    have hn : 0 < otherCount (-a) b z := by
      apply (Set.ncard_pos hf).mpr
      rcases h with hl | hr
      · refine ⟨-1, by decide, by linarith, ?_⟩
        exact (hz.1 (show (-1 : ℤ) < 0 by decide)).le.trans (hz.2.le.trans hb)
      · refine ⟨1, by decide, ?_, hr⟩
        exact (neg_nonpos.mpr ha).trans (hz.2.ge.trans (hz.1 (show (0 : ℤ) < 1 by decide)).le)
    change (1 : ℝ) ≤ (otherCount (-a) b z : ℝ)
    exact_mod_cast (show 1 ≤ otherCount (-a) b z from hn)
  · rw [Set.indicator_of_notMem h]
    exact Nat.cast_nonneg _

theorem palm_marginal_cubic {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q)
    (i : Fin 2) {s : ℝ} (hs : 0 ≤ s) :
    (palm Q : Measure Plane).real {x | x i ≤ s} ≤ Real.pi ^ 2 / 9 * s ^ 3 := by
  have h0 : sineGapMass 0 = 0 := by simp [sineGapMass]
  fin_cases i
  · have h := palm_window_le hQ hs le_rfl
    rw [h0, add_zero] at h
    exact (measureReal_mono (fun _ hx => Or.inl hx)).trans (h.trans (sineGapMass_le_cubic hs))
  · have h := palm_window_le hQ le_rfl hs
    rw [h0, zero_add] at h
    exact (measureReal_mono (fun _ hx => Or.inr hx)).trans (h.trans (sineGapMass_le_cubic hs))

/-- Exponential layer cake. Both measures are real-valued in the conclusion. -/
theorem decay_layer (μ : ProbabilityMeasure Plane) (i : Fin 2) (k : ℕ) :
    (∫ x : Plane, decay (x i) ^ k ∂(μ : Measure Plane)) =
      ∫ t : ℝ in Ioi 0, Real.exp (-t) *
        (μ : Measure Plane).real {x | (k : ℝ) * max (x i) 0 < t} := by
  let f := fun x : Plane => (k : ℝ) * max (x i) 0
  let g := fun (x : Plane) (t : ℝ) => (Ioi (f x)).indicator (fun u => Real.exp (-u)) t
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Integrable (Function.uncurry g)
      ((μ : Measure Plane).prod (volume.restrict (Ioi 0))) := by
    have hi : Integrable (fun t : ℝ => Real.exp (-t)) (volume.restrict (Ioi 0)) :=
      integrableOn_exp_neg_Ioi 0
    have he : MeasurableSet {p : Plane × ℝ | f p.1 < p.2} :=
      measurableSet_lt (hf.comp measurable_fst) measurable_snd
    exact (hi.comp_snd (μ : Measure Plane)).indicator he
  have h1 (x : Plane) : (∫ t in Ioi 0, g x t) = decay (x i) ^ k := by
    have h0 : 0 ≤ f x := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    unfold g
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi h0), integral_exp_neg_Ioi, decay, ← Real.exp_nat_mul,
      mul_neg]
  have h2 (t : ℝ) : (∫ x, g x t ∂(μ : Measure Plane)) =
      Real.exp (-t) * (μ : Measure Plane).real {x | f x < t} := by
    have he : MeasurableSet {x | f x < t} := measurableSet_lt hf measurable_const
    have hfun : (fun x => g x t) = {x | f x < t}.indicator (fun _ => Real.exp (-t)) := by
      ext x
      simp only [g, Set.indicator_apply, mem_Ioi, mem_ofPred_eq]
    rw [hfun, integral_indicator he, setIntegral_const, smul_eq_mul, mul_comm]
  simpa only [h1, h2] using (integral_integral_swap (f := g) hg)

/-- An explicit marginal bound at every positive integer order. -/
theorem palm_decay_cubic {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q)
    (i : Fin 2) {k : ℕ} (hk : 0 < k) :
    (∫ x : Plane, decay (x i) ^ k ∂(palm Q : Measure Plane)) ≤
      2 * Real.pi ^ 2 / (3 * (k : ℝ) ^ 3) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let c := Real.pi ^ 2 / (9 * (k : ℝ) ^ 3)
  let H := fun t : ℝ => Real.exp (-t) * t ^ 3
  have hG : IntegrableOn H (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (show 0 < (3 : ℕ) + (1 : ℝ) by norm_num)
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using h
  have hI : (∫ t in Ioi 0, H t) = 6 := by
    have h := Real.Gamma_nat_eq_factorial 3
    rw [Real.Gamma_eq_integral (by norm_num), add_sub_cancel_right] at h
    simp only [Real.rpow_natCast] at h
    unfold H
    exact h.trans (by norm_num [Nat.factorial])
  let F := fun t : ℝ =>
    (palm Q : Measure Plane).real {x | (k : ℝ) * max (x i) 0 < t}
  have hFm : Measurable F := by
    apply Monotone.measurable
    exact fun _ _ hab => measureReal_mono fun _ hx => lt_of_lt_of_le hx hab
  have hFi : IntegrableOn (fun t => Real.exp (-t) * F t) (Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).integrable.mono' (by fun_prop) ?_
    filter_upwards with t
    have h0 : 0 ≤ F t := measureReal_nonneg
    have h1 : F t ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le h1
  rw [decay_layer]
  calc
    _ ≤ ∫ t in Ioi 0, c * H t := by
      apply integral_mono_ae hFi (hG.integrable.const_mul c)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have he : F t ≤ Real.pi ^ 2 / 9 * (t / k) ^ 3 := by
        apply le_trans _ (palm_marginal_cubic hQ i (div_nonneg (le_of_lt ht) hk'.le))
        refine measureReal_mono ?_
        intro x hx
        exact (le_max_left _ _).trans ((le_div_iff₀' hk').mpr (le_of_lt hx))
      refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq ?_
      unfold c H
      ring
    _ = _ := by rw [integral_const_mul, hI]; unfold c; ring

theorem palm_lap_axes {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q)
    {k : ℕ} (hk : 0 < k) :
    lap (palm Q) k 0 ≤ 2 * Real.pi ^ 2 / (3 * (k : ℝ) ^ 3) ∧
    lap (palm Q) 0 k ≤ 2 * Real.pi ^ 2 / (3 * (k : ℝ) ^ 3) := by
  constructor
  · simpa [lap] using palm_decay_cubic hQ 0 hk
  · simpa [lap] using palm_decay_cubic hQ 1 hk

end RiemannResearch.Analysis.GapLaplace
