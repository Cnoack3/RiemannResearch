/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GapLaplaceCertificate
import RiemannResearch.Analysis.GapGaussianCertificate
import RiemannResearch.Analysis.SinePalmLaplaceTest
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-! # A single growing finite table

There is no growth restriction on the side length. Monotonicity of the
overlap localizes the proof to a finite set of fixed-order comparisons.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GapLaplace
open SinePalmJointGap ActualInfinitePrimeTorus ActualZeroOrdinate ZeroOrdinate

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Direct finite bound in the normalization of the rounded transform. -/
theorem finite_gaussian {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q)
    {T R : ℝ} (ht : 1 ≤ T) (hn : 2 < Ncount 0 T) (hR : 0 < R)
    {p q s : Nat.Primes} (hp : NextPrime p q) (hq : NextPrime q s)
    (K : ℕ) {d : ℕ} (hd : d ≠ 0) :
    (∫ t : Plane, Real.exp (-‖t‖ ^ 2) *
      ‖roundedThreePrimeSample T p q s (t 0) (t 1) -
        charFun (palm Q : Measure Plane) t‖ ^ 2) ≤
    2 * Real.pi * (observation T +
      (9 ^ d * certificate (palm Q) (unfoldedBlockLaw T 2) K +
        2 * (1 - jointGapCDF R R + 2 * GapBlockEquicontinuity.coefficient 2 T / R)) +
          2 * Real.exp R / Real.sqrt d) ^ 2 := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hr : 0 < 1 / (2 * Real.sqrt d) := by positivity
  have h := rounded_gaussian_error (zero_le_one.trans ht) hn hp hq (palm Q) K R hd hr
  rw [slopeCost_optimal hd] at h
  refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by positivity))
  · have hb := baseCost_nonneg (palm Q) (unfoldedBlockLaw T 2) K d R
    have ho : 0 ≤ observation T := add_nonneg (mul_nonneg (Real.log_nonneg (by norm_num))
      (div_nonneg (zero_le_one.trans ht) (Nat.cast_nonneg _))) (abs_nonneg _)
    positivity
  · exact add_le_add (add_le_add le_rfl
      (baseCost_actual hQ ht (Nat.sub_pos_of_lt hn) hR K d)) le_rfl

private theorem overlap_limit {Q : ProbabilityMeasure (ℤ → ℝ)} (h : LowerTests Q)
    (s : Finset (ℕ × ℕ)) :
    Tendsto (fun T => ∑ p ∈ s, min (mass (palm Q) p.1 p.2)
      (mass (unfoldedBlockLaw T 2) p.1 p.2)) atTop (𝓝 (total (palm Q) s)) := by
  unfold total
  apply tendsto_finsetSum
  intro p _
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [h p.1 p.2 a ha, valid_eventually (fun _ => 2) (validFraction_fixed_limit 2)]
      with T ht hn
    rw [gapTest_eq hn] at ht
    exact lt_min ha ht
  · intro a ha
    exact Eventually.of_forall fun T => lt_of_le_of_lt (min_le_left _ _) ha

theorem certificate_iff_lower {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q)
    {K : ℝ → ℕ} (hK : Tendsto K atTop atTop) :
    Tendsto (fun T => certificate (palm Q) (unfoldedBlockLaw T 2) (K T)) atTop (𝓝 0) ↔
      LowerTests Q := by
  constructor
  · intro h
    have hl (i j : ℕ) : Tendsto (fun T => lap (unfoldedBlockLaw T 2) i j)
        atTop (𝓝 (lap (palm Q) i j)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [h.eventually (gt_mem_nhds hε)] with T ht
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (lap_error_all _ _ _ _ _) ht
    intro i j a ha
    rw [mass_eq] at ha
    have hm := (((hl i j).sub (hl (i+1) j)).sub (hl i (j+1))).add (hl (i+1) (j+1))
    filter_upwards [hm.eventually (lt_mem_nhds ha),
      valid_eventually (fun _ => 2) (validFraction_fixed_limit 2)] with T ht hn
    rw [gapTest_eq hn, mass_eq]
    exact ht
  · intro h
    have hall : Tendsto (fun s : Finset (ℕ × ℕ) => total (palm Q) s) atTop (𝓝 1) := by
      have he : HasSum (fun p : ℕ × ℕ => mass (palm Q) p.1 p.2) 1 := by
        simpa [show lap (palm Q) 0 0 = 1 by simp [lap]] using
          mass_tail_hasSum (palm_positive hQ) 0 0
      exact he
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨s, hs⟩ := (hall.eventually
      (lt_mem_nhds (show 1 - ε < 1 by linarith))).exists
    filter_upwards [(overlap_limit h s).eventually (lt_mem_nhds hs),
      hK.eventually (eventually_gt_atTop (s.sup Prod.fst)),
      hK.eventually (eventually_gt_atTop (s.sup Prod.snd))] with T ht hk hk'
    have hsub : s ⊆ window 0 0 (K T) := by
      intro p hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, lt_of_le_of_lt (Finset.le_sup hp) hk⟩,
         Finset.mem_Ico.mpr ⟨Nat.zero_le _, lt_of_le_of_lt (Finset.le_sup hp) hk'⟩⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (certificate_nonneg _ _ _), certificate]
    exact sub_lt_comm.mp (lt_of_lt_of_le ht
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
        le_min (mass_nonneg _ _ _) (mass_nonneg _ _ _))))

theorem gaussian_iff_certificate {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q)
    {K : ℝ → ℕ} (hK : Tendsto K atTop atTop) (p q r : ℝ → Nat.Primes)
    (hp : ∀ᶠ T in atTop, NextPrime (p T) (q T))
    (hq : ∀ᶠ T in atTop, NextPrime (q T) (r T)) :
    Tendsto (fun T => ∫ t : Plane, Real.exp (-‖t‖ ^ 2) *
      ‖roundedThreePrimeSample T (p T) (q T) (r T) (t 0) (t 1) -
        charFun (palm Q : Measure Plane) t‖ ^ 2) atTop (𝓝 0) ↔
      Tendsto (fun T => certificate (palm Q) (unfoldedBlockLaw T 2) (K T)) atTop (𝓝 0) :=
  (sinePalm_gaussian_iff_lower hQ p q r hp hq).trans (certificate_iff_lower hQ hK).symm

end RiemannResearch.Analysis.GapLaplace
