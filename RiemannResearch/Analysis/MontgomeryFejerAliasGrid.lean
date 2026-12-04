/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FejerAliasCells
import RiemannResearch.Analysis.FejerBandwidthAverage
import RiemannResearch.Analysis.MontgomeryFejerArithmeticGrid
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.MontgomeryFejerResolution
import RiemannResearch.Analysis.StretchedExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Fejér quadrature without an ordinate-diameter restriction

The alias cells in `FejerAliasCells` replace the former condition
`M ≥ R * log T * T / 2`. A Cauchy row bound gives an explicit absolute
surplus budget for every positive mesh size and physical bandwidth at least one.
The actual-zero provider retains analytic multiplicities. Reserving half a unit
for the continuous nonzero-gap remainder and half for the quadrature surplus
determines the distinct-zero collision count in its unit interval. Averaging
the physical bandwidth over [W, 2W] gives a mesh proportional to the square
root of W. A finite rational bandwidth grid supplies a witness with explicit slack.

Source: user-provided alias-cell argument, December 3, 2026. The arithmetic
strict inequality cofinally below the analytic diagonal plus two remains open.
-/

noncomputable section
open Zeta23
open scoped BigOperators

namespace RiemannResearch.Analysis.MontgomeryFormFactor
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPoisson FejerFrequencyGrid FejerAliasCells

/-- The central alias contributes at most the explicit zero-frequency budget.
The sum retains all analytic occurrences, including tied ordinates. -/
theorem fejerArithmeticGridEnergy_central_alias_surplus (T R : ℝ)
    {M : ℕ} (hM : 0 < M) :
    (∑ i : Copies T, ∑ j : Copies T,
      if aliasIndex (fejerArithmeticGridStep T R M)
          (copyOrdinate T i - copyOrdinate T j) = 0 then
        cauchyWeight (copyOrdinate T i - copyOrdinate T j) *
          (gridKernel M (fejerArithmeticGridStep T R M *
            (copyOrdinate T i - copyOrdinate T j) / 2) -
            sincSquared R (Real.log T * (copyOrdinate T i - copyOrdinate T j)))
      else 0) ≤ Real.pi^2 / (12 * (M : ℝ)^2) * (pairSum (copyOrdinate T) 0).re := by
  classical
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [pairSum_re_cos]
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hw : 0 ≤ cauchyWeight (copyOrdinate T i - copyOrdinate T j) := by
    unfold cauchyWeight
    positivity
  split_ifs with hk
  · have ha := alias_half_angle (fejerArithmeticGridStep T R M)
      (copyOrdinate T i - copyOrdinate T j)
    rw [hk, Int.cast_zero, zero_mul, sub_zero] at ha
    have hs := (gridKernel_sub_sinc_sq_half_pi_bounds M hM
      (fejerArithmeticGridStep T R M * (copyOrdinate T i - copyOrdinate T j) / 2) ha).2
    have he : (M : ℝ) * (fejerArithmeticGridStep T R M *
        (copyOrdinate T i - copyOrdinate T j) / 2) =
        R * (Real.log T * (copyOrdinate T i - copyOrdinate T j)) / 2 := by
      unfold fejerArithmeticGridStep
      field_simp [hm]
      <;> ring
    rw [he] at hs
    simpa only [sincSquared, mul_comm] using mul_le_mul_of_nonneg_left hs hw
  · positivity

/-- Explicit alias surplus for any certified uniform Cauchy row bound. -/
theorem fejerArithmeticGridEnergy_surplus_alias_bound {T R : ℝ}
    (hT : 1 < T) (hR : 0 < R) {M : ℕ} (hM : 0 < M)
    (hW : 1 ≤ R * Real.log T) (L : ℝ) (hL : 0 ≤ L)
    (hrow : ∀ y : ℝ, (∑ j : Copies T, cauchyWeight (y - copyOrdinate T j)) ≤ L) :
    let surplus := fejerArithmeticGridEnergy T R M -
      (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R
    0 ≤ surplus ∧ surplus ≤
      (Ncount 0 T : ℝ) * L / (M : ℝ)^2 *
        (Real.pi^2 / 12 + 16 * (4 + Real.pi^2) / Real.pi^2 * (R * Real.log T)^2) := by
  dsimp only
  refine ⟨(fejerArithmeticGridEnergy_surplus hT hR hM).1, ?_⟩
  rw [fejerArithmeticGridEnergy_surplus_eq hT hR]
  have h := grid_surplus_sum_le (copyOrdinate T) hM hW L hL hrow
  simp only [card_copies] at h
  simpa only [kernelEnergy, fejerArithmeticGridStep, sincSquared, mul_assoc] using h

/-- The local-count provider discharges the row hypothesis without RH or simplicity.
The only numerical constant left existential is the existing local zero-count constant. -/
theorem exists_fejerArithmeticGridEnergy_surplus_alias_local_count :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M : ℕ,
      1 < T → 0 < R → 0 < M → 1 ≤ R * Real.log T →
      fejerArithmeticGridEnergy T R M -
        (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R ≤
        C * (Ncount 0 T : ℝ) * Real.log (T+3) * (R * Real.log T)^2 / (M : ℝ)^2 := by
  obtain ⟨C, hC, hrow⟩ := MontgomeryLocalMass.exists_actual_cauchy_row_bound
  let a : ℝ := Real.pi^2 / 12
  let b : ℝ := 16 * (4 + Real.pi^2) / Real.pi^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨C * (a+b), by positivity, ?_⟩
  intro T R M hT hR hM hW
  have ht : 0 ≤ T := by linarith
  have hl : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
  have hw2 : 1 ≤ (R * Real.log T)^2 := by
    have h := mul_le_mul hW hW (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith only [hW] : 0 ≤ R * Real.log T)
    simpa only [one_mul, pow_two] using h
  have hcoef : a + b * (R * Real.log T)^2 ≤ (a+b) * (R * Real.log T)^2 := by
    have h := mul_le_mul_of_nonneg_left hw2 ha
    nlinarith only [h]
  calc
    _ ≤ (Ncount 0 T : ℝ) * (C * Real.log (T+3)) / (M : ℝ)^2 *
        (a + b * (R * Real.log T)^2) :=
      (fejerArithmeticGridEnergy_surplus_alias_bound hT hR hM hW
        (C * Real.log (T+3)) (by positivity) (hrow T ht)).2
    _ ≤ (Ncount 0 T : ℝ) * (C * Real.log (T+3)) / (M : ℝ)^2 *
        ((a+b) * (R * Real.log T)^2) :=
      mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = _ := by ring

/-- At heights at least nine the alias surplus has the usual `N log T` form. -/
theorem exists_fejerArithmeticGridEnergy_surplus_alias_log :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M : ℕ,
      9 ≤ T → 0 < R → 0 < M → 1 ≤ R * Real.log T →
      fejerArithmeticGridEnergy T R M -
        (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R ≤
        C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)^2 / (M : ℝ)^2 := by
  obtain ⟨C, hC, hbound⟩ := exists_fejerArithmeticGridEnergy_surplus_alias_local_count
  refine ⟨2*C, by positivity, ?_⟩
  intro T R M hT hR hM hW
  have ht : 0 < T := by linarith
  have hlog : Real.log (T+3) ≤ 2*Real.log T := by
    calc
      _ ≤ Real.log (T*T) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul ht.ne' ht.ne']; ring
  calc
    _ ≤ C * (Ncount 0 T : ℝ) * Real.log (T+3) * (R * Real.log T)^2 / (M : ℝ)^2 :=
      hbound T R M (by linarith) hR hM hW
    _ ≤ C * (Ncount 0 T : ℝ) * (2*Real.log T) * (R * Real.log T)^2 / (M : ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

/-- Doubling the squared resolving radius reserves half a unit for quadrature. -/
theorem fejerNonzeroGapRemainder_lt_half_of_double_resolving_radius {T R : ℝ}
    (hT : 1 < T) (hresolve : Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R) :
    fejerNonzeroGapRemainder T R < (1 : ℝ) / 2 := by
  have hB := fejerGapBudget_nonneg T
  have hs : 0 < Real.sqrt (2 * (fejerGapBudget T + 1)) :=
    Real.sqrt_pos.2 (by linarith)
  have hR : 0 < R := hs.trans_le hresolve
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * (fejerGapBudget T + 1) by linarith)
  have hmul := mul_le_mul hresolve hresolve hs.le hR.le
  have hR2 : 2 * (fejerGapBudget T + 1) ≤ R ^ 2 := by
    nlinarith only [hsq, hmul]
  apply (fejerNonzeroGapRemainder_le_gapBudget hT hR).trans_lt
  apply (div_lt_iff₀ (by positivity : 0 < R ^ 2)).mpr
  linarith only [hR2]

/-- An absolute half-unit surplus resolves the collision count with no height loss. -/
theorem fejerArithmeticGridEnergy_collision_unit_interval_of_half_surplus
    {T R : ℝ} (hT : 1 < T) {M : ℕ} (hM : 0 < M)
    (hresolve : Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R)
    (hsurplus : fejerArithmeticGridEnergy T R M -
      (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R ≤ (1 : ℝ) / 2) :
    let value := fejerArithmeticGridEnergy T R M - (analyticPairCount T : ℝ)
    (distinctZeroCollision T : ℝ) ≤ value ∧
      value < (distinctZeroCollision T : ℝ) + 1 := by
  have hB := fejerGapBudget_nonneg T
  have hR : 0 < R := (Real.sqrt_pos.2
    (show 0 < 2 * (fejerGapBudget T + 1) by linarith)).trans_le hresolve
  have he := normalized_fejer_sub_analytic_eq hT hR
  have hs0 := fejerNonzeroGapRemainder_nonneg T R
  have hg0 := (fejerArithmeticGridEnergy_surplus hT hR hM).1
  have hs := fejerNonzeroGapRemainder_lt_half_of_double_resolving_radius hT hresolve
  dsimp only
  exact ⟨by linarith only [he, hs0, hg0],
    by linarith only [he, hs, hsurplus]⟩

/-- Turning a real square-root mesh budget into the denominator-free condition. -/
private theorem alias_mesh_square_budget {A W ε : ℝ} (hA : 0 ≤ A)
    (hW : 0 ≤ W) (hε : 0 < ε) {M : ℕ}
    (hmesh : W * Real.sqrt (A / ε) ≤ (M : ℝ)) :
    A * W ^ 2 ≤ ε * (M : ℝ) ^ 2 := by
  have hs := Real.sq_sqrt (div_nonneg hA hε.le)
  have hmul := mul_le_mul hmesh hmesh (by positivity : 0 ≤ W * Real.sqrt (A / ε))
    (Nat.cast_nonneg M)
  have hmul2 : (W * Real.sqrt (A / ε)) ^ 2 ≤ (M : ℝ) ^ 2 := by
    simpa only [pow_two] using hmul
  rw [mul_pow, hs] at hmul2
  have h := mul_le_mul_of_nonneg_left hmul2 hε.le
  have he : ε * (W ^ 2 * (A / ε)) = A * W ^ 2 := by
    field_simp [hε.ne']
  rwa [he] at h

/-- A square-root mesh suffices for any positive absolute error allowance.
There is no condition involving the full ordinate diameter. -/
theorem exists_fejerArithmeticGridEnergy_alias_sqrt_mesh :
    ∃ C : ℝ, 0 < C ∧ ∀ T R ε : ℝ, ∀ M : ℕ,
      9 ≤ T → 0 < R → 0 < M → 1 ≤ R * Real.log T → 0 < ε →
      R * Real.log T * Real.sqrt (C * (Ncount 0 T : ℝ) * Real.log T / ε) ≤ (M : ℝ) →
      fejerArithmeticGridEnergy T R M -
        (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := exists_fejerArithmeticGridEnergy_surplus_alias_log
  refine ⟨C, hC, ?_⟩
  intro T R ε M hT hR hM hW hε hmesh
  have hl : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hbudget := alias_mesh_square_budget
    (show 0 ≤ C * (Ncount 0 T : ℝ) * Real.log T by positivity)
    (show 0 ≤ R * Real.log T by linarith only [hW]) hε hmesh
  apply (hbound T R M hT hR hM hW).trans
  exact (div_le_iff₀ (by positivity : 0 < (M : ℝ)^2)).mpr hbudget

/-- The doubled resolving radius has physical bandwidth at least one above height nine. -/
theorem one_le_fejer_bandwidth_of_double_resolving_radius {T R : ℝ}
    (hT : 9 ≤ T) (hresolve : Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R) :
    1 ≤ R * Real.log T := by
  have hB := fejerGapBudget_nonneg T
  have hs0 := Real.sqrt_nonneg (2 * (fejerGapBudget T + 1))
  have hs := Real.sq_sqrt (show 0 ≤ 2 * (fejerGapBudget T + 1) by linarith)
  have hroot : 1 ≤ Real.sqrt (2 * (fejerGapBudget T + 1)) := by
    nlinarith only [hB, hs0, hs]
  have hR : 1 ≤ R := hroot.trans hresolve
  have hlog : 1 ≤ Real.log T := one_le_log_of_six_le (by linarith)
  have h := mul_le_mul hR hlog (by norm_num : (0 : ℝ) ≤ 1)
    (by linarith only [hR] : 0 ≤ R)
  simpa only [one_mul] using h

/-- The alias mesh and doubled resolving radius identify the exact collision count
in its unit interval. Analytic multiplicity is retained, and the collision count
is not asserted to vanish. -/
theorem exists_fejerArithmeticGridEnergy_alias_collision_unit_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M : ℕ,
      9 ≤ T → 0 < M → Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      R * Real.log T * Real.sqrt (2 * C * (Ncount 0 T : ℝ) * Real.log T) ≤ (M : ℝ) →
      let value := fejerArithmeticGridEnergy T R M - (analyticPairCount T : ℝ)
      (distinctZeroCollision T : ℝ) ≤ value ∧
        value < (distinctZeroCollision T : ℝ) + 1 := by
  obtain ⟨C, hC, hmesh⟩ := exists_fejerArithmeticGridEnergy_alias_sqrt_mesh
  refine ⟨C, hC, ?_⟩
  intro T R M hT hM hresolve hsize
  have hB := fejerGapBudget_nonneg T
  have hR : 0 < R := (Real.sqrt_pos.2
    (show 0 < 2 * (fejerGapBudget T + 1) by linarith)).trans_le hresolve
  apply fejerArithmeticGridEnergy_collision_unit_interval_of_half_surplus
    (by linarith) hM hresolve
  apply hmesh T R (1/2) M hT hR hM
    (one_le_fejer_bandwidth_of_double_resolving_radius hT hresolve) (by norm_num)
  have he : C * (Ncount 0 T : ℝ) * Real.log T / (1/2 : ℝ) =
      2 * C * (Ncount 0 T : ℝ) * Real.log T := by ring
  simpa only [he] using hsize

/-- A strict continuous arithmetic margin transfers to the alias grid whenever
the supplied surplus budget fits. Conditional research reduction: the strict
continuous arithmetic margin remains an explicit open premise. -/
theorem criticalLine_of_fejerArithmeticGrid_alias_margin {T R ε : ℝ}
    (hT : 1 < T) (hR : 0 < R) {M : ℕ} (hM : 0 < M)
    (hsurplus : fejerArithmeticGridEnergy T R M -
      (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R ≤ ε)
    (hmargin : (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R + ε <
      (analyticPairCount T : ℝ) + 2) :
    ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  apply (fejer_critical_line_iff hT).mp
  exact ⟨R, hR, (exists_fejerArithmeticGridEnergy_lt_iff hT hR).mp
    ⟨M, hM, by linarith only [hsurplus, hmargin]⟩⟩

open FejerBandwidthAverage

/-- Actual arithmetic grid energy minus the continuous energy at physical bandwidth `v`. -/
def fejerPhysicalBandwidthSurplus (T : ℝ) (M : ℕ) (v : ℝ) : ℝ :=
  fejerArithmeticGridEnergy T (v / Real.log T) M -
    (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T (v / Real.log T)

/-- Exact signed occurrence expansion in the physical bandwidth variable. -/
theorem fejerPhysicalBandwidthSurplus_eq {T v : ℝ} (hT : 1 < T) (hv : 0 < v) (M : ℕ) :
    fejerPhysicalBandwidthSurplus T M v = bandwidthSurplus (copyOrdinate T) M v := by
  have hl := Real.log_pos hT
  rw [fejerPhysicalBandwidthSurplus, fejerArithmeticGridEnergy_surplus_eq hT (div_pos hv hl)]
  simp only [kernelEnergy, bandwidthSurplus, bandwidthDefect, fejerArithmeticGridStep,
    sincSquared, ← mul_assoc, div_mul_cancel₀ _ hl.ne']

/-- The explicit average bound for the actual zeros, with analytic multiplicities. -/
theorem fejerPhysicalBandwidthSurplus_mean_le {T W : ℝ} (hT : 1 < T) (hW : 1 ≤ W)
    {M : ℕ} (hM : 0 < M) {L : ℝ}
    (hrow : ∀ y, (∑ j : Copies T, cauchyWeight (y - copyOrdinate T j)) ≤ L) :
    bandwidthMean W (fejerPhysicalBandwidthSurplus T M) ≤
      (Ncount 0 T : ℝ) * L / (M : ℝ) ^ 2 * (Real.pi ^ 2 / 12 + (200 / Real.pi) * W) := by
  have he : bandwidthMean W (fejerPhysicalBandwidthSurplus T M) =
      bandwidthMean W (bandwidthSurplus (copyOrdinate T) M) := by
    unfold bandwidthMean
    apply congrArg (fun x : ℝ => x / W)
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by linarith : W ≤ 2 * W)] at hv
    exact fejerPhysicalBandwidthSurplus_eq hT ((zero_lt_one.trans_le hW).trans_le hv.1) M
  rw [he]
  simpa only [card_copies] using bandwidthMean_surplus_le (copyOrdinate T) hM hW hrow

/-- A mesh with square-root dependence on the starting physical bandwidth
admits a bandwidth with any prescribed positive surplus tolerance. -/
theorem exists_fejerArithmeticGridEnergy_averaged_sqrt_mesh :
    ∃ C : ℝ, 0 < C ∧ ∀ T W ε : ℝ, ∀ M : ℕ, 9 ≤ T → 1 ≤ W → 0 < ε → 0 < M →
      Real.sqrt (C * (Ncount 0 T : ℝ) * Real.log T * W / ε) ≤ (M : ℝ) →
      ∃ v ∈ Set.Icc W (2 * W), fejerPhysicalBandwidthSurplus T M v ≤ ε := by
  obtain ⟨A, hA, hrow⟩ := MontgomeryLocalMass.exists_actual_cauchy_row_bound
  let a := Real.pi ^ 2 / 12
  let b := 200 / Real.pi
  let C := 2 * A * (a + b)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro T W ε M hT hW hε hM hmesh
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hw := zero_lt_one.trans_le hW
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog : Real.log (T + 3) ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T * T) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul ht.ne' ht.ne']; ring
  have hcoef : a + b * W ≤ (a + b) * W := by
    have hh := mul_le_mul_of_nonneg_left hW ha
    nlinarith only [hh]
  obtain ⟨v, hv, hbound⟩ := exists_bandwidth_surplus_le (copyOrdinate T) hM hW (hrow T ht.le)
  refine ⟨v, hv, ?_⟩
  rw [fejerPhysicalBandwidthSurplus_eq (by linarith : 1 < T) (hw.trans_le hv.1)]
  rw [card_copies] at hbound
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hmesh
  rw [← sq, ← sq, Real.sq_sqrt (by positivity)] at hsq
  calc
    _ ≤ (Ncount 0 T : ℝ) * (A * Real.log (T + 3)) / (M : ℝ) ^ 2 * (a + b * W) := hbound
    _ = ((Ncount 0 T : ℝ) * A / (M : ℝ) ^ 2) * (Real.log (T + 3) * (a + b * W)) := by ring
    _ ≤ ((Ncount 0 T : ℝ) * A / (M : ℝ) ^ 2) * ((2 * Real.log T) * ((a + b) * W)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hlog hcoef (by positivity) (by positivity))
        (by positivity)
    _ = C * (Ncount 0 T : ℝ) * Real.log T * W / (M : ℝ) ^ 2 := by dsimp [C]; ring
    _ ≤ ε := (div_le_iff₀ (by positivity)).mpr (by
      have hh := (div_le_iff₀ hε).mp hsq
      linarith only [hh])

/-- Explicit rational rounding allowance on the finite grid inside the original interval. -/
theorem fejerPhysicalBandwidthSurplus_rational_selection {T W v ε : ℝ}
    (hT : 1 < T) (hW : 1 ≤ W) (hv : v ∈ Set.Icc W (2 * W)) {M q : ℕ}
    (hM : 0 < M) (hq : 0 < q) (hs : fejerPhysicalBandwidthSurplus T M v ≤ ε) :
    ∃ k ∈ rationalBandwidthGrid W q, fejerPhysicalBandwidthSurplus T M ((k : ℝ) / (q : ℝ)) ≤
      ε + 2 * (Ncount 0 T : ℝ) ^ 2 / (q : ℝ) := by
  obtain ⟨k, hk, hdist⟩ := exists_mem_rationalBandwidthGrid_near hW hv hq
  have hkmem := (mem_rationalBandwidthGrid_iff hq k).mp hk
  have hw := zero_lt_one.trans_le hW
  rw [fejerPhysicalBandwidthSurplus_eq hT (hw.trans_le hv.1)] at hs
  refine ⟨k, hk, ?_⟩
  rw [fejerPhysicalBandwidthSurplus_eq hT (hw.trans_le hkmem.1)]
  have h := (le_abs_self _).trans (bandwidthSurplus_abs_sub_le (copyOrdinate T) hM ((k : ℝ) / (q : ℝ)) v)
  rw [card_copies] at h
  have hh := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * (Ncount 0 T : ℝ) ^ 2)
  rw [mul_one_div] at hh
  linarith only [h, hh, hs]

/-- The selected radius retains the resolving-radius condition. The interval
recovers the exact integer collision count for the actual analytic-copy family. -/
theorem exists_fejerArithmeticGridEnergy_averaged_collision_unit_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M : ℕ, 9 ≤ T → 0 < M →
      Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      Real.sqrt (2 * C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)) ≤ (M : ℝ) →
      ∃ r ∈ Set.Icc R (2 * R),
        let value := fejerArithmeticGridEnergy T r M - (analyticPairCount T : ℝ)
        (distinctZeroCollision T : ℝ) ≤ value ∧ value < (distinctZeroCollision T : ℝ) + 1 := by
  obtain ⟨C, hC, hmesh⟩ := exists_fejerArithmeticGridEnergy_averaged_sqrt_mesh
  refine ⟨C, hC, ?_⟩
  intro T R M hT hM hresolve hsize
  have ht : 1 < T := by linarith
  have hl := Real.log_pos ht
  have hw := one_le_fejer_bandwidth_of_double_resolving_radius hT hresolve
  obtain ⟨v, hv, hs⟩ := hmesh T (R * Real.log T) (1 / 2) M hT hw (by norm_num) hM (by
    convert hsize using 2 <;> ring)
  have hr : R ≤ v / Real.log T := (le_div_iff₀ hl).mpr hv.1
  refine ⟨v / Real.log T, ⟨hr, (div_le_iff₀ hl).mpr (by linarith only [hv.2])⟩, ?_⟩
  exact fejerArithmeticGridEnergy_collision_unit_interval_of_half_surplus ht hM
    (hresolve.trans hr) hs

/-- A fully finite bandwidth choice for the collision interval. A quarter unit
each for averaging and rational rounding supplies the required half unit. -/
theorem exists_fejerArithmeticGridEnergy_rational_collision_unit_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M q : ℕ, 9 ≤ T → 0 < M → 0 < q →
      Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      Real.sqrt (4 * C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)) ≤ (M : ℝ) →
      8 * (Ncount 0 T : ℝ) ^ 2 ≤ (q : ℝ) →
      ∃ k ∈ rationalBandwidthGrid (R * Real.log T) q,
        let r := ((k : ℝ) / (q : ℝ)) / Real.log T
        let value := fejerArithmeticGridEnergy T r M - (analyticPairCount T : ℝ)
        (distinctZeroCollision T : ℝ) ≤ value ∧ value < (distinctZeroCollision T : ℝ) + 1 := by
  obtain ⟨C, hC, hmesh⟩ := exists_fejerArithmeticGridEnergy_averaged_sqrt_mesh
  refine ⟨C, hC, ?_⟩
  intro T R M q hT hM hq hresolve hsize hden
  have ht : 1 < T := by linarith
  have hl := Real.log_pos ht
  have hw := one_le_fejer_bandwidth_of_double_resolving_radius hT hresolve
  obtain ⟨v, hv, hs⟩ := hmesh T (R * Real.log T) (1 / 4) M hT hw (by norm_num) hM (by
    convert hsize using 2 <;> ring)
  obtain ⟨k, hk, hslack⟩ := fejerPhysicalBandwidthSurplus_rational_selection ht hw hv hM hq hs
  have hkmem := (mem_rationalBandwidthGrid_iff hq k).mp hk
  have hr : R ≤ ((k : ℝ) / (q : ℝ)) / Real.log T := (le_div_iff₀ hl).mpr hkmem.1
  have hround : 2 * (Ncount 0 T : ℝ) ^ 2 / (q : ℝ) ≤ 1 / 4 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr (by linarith only [hden])
  refine ⟨k, hk, fejerArithmeticGridEnergy_collision_unit_interval_of_half_surplus ht hM
    (hresolve.trans hr) ?_⟩
  exact hslack.trans (by linarith only [hround])

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejerPhysicalBandwidthSurplus_mean_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejerPhysicalBandwidthSurplus_mean_le

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.exists_fejerArithmeticGridEnergy_averaged_sqrt_mesh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fejerArithmeticGridEnergy_averaged_sqrt_mesh

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.exists_fejerArithmeticGridEnergy_averaged_collision_unit_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fejerArithmeticGridEnergy_averaged_collision_unit_interval

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.exists_fejerArithmeticGridEnergy_rational_collision_unit_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fejerArithmeticGridEnergy_rational_collision_unit_interval

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejerArithmeticGridEnergy_central_alias_surplus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejerArithmeticGridEnergy_central_alias_surplus

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejerArithmeticGridEnergy_surplus_alias_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejerArithmeticGridEnergy_surplus_alias_bound
/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.exists_fejerArithmeticGridEnergy_surplus_alias_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fejerArithmeticGridEnergy_surplus_alias_log
/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.exists_fejerArithmeticGridEnergy_alias_sqrt_mesh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fejerArithmeticGridEnergy_alias_sqrt_mesh
/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.exists_fejerArithmeticGridEnergy_alias_collision_unit_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fejerArithmeticGridEnergy_alias_collision_unit_interval

end RiemannResearch.Analysis.MontgomeryFormFactor
