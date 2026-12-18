/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ReflectedPassageEdgeTail
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ReflectedPassagePressure
import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.RunEdgeRate
import RiemannResearch.Analysis.RunEdgeSecant
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Finite reflected passage laws under RH

The Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/airy.html#mark.
The marked readings agree before averaging over multiplicities.
-/
set_option autoImplicit false
noncomputable section

open Zeta23
open scoped BigOperators

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray

open ActualZeroOrdinate

/-- The two marked arrays agree with the orbit at every cell, including
cells outside the cubic schedule. -/
theorem step_eq_orbit_of_RH (hRH : RiemannHypothesis) {T : ℝ} (c : Copies T)
    (v : View) (m j r : ℕ) :
    step v m j r (c.1.1.re-1/2) c.1.1.im = step .orbit m j r 0 c.1.1.im := by
  have hz : c.1.1.re - 1/2 = 0 := abs_nonpos_iff.mp
    ((displacement_le_maximal c.1.2).trans_eq (maximalDisplacement_eq_zero_iff_RH.mpr hRH))
  rw [hz]
  cases v <;> simp [step, View.amplitude]

/-- Equality of the full two-endpoint fields for every row order and mesh. -/
theorem field_eq_orbit_of_RH (hRH : RiemannHypothesis) {T : ℝ} (c : Copies T)
    (v : View) (order : RowOrder) (n m : ℕ) (x y : ℝ) :
    field v order n m (c.1.1.re-1/2) c.1.1.im x y =
      field .orbit order n m 0 c.1.1.im x y := by
  have hr (j : ℕ) :
      row v m (c.1.1.re-1/2) c.1.1.im j = row .orbit m 0 c.1.1.im j := by
    funext t
    simp only [row, step_eq_orbit_of_RH hRH c v]
  simp only [field, hr]

theorem three_eq_diagonal_of_RH (hRH : RiemannHypothesis) (K : Set (ℝ × ℝ))
    (order : RowOrder) {T : ℝ} (c : Copies T) :
    three K order T c.1.1 = diagonal (observation K .orbit order T c.1.1) := by
  have he (v : View) :
      observation K v order T c.1.1 = observation K .orbit order T c.1.1 := by
    apply ContinuousMap.ext
    intro z
    exact (field_eq_orbit_of_RH hRH c v order (rows T) (mesh T) z.val.1 z.val.2).trans
      (field_eq_orbit_of_RH hRH c .orbit order (rows T) (mesh T) z.val.1 z.val.2).symm
  rw [three, he .pareto, he .ingham]
  rfl

theorem meanSquareDiscrepancy_zero_of_RH (hRH : RiemannHypothesis)
    (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder) (T : ℝ) :
    meanSquareDiscrepancy K order T = 0 := by
  simp [meanSquareDiscrepancy, three_eq_diagonal_of_RH hRH K order]

theorem copy_displacement_zero_of_RH (hRH : RiemannHypothesis) (order : RowOrder)
    {n : ℕ} (hn : 0 < n) {T : ℝ} (c : Copies T) :
    passageDisplacement order n c.1.1 = 0 :=
  le_antisymm (((passageDisplacement_le order hn _).trans
    (displacement_le_maximal c.1.2)).trans_eq (maximalDisplacement_eq_zero_iff_RH.mpr hRH))
    (passageDisplacement_nonneg _ _ _)

/-- Exact finite strict tail, also at width zero. -/
theorem passageEdgeTail_zero_of_RH (hRH : RiemannHypothesis) (order : RowOrder)
    {n : ℕ} (hn : 0 < n) {T a : ℝ} (hN : 0 < Ncount 0 T) (ha : 0 ≤ a) :
    passageEdgeTail order n T a = 0 := by
  have hm := passageEdgeTail_mul_count order hn hN ha
  rw [passageStripCount, realSum_eq_copies] at hm
  simp only [copy_displacement_zero_of_RH hRH order hn, not_lt.mpr ha, if_false,
    Finset.sum_const_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_right (Nat.cast_ne_zero.mpr hN.ne')

/-- Every real tilt has the same partition and zero mean displacement. -/
theorem edgePartition_and_mean_of_RH (hRH : RiemannHypothesis) (order : RowOrder)
    {n : ℕ} (hn : 0 < n) (T τ : ℝ) :
    edgePartition order n T τ = (Ncount 0 T : ℝ) ∧ edgeTiltMean order n T τ = 0 := by
  constructor
  · simp only [edgePartition, copy_displacement_zero_of_RH hRH order hn, mul_zero,
      Real.exp_zero, edge_copy_sum_one]
  · simp [edgeTiltMean, copy_displacement_zero_of_RH hRH order hn]

/-- No cap restriction on s or sign restriction on the two tilts. -/
theorem edgeSecant_zero_of_RH (hRH : RiemannHypothesis) (order : RowOrder)
    {n : ℕ} (hn : 0 < n) (T a b s : ℝ) :
    edgeSecant order n T a b s = 0 := by
  simp only [edgeSecant, flooredEdgeCDF, tiltedOriginCDF, edgePartition,
    copy_displacement_zero_of_RH hRH order hn, mul_zero, sub_self, zero_div]

#print axioms three_eq_diagonal_of_RH
#print axioms meanSquareDiscrepancy_zero_of_RH
#print axioms passageEdgeTail_zero_of_RH
#print axioms edgePartition_and_mean_of_RH
#print axioms edgeSecant_zero_of_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
