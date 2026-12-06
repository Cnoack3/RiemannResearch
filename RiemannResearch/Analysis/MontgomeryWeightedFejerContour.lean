/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.MontgomeryCauchyGram
import RiemannResearch.Analysis.MontgomeryWeightedFejer
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.PrimeMellinMarkReadout
import RiemannResearch.Analysis.PrimeMellinJumps
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed prime-contour representation of the weighted Fejér observable

Starting at a positive height with empty cutoff, the complete signed Landau
rectangles give inclusive Mellin prefixes. At each height their jumps at
integer multiples of log 2 determine each marked atom's analytic order.
Testing a proposed complex coordinate in the moment readout yields zero off
the support. Thus both the pair term and its squared-order diagonal can be
defined from the contour alone. The sums below have finite support at each
height. No effective isolation algorithm or signed cancellation estimate is
asserted.

The readout uses the existing finite Lagrange moment reconstruction in
`PrimeMellinMarkReadout` and retains the right, top, left and bottom sides
of the signed rectangle. The remaining arithmetic question is whether the
absolute (unnormalized) difference of the two readings tends to zero.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryWeightedFejerContour
open ActualZeroOrdinate MontgomeryFormFactor MontgomeryPoisson OrdinateCollisionCertificate
open MontgomeryFixedAnchorFejer MontgomeryWeightedFejer
open PrimeMellinJumps PrimeMellinMarkReadout

/-- Order read from the signed prime moments at a proposed coordinate. -/
def contourOrder (A u T : ℝ) (z : ℂ) : ℝ :=
  if 0 < z.im ∧ z.im ≤ T then sInf (energiesAt (jumpMoment A z.im u) (mark u z)) else 0

/-- With nonzero frequency a marked coordinate separates distinct complex
zeros, including those at the same ordinate. -/
theorem contourOrder_eq {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hu : u ≠ 0)
    (T : ℝ) (z : ℂ) :
    contourOrder A u T z = if z ∈ cutoff T then (zeroMult z : ℝ) else 0 := by
  classical
  by_cases hz : z ∈ cutoff T
  · obtain ⟨hv,hp,ht⟩ := mem_cutoff.mp hz
    rw [contourOrder, if_pos ⟨hp,ht⟩, if_pos hz]
    exact readout_at_zero hA hb hu
      (Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hv,hp,le_rfl⟩,rfl⟩)
  · rw [if_neg hz,contourOrder]
    split_ifs with h
    · rw [(atomWeight_isLeast hA hb z.im u (mark u z)).csInf_eq]
      apply Finset.sum_eq_zero
      intro y hy
      apply if_neg
      intro he
      have hreal : y.re = z.re := by
        have hh := mul_left_cancel₀ hu (Real.exp_injective (show
          Real.exp (u*(y.re-1 / 2)) = Real.exp (u*(z.re-1 / 2)) from he))
        linarith only [hh]
      obtain ⟨hmem,hheight⟩ := Finset.mem_filter.mp hy
      have heq : y = z := Complex.ext hreal hheight
      exact hz (heq ▸ ActualZeroCoshMass.cutoff_subset_of_le h.2 hmem)
    · rfl

/-- Moment of the contour-recovered atomic measure. The index is the whole
complex plane so no zero locations are supplied as input. -/
def contourSum (A u T : ℝ) (f : ℂ → ℝ) : ℝ :=
  ∑' z : ℂ, contourOrder A u T z * f z

theorem contourSum_eq {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hu : u ≠ 0)
    (T : ℝ) (f : ℂ → ℝ) : contourSum A u T f = realSum T f := by
  classical
  rw [contourSum, tsum_eq_sum (f := fun z : ℂ => contourOrder A u T z * f z) (s := cutoff T) (fun z hz => by
    rw [contourOrder_eq hA hb hu,if_neg hz,zero_mul])]
  apply Finset.sum_congr rfl
  intro z hz
  rw [contourOrder_eq hA hb hu,if_pos hz]

/-- Finite weighted pair reading from complete signed prime rectangles. -/
def contourPair (A u T : ℝ) : ℝ :=
  contourSum A u T fun z =>
    (contourSum A u T fun y => cauchyWeight (z.im-y.im)*sincSquared (Real.log T) (z.im-y.im)) /
      (1+z.im^2)^2

/-- Whole-complex-zero diagonal with squared analytic orders. -/
def contourDiagonal (A u T : ℝ) : ℝ :=
  contourSum A u T fun z => contourOrder A u T z/(1+z.im^2)^2

/-- Exact signed representation at every real cutoff, including endpoints
that are zero ordinates. -/
theorem weightedFejer_eq_signed_contour {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) (T : ℝ) : weightedFejer T = contourPair A u T - contourDiagonal A u T := by
  classical
  unfold contourPair contourDiagonal
  simp_rw [contourSum_eq hA hb hu]
  change (∑ z ∈ cutoff T, anchorWeight z * excess z T (Real.log T)) =
    (∑ z ∈ cutoff T, (zeroMult z : ℝ) * _) - ∑ z ∈ cutoff T, (zeroMult z : ℝ) * _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  rw [contourOrder_eq hA hb hu,if_pos hz]
  unfold anchorWeight excess
  ring

theorem signed_contour_limit {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hu : u ≠ 0) :
    Tendsto (fun T : ℝ => contourPair A u T - contourDiagonal A u T) atTop (𝓝 weightedLimit) :=
  weightedFejer_limit.congr (weightedFejer_eq_signed_contour hA hb hu)

/-- The open arithmetic estimate is absolute cancellation of the weighted pair
reading against its analytic diagonal. This equivalence supplies no such estimate. -/
theorem signed_contour_cancellation_iff_RH {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) :
    Tendsto (fun T : ℝ => contourPair A u T - contourDiagonal A u T) atTop (𝓝 0) ↔
      RiemannHypothesis := by
  simpa only [← weightedFejer_eq_signed_contour hA hb hu] using weightedFejer_tendsto_zero_iff_RH

/-- Fixed lower height one and the powers of two give one purely arithmetic
criterion, with no auxiliary base-height or frequency assumptions. -/
theorem dyadic_signed_contour_criterion_iff_RH :
    Tendsto (fun T : ℝ => contourPair 1 (Real.log 2) T - contourDiagonal 1 (Real.log 2) T)
      atTop (𝓝 0) ↔ RiemannHypothesis :=
  signed_contour_cancellation_iff_RH (by norm_num) ActualZeroReciprocalConstant.cutoff_one_empty
    (Real.log_pos (by norm_num)).ne'

/--
info:
'RiemannResearch.Analysis.MontgomeryWeightedFejerContour.contourOrder_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contourOrder_eq

/--
info:
'RiemannResearch.Analysis.MontgomeryWeightedFejerContour.weightedFejer_eq_signed_contour'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weightedFejer_eq_signed_contour

/--
info:
'RiemannResearch.Analysis.MontgomeryWeightedFejerContour.dyadic_signed_contour_criterion_iff_RH'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_signed_contour_criterion_iff_RH

end RiemannResearch.Analysis.MontgomeryWeightedFejerContour
