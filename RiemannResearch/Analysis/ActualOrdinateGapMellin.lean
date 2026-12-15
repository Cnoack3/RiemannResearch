import RiemannResearch.Analysis.ActualOrdinateMovingRoot
import RiemannResearch.Analysis.ActualOrdinatePathMellin
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.ActualOrdinatePrimePathCriterion
import RiemannResearch.Analysis.ActualCenteredConsecutiveGapPatch
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.JointMellinCharacters
import RiemannResearch.Analysis.UniformLabelLimits
import Mathlib.Tactic.Ring

/-!
# Reconstructing the anchored path from the two-sided gap process

The gap law does not determine an absolute origin. Summing in both directions
with value zero at the root recovers exactly the anchored path. Its balanced
Mellin tests thus characterize the entire gap law, for any proposed target.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ThreePrimeFirstGap

/-- Two-sided cumulative sum pinned to zero at the selected occurrence. -/
def gapPrimitive (g : ℤ → ℝ) (r : ℤ) : ℝ :=
  if 0 ≤ r then ∑ i ∈ Finset.range r.toNat, g (i : ℤ)
  else -(∑ i ∈ Finset.range (-r).toNat, g (-(i : ℤ) - 1))

theorem continuous_gapPrimitive : Continuous gapPrimitive := by
  apply continuous_pi
  intro r
  unfold gapPrimitive
  by_cases hr : 0 ≤ r
  · simp only [if_pos hr]
    fun_prop
  · simp only [if_neg hr]
    fun_prop

private theorem gapPrimitive_nat (g : ℤ → ℝ) (n : ℕ) :
    gapPrimitive g (n : ℤ) = ∑ i ∈ Finset.range n, g (i : ℤ) := by
  simp [gapPrimitive]

private theorem gapPrimitive_neg (g : ℤ → ℝ) (n : ℕ) :
    gapPrimitive g (-(n : ℤ)) = -(∑ i ∈ Finset.range n, g (-(i : ℤ) - 1)) := by
  cases n with
  | zero => simp [gapPrimitive]
  | succ n => rw [gapPrimitive, if_neg (by omega), neg_neg, Int.toNat_natCast]

theorem centeredGapPatch_gapPrimitive (g : ℤ → ℝ) :
    centeredGapPatch (gapPrimitive g) = g := by
  funext r
  rw [centeredGapPatch]
  cases r with
  | ofNat n =>
    change gapPrimitive g ((n : ℤ) + 1) - gapPrimitive g (n : ℤ) = g (n : ℤ)
    rw [← Int.natCast_succ, gapPrimitive_nat, gapPrimitive_nat, Finset.sum_range_succ]
    ring
  | negSucc n =>
    rw [show Int.negSucc n + 1 = -(n : ℤ) by omega,
      show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
      gapPrimitive_neg, gapPrimitive_neg, Finset.sum_range_succ,
      show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega]
    ring

theorem gapPrimitive_centeredGapPatch (x : ℤ → ℝ) (r : ℤ) :
    gapPrimitive (centeredGapPatch x) r = x r - x 0 := by
  cases r with
  | ofNat n =>
    change gapPrimitive (centeredGapPatch x) (n : ℤ) = x (n : ℤ) - x 0
    rw [gapPrimitive_nat]
    simpa only [Nat.cast_add, Nat.cast_zero, Nat.cast_one,
      centeredGapPatch] using Finset.sum_range_sub (fun i : ℕ => x (i : ℤ)) n
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, gapPrimitive_neg,
      ← Finset.sum_neg_distrib]
    have he (i : ℕ) : -centeredGapPatch x (-(i : ℤ) - 1) =
        x (-((i + 1 : ℕ) : ℤ)) - x (-(i : ℤ)) := by
      rw [centeredGapPatch, neg_sub, sub_add_cancel,
        show -((i + 1 : ℕ) : ℤ) = -(i : ℤ) - 1 by omega]
    simp_rw [he]
    simpa using Finset.sum_range_sub (fun i : ℕ => x (-(i : ℤ))) (n + 1)

end RiemannResearch.Analysis.ThreePrimeFirstGap

namespace RiemannResearch.Analysis.ActualOrdinatePath
open ThreePrimeFirstGap

/-- The gap pushforward is invertible after anchoring. This identity holds
for every absolute law, including finite samples with ties. -/
theorem recover_anchored_law (μ : ProbabilityMeasure Path) (c : ℝ) :
    (((μ.map (continuous_anchor c).measurable.aemeasurable).map
      continuous_centeredGapPatch.measurable.aemeasurable).map
        continuous_gapPrimitive.measurable.aemeasurable) =
    μ.map (continuous_anchor c).measurable.aemeasurable := by
  apply Subtype.ext
  change Measure.map gapPrimitive (Measure.map centeredGapPatch
    (Measure.map (anchor c) (μ : Measure Path))) = _
  rw [Measure.map_map continuous_centeredGapPatch.measurable (continuous_anchor c).measurable,
    Measure.map_map continuous_gapPrimitive.measurable
      (continuous_centeredGapPatch.measurable.comp (continuous_anchor c).measurable)]
  have h : gapPrimitive ∘ (centeredGapPatch ∘ anchor c) = anchor c := by
    funext x r
    simp [gapPrimitive_centeredGapPatch, anchor]
  rw [h]
  rfl

private theorem gap_law_of_primitive (Q : ProbabilityMeasure Path) :
    (Q.map continuous_gapPrimitive.measurable.aemeasurable).map
      continuous_centeredGapPatch.measurable.aemeasurable = Q := by
  apply Subtype.ext
  change Measure.map centeredGapPatch (Measure.map gapPrimitive (Q : Measure Path)) = _
  have h : centeredGapPatch ∘ gapPrimitive = id := by
    funext x
    exact centeredGapPatch_gapPrimitive x
  rw [Measure.map_map continuous_centeredGapPatch.measurable continuous_gapPrimitive.measurable,
    h, Measure.map_id]
  rfl

/-- Weak convergence to a prescribed gap law is equivalent to convergence
of anchored positions to its pinned partial sums. -/
theorem gap_law_iff_anchored (μ : ℝ → ProbabilityMeasure Path) (c : ℝ → ℝ)
    (Q : ProbabilityMeasure Path) :
    Tendsto (fun T => ((μ T).map (continuous_anchor (c T)).measurable.aemeasurable).map
      continuous_centeredGapPatch.measurable.aemeasurable) atTop (𝓝 Q) ↔
    Tendsto (fun T => (μ T).map (continuous_anchor (c T)).measurable.aemeasurable)
      atTop (𝓝 (Q.map continuous_gapPrimitive.measurable.aemeasurable)) := by
  constructor
  · intro h
    simpa only [recover_anchored_law] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_gapPrimitive
  · intro h
    simpa only [gap_law_of_primitive] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_centeredGapPatch

/-- Calibrated balanced prime characters of the absolute ordinates test the
joint law of all signed consecutive gaps, with the original dyadic average
even when the root window moves forward by a negligible fraction. -/
theorem dyadic_gap_law_iff_prime_mellin (k : ℝ → ℕ)
    (hk : Tendsto (fun T => (k T : ℝ) / InfiniteDyadicPrimePath.count T) atTop (𝓝 0))
    (Q : ProbabilityMeasure Path) :
    Tendsto (fun T => UniformLabels.law (InfiniteDyadicPrimePath.count T) (fun j r =>
      MontgomeryPositiveGap.unfoldingScale T *
        (ordinates (Ncount 0 T + k T + j) (r + 1) - ordinates (Ncount 0 T + k T + j) r)))
        atTop (𝓝 Q) ↔
      ∀ d (r : Fin (d + 1) → ℤ) (ξ : EuclideanSpace ℝ (Fin (d + 1))),
        Tendsto (fun T : ℝ => resolvedFourier T (Ncount 0 T) (InfiniteDyadicPrimePath.count T)
          (Fin.cons 0 r) (Fin.cons (-(MontgomeryPositiveGap.unfoldingScale T * ∑ i, ξ i))
            (fun i => MontgomeryPositiveGap.unfoldingScale T * ξ i))) atTop
          (𝓝 (JointMellin.transform
            ((Q.map continuous_gapPrimitive.measurable.aemeasurable : Measure Path).map
              JointMellin.expPath) r (fun i => JointMellin.unitLine (ξ i)))) := by
  rw [moving_root_gap_law_iff (fun T => Ncount 0 T) InfiniteDyadicPrimePath.count k
    MontgomeryPositiveGap.unfoldingScale Q InfiniteDyadicPrimePath.count_atTop hk,
    gap_law_iff_anchored (fun T => law (Ncount 0 T) (InfiniteDyadicPrimePath.count T))
      MontgomeryPositiveGap.unfoldingScale Q]
  exact dyadic_unfolded_iff_prime_mellin _

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.recover_anchored_law'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recover_anchored_law

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.gap_law_iff_anchored'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gap_law_iff_anchored

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.dyadic_gap_law_iff_prime_mellin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_gap_law_iff_prime_mellin

end RiemannResearch.Analysis.ActualOrdinatePath
