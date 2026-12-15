import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.Analysis.DyadicGapRoundingThreshold
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.SinglePrimePathMellin
import RiemannResearch.Analysis.DyadicOrdinateFourierControl
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.ActualOrdinatePrimeTests
import RiemannResearch.Analysis.OrdinateLagPhase
import RiemannResearch.Analysis.ActualOrdinateGapMellin
import RiemannResearch.Analysis.ActualOrdinateMovingRoot
import RiemannResearch.Analysis.ActualOrdinatePathMellin
import RiemannResearch.Analysis.ActualOrdinatePrimePathCriterion
import RiemannResearch.Analysis.ActualCenteredConsecutiveGapPatch
import RiemannResearch.Analysis.JointMellinCharacters
import RiemannResearch.Analysis.UniformLabelLimits
import Mathlib.Tactic.Ring

/-!
# Single-prime tests on the exponentiated gap law

The Compact Orbit criterion can use just a nested sequence of signed
blocks. Its Mellin target now uses the gaps directly. No sine-Palm
evaluation is assumed or asserted.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualOrdinatePath
open ActualInfinitePrimeTorus AriasRodgersHeight MontgomeryPositiveGap
open InfiniteDyadicPrimePath (count count_atTop)

open ThreePrimeFirstGap

/-- Pair arbitrary signed edge tests directly with the gap law. -/
theorem fourier_gap_map (μ : Measure Path) {d : ℕ} (r : Fin d → ℤ) (ξ : Fin d → ℝ) :
    fourier (μ.map centeredGapPatch) r ξ =
      fourier μ (Fin.append r (fun i => r i + 1)) (Fin.append (fun i => -ξ i) ξ) := by
  rw [fourier, integral_map continuous_centeredGapPatch.aemeasurable
    (continuous_cylinder r ξ).aestronglyMeasurable, fourier]
  congr 1
  funext x
  unfold cylinder
  apply congrArg (OrdinateLagPhase.phase 1)
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.append_left, Fin.append_right, centeredGapPatch]
  ring

theorem fourier_dyadic_gap_eq {T : ℝ} (hm : 0 < count T) {d : ℕ}
    (r : Fin d → ℤ) (ξ : Fin d → ℝ) :
    fourier (((law (Ncount 0 T) (count T) : Measure Path).map
      (anchor (unfoldingScale T))).map centeredGapPatch) r ξ = unfoldedEdgeTest T r ξ := by
  rw [fourier_gap_map, ← dyadicFourier_eq, dyadicFourier, displacementFourier_sum hm,
    unfoldedEdgeTest, edgeFourier]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold cylinder
  apply congrArg (OrdinateLagPhase.phase 1)
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.append_left, Fin.append_right, anchor, edgeGap]
  ring

theorem fourier_primitive_eq {d m : ℕ} (μ : Measure Path) (s : ℤ) (hl : s ≤ 0)
    (hu : 0 ≤ s + d) (r : Fin m → ℤ) (hr : ∀ j, s ≤ r j ∧ r j ≤ s + d)
    (ξ : Fin m → ℝ) :
    fourier (μ.map gapPrimitive) r ξ =
      fourier μ (blockEdge s) (positionEdges s r ξ (d := d)) := by
  rw [fourier, integral_map continuous_gapPrimitive.aemeasurable
    (continuous_cylinder r ξ).aestronglyMeasurable, fourier]
  congr 1
  funext g
  unfold cylinder
  apply congrArg (OrdinateLagPhase.phase 1)
  have h := positionEdges_pairing (gapPrimitive g) s hl hu r hr ξ
  have hz : gapPrimitive g 0 = 0 := by simp [gapPrimitive]
  have hg (i : ℤ) : gapPrimitive g (i + 1) - gapPrimitive g i = g i :=
    congrFun (centeredGapPatch_gapPrimitive g) i
  simpa only [hg, hz, sub_zero] using h.symm

/-- Only the nested windows [-n,n] of gaps, one fixed prime, and rational
frequencies are required. The Mellin transform is taken directly on the
exponentiated gaps. No moments or invariance of the target are required. -/
theorem dyadic_gap_iff_edge_mellin (p : Nat.Primes)
    (k : ℝ → ℕ) (hk : Tendsto (fun T => (k T : ℝ) / count T) atTop (𝓝 0))
    (Q : ProbabilityMeasure Path) :
    Tendsto (fun T => UniformLabels.law (count T) (fun j r =>
      unfoldingScale T * (ordinates (Ncount 0 T + k T + j) (r + 1) -
        ordinates (Ncount 0 T + k T + j) r))) atTop (𝓝 Q) ↔
    ∀ n (q : Fin (n + n + 1) → ℚ),
      Tendsto (fun T => edgePrimeTest p T (blockEdge (-(n : ℤ))) (fun i => (q i : ℝ))) atTop
        (𝓝 (JointMellin.transform ((Q : Measure Path).map JointMellin.expPath)
          (blockEdge (-(n : ℤ))) (fun i => JointMellin.unitLine (q i : ℝ)))) := by
  have he (n : ℕ) (v : Fin (n + n + 1) → ℝ) :
      Tendsto (fun T => edgePrimeTest p T (blockEdge (-(n : ℤ))) v -
        unfoldedEdgeTest T (blockEdge (-(n : ℤ))) v) atTop (𝓝 0) := by
    have h := (uniformEdgeRounding_iff p (fun _ => -(n : ℤ)) (fun _ => n + n + 1)
      (Eventually.of_forall fun _ => by dsimp; omega)).mpr
        (Real.tendsto_log_atTop.const_div_atTop ((n + n + 1 : ℕ) : ℝ))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h ε hε] with T ht
    rw [dist_zero_right]
    exact ht v
  simp only [expPath_mellin_eq_fourier]
  constructor
  · intro h n q
    rw [moving_root_gap_law_iff (fun T => Ncount 0 T) count k unfoldingScale Q count_atTop hk,
      path_tendsto_iff_fourier] at h
    have hh := h (n + n) (blockEdge (-(n : ℤ))) (WithLp.toLp 2 (fun i => (q i : ℝ)))
    have hu : Tendsto (fun T => unfoldedEdgeTest T (blockEdge (-(n : ℤ))) (fun i => (q i : ℝ)))
        atTop (𝓝 (fourier (Q : Measure Path) (blockEdge (-(n : ℤ))) (fun i => (q i : ℝ)))) := by
      apply hh.congr'
      filter_upwards [count_atTop.eventually_gt_atTop 0] with T hm
      simp only [ProbabilityMeasure.toMeasure_map, fourier_dyadic_gap_eq hm]
    simpa only [sub_add_cancel, zero_add] using (he n (fun i => (q i : ℝ))).add hu
  · intro h
    rw [dyadic_gap_iff_single_prime_rational_mellin p k hk Q]
    intro d r q
    simp only [ProbabilityMeasure.toMeasure_map, expPath_mellin_eq_fourier]
    let n := ∑ j, (r j).natAbs
    let s := -(n : ℤ)
    have hl : s ≤ 0 := by dsimp [s]; omega
    have hu : 0 ≤ s + ((n + n + 1 : ℕ) : ℤ) := by dsimp [s]; omega
    have hr (j : Fin (d + 1)) : s ≤ r j ∧ r j ≤ s + ((n + n + 1 : ℕ) : ℤ) := by
      have hj : (r j).natAbs ≤ n :=
        Finset.single_le_sum (f := fun i => (r i).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      dsimp [s]
      omega
    let w : Fin (n + n + 1) → ℚ := fun i =>
      ∑ j, q j * ((if blockEdge s i < r j then (1 : ℚ) else 0) -
        (if blockEdge s i < 0 then 1 else 0))
    have hw : (fun i => (w i : ℝ)) = positionEdges s r (fun i => (q i : ℝ)) := by
      funext i
      simp [w, positionEdges, apply_ite Rat.cast]
    rw [fourier_primitive_eq _ s hl hu r hr, ← hw]
    apply (singlePrimeTest_tendsto_iff p r (fun _ i => (q i : ℝ)) _).mpr
    have hg := (h n w).sub (he n (fun i => (w i : ℝ)))
    simp only [sub_sub_cancel, sub_zero] at hg
    apply hg.congr'
    filter_upwards [count_atTop.eventually_gt_atTop 0] with T hm
    rw [hw, unfoldedEdgeTest_positions hm s hl hu r hr]

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.dyadic_gap_iff_edge_mellin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_gap_iff_edge_mellin

end RiemannResearch.Analysis.ActualOrdinatePath
