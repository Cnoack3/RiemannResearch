/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.CriticalPrimeGapEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed

/-! # Relative compactness for genuine blocks of unfolded gaps

Source: growing three-prime orders in the Compact Orbit program.
The sum of each block equals its forward spacing. Its Euclidean norm
is smaller. This yields tightness with no local zero-density input.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate MontgomeryPositiveGap

/-- Telescoping includes the last gap of the block and counts repeated ordinates. -/
theorem unfolded_block_sum (T : ℝ) (j d : ℕ) :
    (∑ r : Fin d, unfoldingScale T * cutoffGap T (j + r.val)) =
    unfoldingScale T * (cutoffOrdinate T (j + d) - cutoffOrdinate T j) := by
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => cutoffGap T (j + i))]
  congr 1
  simpa only [cutoffGap, Nat.add_assoc, Nat.add_zero] using
    Finset.sum_range_sub (fun i => cutoffOrdinate T (j + i)) d

theorem unfolded_block_norm_le {T : ℝ} (ht : 1 ≤ T) (j d : ℕ) :
    ‖(WithLp.toLp 2 (fun r : Fin d => unfoldingScale T * cutoffGap T (j + r.val)) :
      EuclideanSpace ℝ (Fin d))‖ ≤
    unfoldingScale T * (cutoffOrdinate T (j + d) - cutoffOrdinate T j) := by
  rw [← unfolded_block_sum, EuclideanSpace.norm_eq]
  let x := fun r : Fin d => unfoldingScale T * cutoffGap T (j + r.val)
  have hx (r : Fin d) : 0 ≤ x r :=
    mul_nonneg (div_nonneg (Real.log_nonneg ht) (by positivity)) (cutoffGap_nonneg T _)
  change Real.sqrt (∑ r : Fin d, ‖x r‖ ^ 2) ≤ ∑ r : Fin d, x r
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg (fun i _ => hx i), ?_⟩
  rw [sq (∑ r : Fin d, x r), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Real.norm_eq_abs, sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun r _ => hx r)
    (Finset.mem_univ i)) (hx i)

/-- Finite tail comparison for the actual probability law of the gap vector. -/
theorem unfoldedBlockLaw_tail {T : ℝ} (ht : 1 ≤ T) {d : ℕ} (hn : 0 < Ncount 0 T - d)
    (R : ℝ) :
    (unfoldedBlockLaw T d : Measure (EuclideanSpace ℝ (Fin d))).real {x | R < ‖x‖} ≤
      (forwardSpacingTailCount T d R : ℝ) / ((Ncount 0 T - d : ℕ) : ℝ) := by
  classical
  let S := {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖}
  have hs : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  rw [← integral_indicator_one hs, unfoldedBlockLaw, integral_rankLaw hn,
    smul_eq_mul, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let P := fun j : ℕ => R < unfoldingScale T * (cutoffOrdinate T (j + d) - cutoffOrdinate T j)
  have he : (forwardSpacingTailCount T d R : ℝ) =
      ∑ j ∈ Finset.range (Ncount 0 T - d), if P j then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [forwardSpacingTailCount, P]
  rw [he]
  apply Finset.sum_le_sum
  intro j _
  rw [Set.indicator_apply]
  split_ifs with h h' h'
  · exact le_rfl
  · exact (h' (lt_of_lt_of_le h (unfolded_block_norm_le ht j d))).elim
  · exact zero_le_one
  · exact le_rfl

theorem validFraction_fixed_limit (d : ℕ) :
    Tendsto (fun T => validFraction T d) atTop (𝓝 1) :=
  validFraction_tendsto (fun _ => d) (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)

/-- All fixed block lengths, along arbitrary escaping height sequences. -/
theorem unfoldedBlockLaw_tight (d : ℕ) (T : ℕ → ℝ) (ht : Tendsto T atTop atTop) :
    IsTightMeasureSet (Set.range (fun n =>
      (unfoldedBlockLaw (T n) d : Measure (EuclideanSpace ℝ (Fin d))))) := by
  apply isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt
  have hc : Tendsto (fun R : ℝ => ((d : ℝ) + 1) / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim := ENNReal.tendsto_ofReal hc
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => bot_le)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hr
  have hf := eventually_forwardSpacingTailFraction_lt d hr
    (div_lt_div_of_pos_right (show (d : ℝ) < d + 1 by linarith) hr)
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [ht.eventually hf, ht.eventually (eventually_ge_atTop 1),
    ht.eventually (valid_eventually (fun _ => d) (validFraction_fixed_limit d))] with n h1 h2 h3
  have hlt := (unfoldedBlockLaw_tail h2 h3 R).trans h1.le
  have h := ENNReal.ofReal_le_ofReal hlt
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  exact h

/-- Extraction happens once for the whole probability measure. -/
theorem unfoldedBlockLaw_subseq (d : ℕ) (T : ℕ → ℝ) (ht : Tendsto T atTop atTop) :
    ∃ μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => unfoldedBlockLaw (T (φ n)) d) atTop (𝓝 μ) := by
  let u := fun n => unfoldedBlockLaw (T n) d
  have hc : IsCompact (closure (Set.range u)) :=
    isCompact_closure_of_isTightMeasureSet (by
      simpa [u, Set.range] using unfoldedBlockLaw_tight d T ht)
  obtain ⟨μ, -, φ, hφ, h⟩ := hc.tendsto_subseq (x := u) (fun n =>
    subset_closure (Set.mem_range_self n))
  exact ⟨μ, φ, hφ, h⟩

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.unfoldedBlockLaw_tail'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unfoldedBlockLaw_tail

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.unfoldedBlockLaw_subseq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unfoldedBlockLaw_subseq

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
