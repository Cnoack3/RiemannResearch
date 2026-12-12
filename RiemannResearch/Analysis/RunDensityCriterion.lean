import RiemannResearch.Analysis.RunPrimeCriterion
import RiemannResearch.Analysis.RunUniformDensity

/-!
# Uniform density and the square correction

At any fixed tolerance the large deviations from the square correction
are uniformly negligible on long intervals under RH. In the other
direction even a single one-sided sign test suffices. No uniform contour
asymptotic over all slopes is needed.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

theorem prime_fixed_limit (hr : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j) :
    Tendsto (runReading j) atTop (𝓝 (1/2)) := by
  have hz := runTrace_small hj (maximalDisplacement_eq_zero_iff_RH.mpr hr).le
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at hz
  have ht := (prime_comparison j hj).add hz
  simpa only [Pi.add_def, sub_add_cancel, add_zero] using ht

/-- Under RH the prime deficit concentrates at the square correction,
uniformly over the starting index. -/
theorem uniform_concentration_iff_RH :
    (∀ δ : ℝ, 0 < δ → UniformNegligible
      (fun n => δ ≤ |sampled runReading n - 1/2|)) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (longRuns_nonneg_iff_RH prime_comparison).mp
    intro L
    obtain ⟨a,ha⟩ := (h (1/2) (by norm_num)).longRuns L
    refine ⟨a,fun n hl hu => ?_⟩
    have h' := (abs_lt.mp (lt_of_not_ge (ha n hl hu))).1
    linarith only [h']
  · intro hr δ hδ
    apply uniform_of_fixed (p := fun j t => δ ≤ |runReading j t - 1/2|)
    intro j hj
    filter_upwards [(Metric.tendsto_nhds.mp (prime_fixed_limit hr hj)) δ hδ] with t ht
    exact not_le.mpr (by simpa only [Real.dist_eq] using ht)

theorem uniform_overshoots_iff_RH :
    UniformNegligible (fun n => sampled runMain n < sampled runPrimeSum n) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    exact prime_runs_iff_RH.mp (by simpa only [not_lt] using h.longRuns)
  · intro hr
    apply uniform_of_fixed (p := fun j t => runMain j t < runPrimeSum j t)
    intro j hj
    filter_upwards [(prime_fixed_limit hr hj).eventually_const_lt
      (by norm_num : (0:ℝ) < 1/2)] with t ht
    exact not_lt.mpr ((runReading_nonneg_iff j t).mp ht.le)

/-- An arbitrarily small fraction on selected long intervals already
forces a small fraction on *every* sufficiently long interval. -/
theorem uniform_iff_sparse :
    UniformNegligible (fun n => sampled runMain n < sampled runPrimeSum n) ↔
      SparseIntervals (fun n => sampled runMain n < sampled runPrimeSum n) :=
  uniform_overshoots_iff_RH.trans sparse_overshoots_iff_RH.symm

#print axioms prime_fixed_limit
#print axioms uniform_concentration_iff_RH
#print axioms uniform_overshoots_iff_RH
#print axioms uniform_iff_sparse

end RiemannResearch.Analysis.PrimeRuns
