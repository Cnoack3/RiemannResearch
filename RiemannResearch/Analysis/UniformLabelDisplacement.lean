import RiemannResearch.Analysis.UniformLabelLimits
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Displacing a uniform block of occurrence labels

The endpoint identity holds even for disjoint blocks. A displacement negligible
compared with the block length preserves every weak limit, with no regularity
in the label and no independence between coordinates of an observation.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction

namespace RiemannResearch.Analysis.UniformLabels

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The signed change of a bounded continuous test is exactly the incoming
boundary sum less the outgoing boundary sum, divided by the block size. -/
theorem shift_integral_sub {M : ℕ} (hM : 0 < M) (x : ℕ → E) (r : ℕ) (f : E →ᵇ ℝ) :
    (∫ z, f z ∂law M (fun j => x (j + r))) - (∫ z, f z ∂law M x) =
      (∑ j ∈ Finset.range r, (f (x (M + j)) - f (x j))) / (M : ℝ) := by
  rw [integral_law _ hM _ _ f.continuous.measurable,
    integral_law _ hM _ _ f.continuous.measurable, ← sub_div, ← Finset.sum_sub_distrib,
    OrdinateLagPhase.lag_gap_sum_identity (fun j => f (x j)) M r]

theorem shift_integral_bound {M : ℕ} (hM : 0 < M) (x : ℕ → E) (r : ℕ) (f : E →ᵇ ℝ) :
    ‖(∫ z, f z ∂law M (fun j => x (j + r))) - (∫ z, f z ∂law M x)‖ ≤
      (r : ℝ) / M * (2 * ‖f‖) := by
  rw [shift_integral_sub hM, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _),
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ j ∈ Finset.range r, ‖f (x (M + j)) - f (x j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range r, 2 * ‖f‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
    _ = _ := by simp

/-- Moving the first label by a sublinear number of places preserves and
reflects weak convergence, even for observations varying with the cutoff. -/
theorem moving_shift_iff {I : Type*} {l : Filter I} {M : I → ℕ}
    (x : I → ℕ → E) (r : I → ℕ) {Q : ProbabilityMeasure E}
    (hm : ∀ᶠ i in l, 0 < M i)
    (hr : Tendsto (fun i => (r i : ℝ) / M i) l (𝓝 0)) :
    Tendsto (fun i => law (M i) (fun j => x i (j + r i))) l (𝓝 Q) ↔
      Tendsto (fun i => law (M i) (x i)) l (𝓝 Q) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ,
    ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ]
  apply forall_congr'
  intro f
  have hd : Tendsto (fun i => (∫ z, f z ∂law (M i) (fun j => x i (j + r i))) -
      ∫ z, f z ∂law (M i) (x i)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [zero_mul] using hr.mul_const (2 * ‖f‖))
    filter_upwards [hm] with i hi
    exact shift_integral_bound hi (x i) (r i) f
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub hd
  · intro h
    simpa only [sub_add_cancel, zero_add] using hd.add h

/--
info: 'RiemannResearch.Analysis.UniformLabels.shift_integral_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shift_integral_sub

/--
info: 'RiemannResearch.Analysis.UniformLabels.shift_integral_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shift_integral_bound

/--
info: 'RiemannResearch.Analysis.UniformLabels.moving_shift_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_shift_iff

end RiemannResearch.Analysis.UniformLabels
