import RiemannResearch.Analysis.RunRiseLogarithmic
import RiemannResearch.Analysis.RunRiseRadius
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSpectrum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# Ordered convergence at arbitrary boundary points
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, Section 3.
Use convergence of ordered partial sums, allowing a separate phase for
each progression. The zero-loss bound through slope 202 is also recorded.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

def CircleSuccess (v : ℕ) (b : ℝ) : Prop :=
  ∃ z w : ℂ, ‖z‖ = 1 ∧ Tendsto
    (fun n : ℕ => ∑ r ∈ Finset.range n, riseCoeff v b r * z ^ r) atTop (𝓝 w)

theorem CircleSuccess.term_test {v : ℕ} {b : ℝ} (h : CircleSuccess v b) :
    Tendsto (riseCoeff v b) atTop (𝓝 0) := by
  obtain ⟨z,w,hz,ht⟩ := h
  have hs := ((ht.comp (tendsto_add_atTop_nat 1)).sub ht).norm
  rw [sub_self,norm_zero] at hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply hs.congr'
  filter_upwards with n
  simp only [Function.comp_apply,Finset.sum_range_succ,add_sub_cancel_left,
    norm_mul,norm_pow,hz,one_pow,mul_one]

theorem circleSuccess_of_radius {v : ℕ} {b : ℝ} (h : 1 < riseRadius v b) :
    CircleSuccess v b := by
  refine ⟨1,∑' r, riseCoeff v b r,norm_one,?_⟩
  simpa only [one_pow,mul_one] using (rise_summable_of_radius h).hasSum.tendsto_sum_nat

theorem log_circle_iff_rates {j : ℕ} (hj : 5 ≤ j) {b : ℝ} (hb : 0 < b) :
    (∀ v ∈ logTests j, CircleSuccess v b) ↔ ∀ z ∈ modes j, rate j z < b := by
  constructor
  · exact fun h => (log_term_iff_rates hj hb).mp fun v hv => (h v hv).term_test
  · intro hr v hv
    exact circleSuccess_of_radius ((log_radii_iff_sparse hj hb).mpr
      ((sparse_rises_iff_rates (by omega : 4 ≤ j) hb.le).mpr hr) v hv)

theorem log_circle_iff_RH :
    (∃ᶠ j : ℕ in atTop, ∀ v ∈ logTests j, CircleSuccess v (1 / (j : ℝ))) ↔
      RiemannHypothesis := by
  rw [← sparse_rises_iff_RH]
  apply frequently_congr
  filter_upwards [eventually_ge_atTop 5] with j hj
  have hp : 0 < j := by omega
  rw [log_circle_iff_rates hj (by positivity),
    sparse_rises_iff_rates (by omega : 4 ≤ j) (by positivity)]

theorem rise_radius_through_202 {j v : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) (hu : j ≤ 202) (b : ℝ) :
    ENNReal.ofReal (Real.exp (stride v * b)) ≤ riseRadius v b := by
  have h : (j:ℝ) ≤ 202 := by exact_mod_cast hu
  have ht := prime_rise_small hv hj (b := 0) le_rfl (by linarith only [h])
  have hr := rise_radius_lower (b := b) ht
  rw [sub_zero] at hr
  exact hr

#print axioms log_circle_iff_RH
#print axioms rise_radius_through_202
end RiemannResearch.Analysis.PrimeRuns
