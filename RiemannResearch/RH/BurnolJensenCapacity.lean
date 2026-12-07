import RiemannResearch.RH.BurnolRadialJensen
import RiemannResearch.RH.BurnolTraceCapacity

/-!
# Finite legal capacities bound every radial Jensen mean

The exact difference from the finite-stage logarithmic capacity consists of
the radial remainder and the finite-stage logarithmic ratio. The existing
conductor-241 covariance certificate gives a rational allowance valid at
every strict radius.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Burnol
open DiagonalDPP RiemannResearch.RH.Pareto.PrimePowerSchur

/-- Exact difference between one finite capacity and one finite circle. -/
theorem neg_half_log_stage_sub_jensenMean (K : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    -(Real.log (normalizedLegalTailMeanCapacity K)) / 2 - jensenMean r =
      Real.log (productSq / normalizedLegalTailMeanCapacity K) / 2 +
        ∑' ρ : RightZero, (Zeta23.zeroMult ρ : ℝ) *
          min (Real.log (1 / factor ρ)) (Real.log (1 / r)) := by
  rw [← logarithmicZeroSum_sub_jensenMean hr hr1,
    Real.log_div productSq_pos.ne' (stage_capacity_pos K).ne',
    productSq_eq_exp_neg_two_logarithmicZeroSum, Real.log_exp]
  ring

/-- Every individual finite legal capacity is a uniform bound on the
signed radial means. -/
theorem jensenMean_bounds_of_stage (K : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    0 ≤ jensenMean r ∧ jensenMean r ≤ -(Real.log (normalizedLegalTailMeanCapacity K)) / 2 := by
  constructor
  · rw [jensenMean_eq_tsum_radialCharge hr hr1]
    exact tsum_nonneg (radialCharge_nonneg _)
  have hrem : 0 ≤ ∑' ρ : RightZero, (Zeta23.zeroMult ρ : ℝ) *
      min (Real.log (1 / factor ρ)) (Real.log (1 / r)) := by
    apply tsum_nonneg
    intro ρ
    have hp := factor_pos (rightZero_ne_zero ρ) (rightZero_ne_one ρ)
    have hf : factor ρ ≤ 1 := by
      simpa only [norm_diskCoordinate] using (rightZero_disk_norm ρ).2.le
    exact mul_nonneg (Nat.cast_nonneg _) (le_min (Real.log_nonneg ((one_le_div hp).mpr hf))
      (Real.log_nonneg ((one_le_div hr).mpr hr1.le)))
  linarith only [neg_half_log_stage_sub_jensenMean K hr hr1, stage_log_ratio_nonneg K, hrem]

/-- The rational allowance 1.004417 holds at every strict circle and uses
only the finite conductor-241 certificate and the projection identity. -/
theorem jensenMean_lt_conductor241_allowance {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    jensenMean r < Real.log (1004417 / 1000000 : ℝ) := by
  let u : ℝ := 1004417 / 1000000
  have hu : 0 < u := by norm_num [u]
  have he : 0 < 1 - conductor241Error := by norm_num [conductor241Error]
  have hc : 1 < (1 - conductor241Error) * u ^ 2 := by norm_num [conductor241Error, u]
  have hlog := Real.log_pos hc
  rw [Real.log_mul he.ne' (pow_ne_zero _ hu.ne'), Real.log_pow] at hlog
  have hstage := Real.log_le_log he (stage_capacity_lower_241 0)
  change jensenMean r < Real.log u
  norm_num at hlog
  linarith only [(jensenMean_bounds_of_stage 0 hr hr1).2, hstage, hlog]

/-- The agenda's allowance 1+1/n is met at every strict radius for each
positive n through 226, including its specified dyadic radius. -/
theorem jensenMean_lt_one_add_inv_through_226 {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {n : ℕ} (hn : 0 < n) (h226 : n ≤ 226) :
    jensenMean r < Real.log (1 + 1 / (n : ℝ)) := by
  have hinv : (1 : ℝ) / 226 ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (by exact_mod_cast h226)
  apply (jensenMean_lt_conductor241_allowance hr hr1).trans_le
  apply Real.log_le_log (by norm_num)
  linarith only [hinv]

#print axioms neg_half_log_stage_sub_jensenMean
/--
info: 'RiemannResearch.RH.Burnol.jensenMean_lt_conductor241_allowance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jensenMean_lt_conductor241_allowance
end RiemannResearch.RH.Burnol
