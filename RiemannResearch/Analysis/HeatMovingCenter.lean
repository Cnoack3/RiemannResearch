import RiemannResearch.Analysis.HeatMovingContour
import RiemannResearch.Analysis.RunMovingBoundary
import RiemannResearch.Analysis.RunMovingContour
import RiemannResearch.Analysis.RunGaussianTrace
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunSquare
import RiemannResearch.Analysis.RunOddLimit
import RiemannResearch.Analysis.HeatDeterminantRate
import RiemannResearch.Analysis.HeatDeterminantComparison
import RiemannResearch.Analysis.HeatPrimeInversion
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.TwoScalePrimeSign
import RiemannResearch.Analysis.GaussianPrimePowerTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform half correction and the arithmetic determinant equivalence

Source: HeatPrimeTest.md §3 and the doubled-slope identity in RunSquare.
Apply the full contour at center h/2 and slope 2j. Bounding the resulting
trace by the fixed Gaussian weight leaves exp(−3(h/j)/64) to spare.
The forward implication from the signs already follows at the rate
level in HeatMovingContour, independently of this refinement.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

/-- Absolute bound for the damped normalized pole deficit. -/
theorem damped_full_deficit {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : (j : ℝ) ≤ h) :
    |Real.exp (-(h * (1 / 2))) * runContourError j h (fullRunTrace j h) +
      Real.exp (-(h * (1 / 2))) * fullRunTrace j h| ≤ heatLeftCost + gaussianZeroCost := by
  have hp : 0 ≤ h := (Nat.cast_nonneg j).trans hh
  have hl := (runLeft_bound hj hh).trans (mul_le_of_le_one_right heatLeftCost_nonneg
    (Real.exp_le_one_iff.mpr (by linarith)))
  rw [runContourError_full hj hh]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (by linarith))).trans hl
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (fullRunTrace_bound hj hh) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add, show -(h * (1 / 2)) + 1 / 2 * h = 0 by ring,
      Real.exp_zero, mul_one]

/-- All even powers together, with no independent prime number theorem. -/
theorem runSquareError_uniform_bound {j : ℕ} (hj : 4 ≤ j) {h : ℝ}
    (hh : ((2 * j : ℕ) : ℝ) ≤ h / 2) :
    |runSquareError j h| ≤ Real.exp (-(3 * (h / j) / 64)) / 2 *
      (heatLeftCost + gaussianZeroCost) := by
  rw [runSquareError_identity hj h (fullRunTrace (2 * j) (h / 2)), abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < Real.exp (-(3 * (h / j) / 64)) / 2)]
  exact mul_le_mul_of_nonneg_left (damped_full_deficit (by omega) hh) (by positivity)

theorem runSquareError_vanishes {ι : Type*} {l : Filter ι} {j : ι → ℕ} {h : ι → ℝ}
    (hj : ∀ᶠ i in l, 4 ≤ j i) (hw : Tendsto (fun i => h i / (j i : ℝ)) l atTop) :
    Tendsto (fun i => runSquareError (j i) (h i)) l (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((hw.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_div_const
      (by norm_num : (0 : ℝ) < 64))
  have ht := (he.div_const 2).mul_const (heatLeftCost + gaussianZeroCost)
  simp only [zero_div, zero_mul, Function.comp_def] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hj, hw.eventually_ge_atTop 4] with i hi hv
  have hp : 0 < (j i : ℝ) := by exact_mod_cast (show 0 < j i by omega)
  have hh : ((2 * j i : ℕ) : ℝ) ≤ h i / 2 := by
    push_cast
    linarith only [(le_div_iff₀ hp).mp hv]
  rw [Real.norm_eq_abs]
  exact runSquareError_uniform_bound hi hh

end RiemannResearch.Analysis.PrimeRuns

namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open PrimeRuns

theorem primeReading_eq_run {k : ℕ} (hk : 0 < k) (m : ℕ) :
    primeReading k m = runReading (k ^ 2) ((m : ℝ) * (k : ℝ) ^ 4) := by
  unfold runReading runMain runPrimeSum
  rw [block_width hk]
  dsimp only [primeReading, heatPrimes, heatWeight]
  simp only [← mul_div_assoc, ← Finset.sum_div]

/-- The center is allowed to vary arbitrarily with the positive power. -/
theorem centered_primeReading_limit {ι : Type*} {l : Filter ι} {k m : ι → ℕ}
    (hk : Tendsto k l atTop) (hm : ∀ᶠ i in l, 0 < m i) :
    Tendsto (fun i => primeReading (k i) (m i) - 2 * trace (k i) (m i) - 1 / 2)
      l (𝓝 0) := by
  let j := fun i => k i ^ 2
  let h := fun i => (m i : ℝ) * (k i : ℝ) ^ 4
  have hk₀ := hk.eventually_gt_atTop 0
  have hj : ∀ᶠ i in l, 4 ≤ j i := by
    filter_upwards [hk.eventually_ge_atTop 2] with i hi
    unfold j
    nlinarith
  have hh : ∀ᶠ i in l, 0 < h i := by
    filter_upwards [hk₀, hm] with i hi hv
    unfold h
    positivity
  have ht : Tendsto (fun i => (k i : ℝ) ^ 2) l atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hk)
  have hw : Tendsto (fun i => h i / (j i : ℝ)) l atTop := by
    refine tendsto_atTop_mono' l ?_ ht
    filter_upwards [hk₀, hm] with i hi hv
    dsimp only [j, h]
    rw [block_width hi]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hv : (1 : ℝ) ≤ m i)
  have hn : Tendsto h l atTop := by
    refine tendsto_atTop_mono' l ?_ ht
    filter_upwards [hk₀, hm] with i hi hv
    simpa only [Nat.cast_pow] using slope_le_center hi hv
  have hc : Tendsto (fun i => runContourError (j i) (h i) (2 * trace (k i) (m i)))
      l (𝓝 0) := by
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))).const_mul
        (gaussianZeroCost + heatLeftCost)
    simp only [mul_zero, Function.comp_def] at he
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hk₀, hm] with i hi hv
    dsimp only [j, h]
    rw [Real.norm_eq_abs, ← contourResidual_eq_run hi]
    simpa only [heatScale, neg_mul, h] using contourResidual_exponential hi hv
  have hp := runReading_reduction hj hh hw hc
    (runSquareError_vanishes hj hw) (runPowerError_vanishes hj hh hw)
  refine hp.congr' ?_
  filter_upwards [hk₀] with i hi
  rw [primeReading_eq_run hi]
  dsimp only [h, j]
  ring

/-- Uniform o(1), including powers beyond the determinant block. -/
theorem centered_primeReading_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m →
      |primeReading k m - 2 * trace k m - 1 / 2| ≤ ε := by
  let l : Filter (ℕ × ℕ) := Filter.comap Prod.fst atTop ⊓ 𝓟 {p | 0 < p.2}
  have hk : Tendsto (fun p : ℕ × ℕ => p.1) l atTop :=
    tendsto_comap.mono_left inf_le_left
  have hm : ∀ᶠ p in l, 0 < p.2 := by
    exact (show ∀ᶠ p : ℕ × ℕ in 𝓟 {p | 0 < p.2}, 0 < p.2 from
      eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right
  have he := (centered_primeReading_limit (m := Prod.snd) hk hm).abs
  rw [abs_zero] at he
  have hu := eventually_inf_principal.mp (he.eventually_le_const hε)
  obtain ⟨s, hs, hu'⟩ := hu
  filter_upwards [hs] with k h m hv
  exact @hu' (k, m) h hv

theorem prime_squareComparison : SquareComparison primeReading := by
  filter_upwards [centered_primeReading_uniform (by norm_num : (0 : ℝ) < 1 / 16)] with k h m hm _
  exact h m hm

theorem prime_uniformComparison : UniformComparison := by
  filter_upwards [prime_squareComparison] with k h m hm hu
  have hk : k ^ 2 ≤ k ^ 4 := by
    by_cases hz : k = 0
    · simp [hz]
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (by decide)
  obtain ⟨hl, hr⟩ := abs_le.mp (h m hm (by omega))
  rw [residual, abs_le]
  constructor <;> linarith only [hl, hr]

theorem logPrimeSign_iff_RH {c : ℝ} (hc : 10 / Real.pi < c) :
    LogPrimeSign c ↔ RiemannHypothesis := by
  apply log_prime_sign_iff_of_centered hc
  filter_upwards [centered_primeReading_uniform (by norm_num : (0 : ℝ) < 1 / 16)] with k h r hr _
  exact h r hr

theorem logPrimeSign_four_iff_RH : LogPrimeSign 4 ↔ RiemannHypothesis :=
  ⟨rh_of_logPrimeSign_four, (logPrimeSign_iff_RH logHorizon_four).mpr⟩

#print axioms centered_primeReading_uniform
#print axioms prime_squareComparison
#print axioms prime_uniformComparison
#print axioms logPrimeSign_four_iff_RH

end RiemannResearch.Analysis.GaussianPrimePowerTest
