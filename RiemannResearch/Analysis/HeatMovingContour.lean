import RiemannResearch.Analysis.RunMovingContour
import RiemannResearch.Analysis.RunMovingBoundary
import RiemannResearch.Analysis.RunGaussianTrace
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.HeatPrimeInversion
import RiemannResearch.Analysis.HeatDeterminantComparison
import RiemannResearch.Analysis.HeatDeterminantRate
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform contour comparison for the prescribed Gaussian block

Source: HeatPrimeTest.md §3 and the user-provided tail estimate. The
signed remainder is the discarded trace minus the upward left integral
after normalization. Its bound is independent of the upper power. The
rate comparison and the implication from the arithmetic sign therefore
need no limiting evaluation of the prime-square contribution.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open PrimeRuns ActualZeroOrdinate PrimePhasePassage.SharedArray

theorem block_width {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (m : ℝ) * (k : ℝ) ^ 4 / ((k ^ 2 : ℕ) : ℝ) = (m : ℝ) * (k : ℝ) ^ 2 := by
  push_cast
  field_simp

theorem slope_le_center {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ((k ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) * (k : ℝ) ^ 4 := by
  have hp : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right hk (by decide)
  exact (show ((k ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 4 by exact_mod_cast hp).trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm : (1 : ℝ) ≤ m))

/-- The cut is inclusive. Only ordinates strictly above 2k are discarded. -/
theorem heatPair_sum_eq_trace {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (∑ z ∈ cutoff (2 * (k : ℝ)), heatPair (k ^ 2) ((m : ℝ) * (k : ℝ) ^ 4) z) =
      2 * trace k m := by
  rw [trace, ← realSum_eq_copies (2 * (k : ℝ)) (fun z => (heatAtom k z ^ m).re),
    realSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  apply mul_left_cancel₀ (runScale_pos (k ^ 2) ((m : ℝ) * (k : ℝ) ^ 4)).ne'
  rw [heatPair_residue, runScale, block_width hk, heatTransform_at_atom,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem contourResidual_eq_run {k : ℕ} (hk : 0 < k) (m : ℕ) :
    contourResidual k m =
      runContourError (k ^ 2) ((m : ℝ) * (k : ℝ) ^ 4) (2 * trace k m) := by
  unfold runContourError runMain runScale
  rw [block_width hk]
  rfl

/-- The exact equality retains the negative sign of the left vertical. -/
theorem contourResidual_identity {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    let n := (m : ℝ) * (k : ℝ) ^ 4
    contourResidual k m = discardedTrace k n - runLeft (k ^ 2) n / runScale (k ^ 2) n := by
  have hh := slope_le_center hk hm
  have he := runContourError_full (by positivity) hh
  rw [fullRunTrace_split hk hh, heatPair_sum_eq_trace hk, runContourError] at he
  rw [contourResidual_eq_run hk, runContourError]
  dsimp only
  linarith only [he]

/-- Two absolute constants and no upper restriction on m. -/
theorem contourResidual_bound {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    |contourResidual k m| ≤ gaussianZeroCost * heatScale (-(1 / 4)) k m +
      heatLeftCost * heatScale (-1) k m := by
  have hh := slope_le_center hk hm
  rw [contourResidual_identity hk hm]
  simp only [heatScale, neg_one_mul]
  exact (abs_sub _ _).trans (add_le_add (discardedTrace_bound hk hh)
    (runLeft_bound (by positivity) hh))

theorem contourResidual_exponential {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    |contourResidual k m| ≤ (gaussianZeroCost + heatLeftCost) * heatScale (-(1 / 4)) k m := by
  rw [add_mul]
  exact (contourResidual_bound hk hm).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (heatScale_mono (by norm_num) k m) heatLeftCost_nonneg))

theorem contourRate_all (M : ℕ → ℕ) : ContourRate M := by
  intro b hb
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    eventually_absorb_scale (show -(1 / 4 : ℝ) < b by linarith)
      (gaussianZeroCost + heatLeftCost)] with k hk he m hm _
  exact (contourResidual_exponential hk hm).trans (he m hm)

theorem primeRate_all (M : ℕ → ℕ) : RateComparison primeReading M :=
  (prime_rate_iff_contour M).mpr (contourRate_all M)

theorem prime_determinantGrowth_tendsto {c : ℝ} (hc : 10 / Real.pi < c) :
    Tendsto (determinantGrowth primeReading (logHorizon c)) atTop (𝓝 maximalDisplacement) :=
  determinantGrowth_tendsto ((logHorizon_bounds hc).mono fun _ h => h.1) (primeRate_all _)

/-- Even subexponential slack is equivalent to RH, with no transfer hypothesis. -/
theorem cofinal_prime_defect_iff_RH {c : ℝ} (hc : 10 / Real.pi < c) :
    (∀ b : ℝ, 0 < b → ∃ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ logHorizon c k →
      primeReading k m ^ 2 - primeReading k (2 * m) ≤ heatScale b k (2 * m)) ↔
        RiemannHypothesis :=
  cofinal_log_prime_bound_iff hc (primeRate_all _)

/-- Only the simultaneous arithmetic signs on cofinal blocks remain. -/
theorem rh_of_logPrimeSign_four (hs : LogPrimeSign 4) : RiemannHypothesis :=
  rh_of_contour_rate_and_sign (contourRate_all _) hs

#print axioms contourResidual_identity
#print axioms contourResidual_exponential
#print axioms contourRate_all
#print axioms prime_determinantGrowth_tendsto
#print axioms cofinal_prime_defect_iff_RH
#print axioms rh_of_logPrimeSign_four

end RiemannResearch.Analysis.GaussianPrimePowerTest
