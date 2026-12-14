import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunSquareWindows
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunIncrementSpectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Pointwise growth of two successive pairs of upward prime jumps

Each center contributes the logarithm of the larger incident upward
jump, floored at zero after taking logs. The two centers are normalized
separately. Outside the common exceptional set, the maximum converges
along the entire progression, with no choice of a time subsequence.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def jumpSize (n : ℕ) : ℝ :=
  max 1 (max (sampled runReading n - sampled runReading (n-1))
    (sampled runReading (n+1) - sampled runReading n))

def jumpLog (n : ℕ) : ℝ := Real.log (jumpSize n) / runCenter n

def pairLog (j k r : ℕ) : ℝ :=
  let v := testValuation j k
  max (jumpLog (runIndex v r)) (jumpLog (runIndex v (r+1)))

theorem jumpLog_nonneg (n : ℕ) : 0 ≤ jumpLog n :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) ((Nat.cast_nonneg n).trans (le_runCenter n))

theorem jumpLog_upper {j v : ℕ} (hv : 0 < v) (hs : 4 + (v+1).factorization 2 = j)
    {b : ℝ} (hb : slopeRate j < b) :
    ∀ᶠ r : ℕ in atTop, jumpLog (runIndex v r) < b := by
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  have hc' := (slopeRate_nonneg j).trans hc.le
  have h := (rise_small_of_rates hv hs hc' (fun _ hz =>
    (rate_le_slopeRate hz).trans_lt hc)).abs
  rw [abs_zero] at h
  have ht := runCenter_tendsto.comp (runIndex_tendsto v)
  filter_upwards [h.eventually_lt_const one_pos, eventually_odd_difference hv,
    ht.eventually (eventually_gt_atTop (0:ℝ)),
    ht.eventually (eventually_gt_atTop (Real.log 2 / (b-c)))] with r hr ho hp hl
  let n := runIndex v r
  change 0 < runCenter n at hp
  change Real.log 2 / (b-c) < runCenter n at hl
  change |Real.exp (-(runCenter n * c)) * riseAt v r| < 1 at hr
  rw [abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _),
    mul_one] at hr
  change |sampled runReading (n+1) - sampled runReading n| < Real.exp (runCenter n * c) at hr
  change |sampled runReading (n+1) - sampled runReading (n-1)| ≤ 1 at ho
  have he := Real.one_le_exp_iff.mpr (mul_nonneg hp.le hc')
  have hu : jumpSize n ≤ 2 * Real.exp (runCenter n * c) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hr
    unfold jumpSize
    exact max_le (by linarith) (max_le (by linarith [(abs_le.mp ho).2]) (by linarith))
  have hpos : 0 < jumpSize n := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hx := Real.log_le_log hpos hu
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hx
  exact (div_lt_iff₀ hp).mpr (by linarith [(div_lt_iff₀ (sub_pos.mpr hcb)).mp hl])

theorem incident_le_exp_of_jumpLog_le {n : ℕ} (hn : 0 < runCenter n) {b : ℝ} (h : jumpLog n ≤ b) :
    sampled runReading n - sampled runReading (n-1) ≤ 1 * Real.exp (runCenter n * b) ∧
    sampled runReading (n+1) - sampled runReading n ≤ 1 * Real.exp (runCenter n * b) := by
  have he := (div_le_iff₀ hn).mp h
  rw [mul_comm b] at he
  have hp : 0 < jumpSize n := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hu : jumpSize n ≤ Real.exp (runCenter n * b) :=
    (Real.log_le_iff_le_exp hp).mp he
  rw [one_mul]
  exact max_le_iff.mp ((le_max_right _ _).trans hu)

/-- The limit is an ordinary limit for every fixed progression at any
nonexceptional slope. No uniformity of convergence in k is asserted. -/
theorem pairLog_tendsto {j : ℕ} (hj : 4 ≤ j) (hm : ¬ pairMiss j) (k : ℕ) :
    Tendsto (pairLog j k) atTop (𝓝 (slopeRate j)) := by
  let v := testValuation j k
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases h₀ : 0 ≤ b
    · by_contra hn
      have hw : expRiseWindows v 2 b := by
        refine ⟨1,one_pos,?_⟩
        intro A
        obtain ⟨N,hN⟩ := eventually_atTop.mp
          ((runCenter_tendsto.comp (runIndex_tendsto v)).eventually (eventually_gt_atTop (0:ℝ)))
        obtain ⟨a,ha,hl⟩ : ∃ a : ℕ, A+N ≤ a ∧ pairLog j k a ≤ b := by
          by_contra! h
          apply hn
          filter_upwards [eventually_ge_atTop (A+N)] with a ha using h a ha
        refine ⟨a,by omega,?_⟩
        intro i hi
        apply incident_le_exp_of_jumpLog_le (hN (a+i) (by omega))
        rcases max_le_iff.mp hl with ⟨hl₀,hl₁⟩
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact hl₀
        · exact hl₁
      exact hb.not_ge (slopeRate_le h₀ ((pairPass_exact hj hm k h₀).mp hw))
    · exact Eventually.of_forall fun r =>
        (lt_of_not_ge h₀).trans_le ((jumpLog_nonneg _).trans (le_max_left _ _))
  · intro b hb
    obtain ⟨N,hN⟩ := eventually_atTop.mp (jumpLog_upper hv hs hb)
    filter_upwards [eventually_ge_atTop N] with r hr
    exact max_lt (hN r hr) (hN (r+1) (by omega))

#print axioms pairLog_tendsto
end RiemannResearch.Analysis.PrimeRuns
