import RiemannResearch.Analysis.RunOddRotation
import RiemannResearch.Analysis.RunObservationDensity
import RiemannResearch.Analysis.RunUniformDensity
import RiemannResearch.Analysis.RunSingleLog
import RiemannResearch.Analysis.RunSingleMass
import RiemannResearch.Analysis.RunGapLog
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunIncrementSpectrum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Density of individual subcritical prime jumps

Source: user-provided argument. The rotation is sampled in progression
positions r. Its normalized step is stride v * freq j z / π. Neither
irrationality nor a uniform rate of phase distribution is assumed.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns

theorem small_jump_shrinking {j v : ℕ} (hv : 0 < v)
    (hs : 4 + (v + 1).factorization 2 = j) {z : ℂ} (hz : FirstLeader j z)
    (hu : ∀ {w}, w ∈ modes j → rate j w = rate j z → w = z)
    {u : ℝ} (h₀ : 0 ≤ u) (hp : u < rate j z) :
    ShrinkingPhase (stride v * freq j z) (fun r => jumpLog (runIndex v r) ≤ u) := by
  obtain ⟨c,hc,he⟩ := small_jump_phase hv hs hz hu h₀ hp
  intro ε hε
  filter_upwards [he, odd_index_le_exp hc, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((1/4 : ℝ) / ε))] with r hr hs' ht
  intro h
  by_contra! hbad
  have hle : (r : ℝ) ≤ Real.exp (c * (2 * (r : ℝ) + 1)) := by
    have ha : (r : ℝ) ≤ 2 * (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    exact ha.trans (hs'.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha hc.le)))
  have hl := (div_lt_iff₀ hε).mp ht
  rw [mul_comm] at hl
  exact (hr h).not_ge (hl.le.trans (mul_le_mul hbad hle (Nat.cast_nonneg r)
    (abs_nonneg _)))

/-- A recurrent first leader is isolated at j. A non-negligible set of
subcritical observations on just one test progression pins its odd ratio. -/
theorem density_resonance {j d k : ℕ} (hj : 4 ≤ j) (hjd : j < d)
    {z : ℂ} (hz : FirstLeader j z) (hz' : FirstLeader d z)
    {u : ℝ} (h₀ : 0 ≤ u) (hp : u < slopeRate j)
    (hw : ¬ UniformNegligible (fun r => jumpLog (runIndex (testValuation j k) r) ≤ u)) :
    oddResonance j z := by
  have hu := fun {w} (hm : w ∈ modes j) (he : rate j w = rate j z) =>
    first_unique (by omega) hjd hz hz' hm he
  have hp' : u < rate j z := by
    by_contra! hn
    exact hp.not_ge (slopeRate_le h₀ fun w hm => (hz.2.1 w hm).trans hn)
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  obtain ⟨q,m,hq,hm,he⟩ := (small_jump_shrinking hv hs hz hu h₀ hp').oddRatio hw
  refine ⟨k,q,m,hq,hm,?_⟩
  have ha : z.im / Real.pi + (z.im * z.re / (2 * Real.pi)) / (j : ℝ) =
      freq j z / Real.pi := by
    have hj' : 0 < j := by omega
    unfold freq
    field_simp
  rw [ha, ← mul_div_assoc]
  exact he

theorem PositiveUpperDensity.resonance {j d k : ℕ} (hj : 4 ≤ j) (hjd : j < d)
    {z : ℂ} (hz : FirstLeader j z) (hz' : FirstLeader d z)
    {u : ℝ} (h₀ : 0 ≤ u) (hp : u < slopeRate j)
    (hw : PositiveUpperDensity (fun r => jumpLog (runIndex (testValuation j k) r) ≤ u)) :
    oddResonance j z :=
  density_resonance hj hjd hz hz' h₀ hp hw.not_uniform

/-- Outside a single set of finite inverse-square-root mass this holds
for every test valuation and every fixed subcritical threshold. -/
theorem subcritical_uniform {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k : ℕ) {u : ℝ} (h₀ : 0 ≤ u) (hp : u < slopeRate j) :
    UniformNegligible (fun r => jumpLog (runIndex (testValuation j k) r) ≤ u) := by
  by_contra hd
  exact hn ⟨h₀.trans_lt hp,fun _ hjd _ hz hz' =>
    density_resonance hj hjd hz hz' h₀ hp hd⟩

#print axioms small_jump_shrinking
#print axioms PositiveUpperDensity.resonance
#print axioms subcritical_uniform
end RiemannResearch.Analysis.PrimeRuns
