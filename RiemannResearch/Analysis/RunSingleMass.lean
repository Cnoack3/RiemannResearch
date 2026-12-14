import RiemannResearch.Analysis.RunSingleLog
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunPairContrast
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Single observations and exponentially long intervals of large jumps

The upper and lower observations can occur at independent times.
The upper position must occur in each sufficiently late exponential
window, with a separate starting cutoff allowed for every positive
exponent. The arithmetic existence of enough passes remains open.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

theorem windowHits.exception {j k : ℕ} (hj : 4 ≤ j)
    {u : ℝ} (hu : 0 ≤ u) (hp : u < slopeRate j)
    (hw : windowHits (fun r => jumpLog (runIndex (testValuation j k) r) ≤ u)) :
    leaderException j :=
  ⟨hu.trans_lt hp,fun _ hd _ hz hz' => hw.resonance hj hd hz hz' hu hp⟩

/-- At a nonexceptional slope every subcritical threshold has intervals
of exponential length throughout which a large incident rise occurs. -/
theorem exponential_jump_intervals {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hp : u < slopeRate j) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ N : ℕ in atTop, ∀ r : ℕ, N ≤ r →
      2 * (r : ℝ) + 1 ≤ Real.exp (c*N) →
      u < jumpLog (runIndex (testValuation j k) r) := by
  by_contra h
  apply hn
  apply windowHits.exception (k := k) hj hu hp
  intro c hc
  by_contra he
  apply h
  refine ⟨c,hc,?_⟩
  intro hf
  apply he
  filter_upwards [hf] with N hN
  by_contra hbad
  apply hN
  intro r hr hq
  exact lt_of_not_ge fun hl => hbad ⟨r,hr,hq,hl⟩

theorem odd_index_le_exp {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 2 * (N : ℝ) + 1 ≤ Real.exp (c*N) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((8 : ℝ) / c^2))] with N hN
  have ht := (div_le_iff₀ (by positivity : 0 < c^2)).mp hN
  have h₁ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) N)
  have h₂ := Real.add_one_le_exp (c*N/2)
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [show c * (N : ℝ) = c*N/2 + c*N/2 by ring, Real.exp_add, ← pow_two]
  exact le_trans (by linarith only [h₁,mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) N)]) h₃

/-- One upper observation and one lower comparison per late window. -/
def singleContrastPass (B j : ℕ) : Prop :=
  ∃ i k v : ℕ, B ≤ i ∧ 4 ≤ i ∧ i < j ∧ 0 < v ∧ 4 + (v + 1).factorization 2 = i ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ N : ℕ in atTop, ∃ r s : ℕ, N ≤ r ∧ N ≤ s ∧
      2 * (r : ℝ) + 1 ≤ Real.exp (c*N) ∧
      jumpLog (runIndex (testValuation j k) r) - jumpLog (runIndex v s) ≤
        1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j)

theorem singleContrastPass_exception {B j : ℕ} (hb : ∀ i ≥ B, 0 < slopeRate i)
    (hwit : singleContrastPass B j) : leaderException j := by
  obtain ⟨i,k,v,hi,h4,hij,hv,hs,hw⟩ := hwit
  let d := 1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j)
  have hd : d < slopeRate j - slopeRate i := slopeRate_secant_floor h4 hij (hb i hi)
  obtain ⟨b,hl,hu⟩ := exists_between (show slopeRate i < slopeRate j - d by linarith)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (jumpLog_upper hv hs hl)
  have hd' : 0 ≤ d := by
    have : 0 < (j : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr hij)
    unfold d
    positivity
  apply windowHits.exception (k := k) (h4.trans hij.le)
    (add_nonneg ((slopeRate_nonneg i).trans hl.le) hd') (by linarith)
  intro c hc
  filter_upwards [hw c hc,eventually_ge_atTop A] with N hN hA'
  obtain ⟨r,s,hr,hs',hq,he⟩ := hN
  change jumpLog (runIndex (testValuation j k) r) - jumpLog (runIndex v s) ≤ d at he
  exact ⟨r,hr,hq,by linarith only [he,hA s (hA'.trans hs')]⟩

theorem singleContrastPass_of_zero (hd : maximalDisplacement = 0) (B : ℕ) :
    ∀ᶠ j : ℕ in atTop, singleContrastPass B j := by
  let i := max B 4
  have hi : 4 ≤ i := le_max_right _ _
  obtain ⟨hv,hs⟩ := testValuation_spec hi 0
  filter_upwards [eventually_gt_atTop i] with j hij
  have hj := hi.trans hij.le
  have hi' : 0 < i := by omega
  have hj' := hi'.trans hij
  have hd' : 0 < (j : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr hij)
  have hp : 0 < 1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j) := by positivity
  obtain ⟨hv',hs'⟩ := testValuation_spec hj 0
  have h := jumpLog_upper hv' hs' (((slopeRate_le_displacement hj).trans_eq hd).trans_lt hp)
  refine ⟨i,0,testValuation i 0,le_max_left _ _,hi,hij,hv,hs,?_⟩
  intro c hc
  filter_upwards [odd_index_le_exp hc,h] with N hN hn
  exact ⟨N,N,le_rfl,le_rfl,hN,(sub_le_self _ (jumpLog_nonneg _)).trans hn.le⟩

theorem singleContrastMass_iff_RH :
    (∀ B : ℕ, ∀ C : ℝ, ∃ J, C < slopeMass (singleContrastPass B) (1/2) J) ↔
      RiemannHypothesis := by
  classical
  constructor
  · intro h
    by_contra hn
    have hd := lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp hn))
    obtain ⟨B,hB⟩ := eventually_atTop.mp (slopeRate_tendsto.eventually_const_lt hd)
    obtain ⟨C,hC⟩ := leaderException_mass
    obtain ⟨J,hJ⟩ := h B C
    apply hJ.not_ge
    refine le_trans ?_ (hC J)
    unfold slopeMass
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro j hj
    obtain ⟨hj',hp⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj',singleContrastPass_exception hB hp⟩
  · intro h B
    exact slopeMass_unbounded_of_eventually (by norm_num) le_rfl
      (singleContrastPass_of_zero (maximalDisplacement_eq_zero_iff_RH.mpr h) B)

#print axioms exponential_jump_intervals
#print axioms singleContrastMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
