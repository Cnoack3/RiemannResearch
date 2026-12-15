import RiemannResearch.Analysis.RunJumpSampling
import RiemannResearch.Analysis.RunGapLog
import RiemannResearch.Analysis.RunJointMass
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
# Contrasts on a selected positive fraction of a single progression

Both the starts of the intervals and the retained subsets can be selected
from the readings. The fraction can depend on the two slopes.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def selectedContrastPass (B j : ℕ) : Prop :=
  ∃ i k t : ℕ, B ≤ i ∧ 4 ≤ i ∧ i < j ∧ 0 < t ∧ 4 + (t+1).factorization 2 = i ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ a L l : ℕ, ∃ S : Finset ℕ,
      N ≤ L ∧ N ≤ l ∧ S ⊆ Finset.range L ∧ L * δ ≤ (S.card : ℝ) ∧
      ∑ r ∈ S, jumpLog (runIndex (testValuation j k) (a+r)) ≤
        S.card * (jumpLog (runIndex t l) +
          1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j))

theorem selectedContrastPass_miss {B j : ℕ} (hb : ∀ i ≥ B, 0 < slopeRate i)
    (hwit : selectedContrastPass B j) : gapMiss j := by
  obtain ⟨i,k,t,hi,h4,hij,ht,hs,δ,hδ,h⟩ := hwit
  by_contra hn
  let d := 1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j)
  have hd : d < slopeRate j - slopeRate i := slopeRate_secant_floor h4 hij (hb i hi)
  obtain ⟨b,hl,hu⟩ := exists_between (show slopeRate i < slopeRate j - d by linarith)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (jumpLog_upper ht hs hl)
  have he : 0 < slopeRate j - (b+d) := by linarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp (selected_logJumpError (h4.trans hij.le) hn k hδ he)
  obtain ⟨a,L,l,S,hL,hl',hS,hc,hsum⟩ := h (max A M)
  have herr := hM L ((le_max_right _ _).trans hL) a S hS hc
  have hlow := hA l ((le_max_left _ _).trans hl')
  have hdiff : ∑ r ∈ S, (slopeRate j - jumpLog (runIndex (testValuation j k) (a+r))) ≤
      ∑ r ∈ S, logJumpError j k (a+r) := by
    apply Finset.sum_le_sum
    intro r _
    unfold logJumpError
    rw [abs_sub_comm]
    exact le_abs_self _
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hdiff
  change ∑ r ∈ S, jumpLog (runIndex (testValuation j k) (a+r)) ≤
    (S.card : ℝ) * (jumpLog (runIndex t l) + d) at hsum
  linarith only [hdiff,herr,hsum,mul_le_mul_of_nonneg_left hlow.le
    (Nat.cast_nonneg (α := ℝ) S.card)]

theorem selectedContrastPass_of_zero (hd : maximalDisplacement = 0) (B : ℕ) :
    ∀ᶠ j : ℕ in atTop, selectedContrastPass B j := by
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
  obtain ⟨A,hA⟩ := eventually_atTop.mp h
  refine ⟨i,0,testValuation i 0,le_max_left _ _,hi,hij,hv,hs,1,one_pos,?_⟩
  intro N
  refine ⟨A,N,N,Finset.range N,le_rfl,le_rfl,fun _ hi => hi,by simp,?_⟩
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro r _
  exact (hA (A+r) (by omega)).le.trans (le_add_of_nonneg_left (jumpLog_nonneg _))

theorem selectedContrastMass_iff_RH :
    (∀ B : ℕ, ∀ C : ℝ, ∃ J, C < slopeMass (selectedContrastPass B) (1/2) J) ↔
      RiemannHypothesis := by
  classical
  constructor
  · intro h
    by_contra hn
    have hd := lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp hn))
    obtain ⟨B,hB⟩ := eventually_atTop.mp (slopeRate_tendsto.eventually_const_lt hd)
    obtain ⟨C,hC⟩ := gapMiss_mass
    obtain ⟨J,hJ⟩ := h B C
    apply hJ.not_ge
    refine le_trans ?_ (hC J)
    unfold slopeMass
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro j hj
    obtain ⟨hj',hp⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj',selectedContrastPass_miss hB hp⟩
  · intro h B
    exact slopeMass_unbounded_of_eventually (by norm_num) le_rfl
      (selectedContrastPass_of_zero (maximalDisplacement_eq_zero_iff_RH.mpr h) B)

def mixedContrastPass (B j : ℕ) : Prop :=
  selectedContrastPass B j ∨ jointContrastPass B j

/-- A slope may satisfy either comparison. The choice can vary with
the upper slope, so no split into two uniformly divergent families is needed. -/
theorem mixedContrastMass_iff_RH :
    (∀ B : ℕ, ∀ C : ℝ, ∃ J, C <
      slopeMass (mixedContrastPass B) (1/2) J) ↔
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
    refine Finset.mem_filter.mpr ⟨hj',?_⟩
    unfold mixedContrastPass at hp
    rcases hp with hsel | hpair
    · exact gapMiss.to_leaderException (Finset.mem_Icc.mp hj').1
        (selectedContrastPass_miss hB hsel)
    · exact jointContrastPass_exception hB hpair
  · intro h B
    apply slopeMass_unbounded_of_eventually (by norm_num) le_rfl
    filter_upwards [selectedContrastPass_of_zero (maximalDisplacement_eq_zero_iff_RH.mpr h) B]
      with j hj using Or.inl hj

#print axioms mixedContrastMass_iff_RH
#print axioms selectedContrastPass_miss
#print axioms selectedContrastMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
