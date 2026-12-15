import RiemannResearch.Analysis.RunJointWindows
import RiemannResearch.Analysis.RunSingleMass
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
# Sparse joint comparisons

The two upper observations can occur at unrelated positions in one
exponential window. Only cofinally many windows are required at each
positive exponent. Existence on slopes of divergent weight is open.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def jointContrastPass (B j : ℕ) : Prop :=
  ∃ i v w t : ℕ, B ≤ i ∧ 4 ≤ i ∧ i < j ∧ 0 < v ∧ 0 < w ∧ v ≠ w ∧
    4 + (v+1).factorization 2 = j ∧ 4 + (w+1).factorization 2 = j ∧
    0 < t ∧ 4 + (t+1).factorization 2 = i ∧
    ∀ c : ℝ, 0 < c → ∀ A : ℕ, ∃ N r s l : ℕ, A ≤ N ∧ N ≤ r ∧ N ≤ s ∧ N ≤ l ∧
      2 * (r : ℝ) + 1 ≤ Real.exp (c*N) ∧ 2 * (s : ℝ) + 1 ≤ Real.exp (c*N) ∧
      max (jumpLog (runIndex v r)) (jumpLog (runIndex w s)) - jumpLog (runIndex t l) ≤
        1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j)

theorem jointContrastPass_exception {B j : ℕ} (hb : ∀ i ≥ B, 0 < slopeRate i)
    (hwit : jointContrastPass B j) : leaderException j := by
  obtain ⟨i,v,w,t,hi,h4,hij,hv,hw,hne,hs,ht,hp,hq,h⟩ := hwit
  by_contra hn
  let d := 1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j)
  have hd : d < slopeRate j - slopeRate i := slopeRate_secant_floor h4 hij (hb i hi)
  obtain ⟨b,hl,hu⟩ := exists_between (show slopeRate i < slopeRate j - d by linarith)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (jumpLog_upper hp hq hl)
  have hd' : 0 ≤ d := by
    have : 0 < (j : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr hij)
    unfold d
    positivity
  obtain ⟨c,hc,hc'⟩ := joint_high_windows (h4.trans hij.le) hn hv hw hne hs ht
    (add_nonneg ((slopeRate_nonneg i).trans hl.le) hd') (by linarith)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hc'
  obtain ⟨N,r,s,l,hN,hr,hs',hl',hr',hs'',he⟩ := h c hc (max A M)
  change max (jumpLog (runIndex v r)) (jumpLog (runIndex w s)) - jumpLog (runIndex t l) ≤ d at he
  have hlow := hA l (((le_max_left _ _).trans hN).trans hl')
  have hup := max_le_iff.mp (sub_le_iff_le_add.mp he)
  rcases hM N ((le_max_right _ _).trans hN) with hv' | hw'
  · linarith only [hlow,hup.1,hv' r hr hr']
  · linarith only [hlow,hup.2,hw' s hs' hs'']

theorem jointContrastPass_of_zero (hd : maximalDisplacement = 0) (B : ℕ) :
    ∀ᶠ j : ℕ in atTop, jointContrastPass B j := by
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
  obtain ⟨hw,ht⟩ := testValuation_spec hj 1
  have hne : testValuation j 0 ≠ testValuation j 1 := by
    unfold testValuation runIndex
    have : 0 < 2^(j-4) := by positivity
    omega
  have h' := jumpLog_upper hw ht (((slopeRate_le_displacement hj).trans_eq hd).trans_lt hp)
  refine ⟨i,testValuation j 0,testValuation j 1,testValuation i 0,
    le_max_left _ _,hi,hij,hv',hw,hne,hs',ht,hv,hs,?_⟩
  intro c hc
  intro A
  obtain ⟨N,ha,hN,hn,hn'⟩ := ((eventually_ge_atTop A).and
    ((odd_index_le_exp hc).and (h.and h'))).exists
  exact ⟨N,N,N,N,ha,le_rfl,le_rfl,le_rfl,hN,hN,
    (sub_le_self _ (jumpLog_nonneg _)).trans (max_le hn.le hn'.le)⟩

theorem jointContrastMass_iff_RH :
    (∀ B : ℕ, ∀ C : ℝ, ∃ J, C < slopeMass (jointContrastPass B) (1/2) J) ↔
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
    exact Finset.mem_filter.mpr ⟨hj',jointContrastPass_exception hB hp⟩
  · intro h B
    exact slopeMass_unbounded_of_eventually (by norm_num) le_rfl
      (jointContrastPass_of_zero (maximalDisplacement_eq_zero_iff_RH.mpr h) B)

#print axioms jointContrastPass_exception
#print axioms jointContrastMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
