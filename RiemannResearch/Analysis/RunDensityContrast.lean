import RiemannResearch.Analysis.RunDensityLog
import RiemannResearch.Analysis.RunObservationDensity
import RiemannResearch.Analysis.RunUniformDensity
import RiemannResearch.Analysis.RunSingleMass
import RiemannResearch.Analysis.RunSingleLog
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunPairContrast
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunRiseExcess
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Contrast frequencies for finite prime readings

Source: user-provided density proposal at commit ae0b694e. The upper
sample r need only have positive upper asymptotic density. The lower
sample s can depend on r and on an arbitrary lower cutoff N. The density
may tend to zero with N. Both progressions stay fixed.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

/-- The same exact rational constant and normalization as singleContrastPass. -/
def contrastAllowance (i j : ℕ) : ℝ :=
  1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j)

theorem contrastAllowance_eq {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    contrastAllowance i j =
      (1012174 / 10000) / (i : ℝ) - (1012174 / 10000) / (j : ℝ) := by
  unfold contrastAllowance
  field_simp
  <;> ring

theorem contrastAllowance_pos {i j : ℕ} (hi : 4 ≤ i) (hij : i < j) :
    0 < contrastAllowance i j := by
  have hi' : 0 < i := by omega
  have hj := hi'.trans hij
  have hd : 0 < (j : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr hij)
  unfold contrastAllowance
  positivity

/-- A hit at upper position r uses any lower position s on the indicated tail. -/
def contrastPositions (i j k v N r : ℕ) : Prop :=
  ∃ s : ℕ, N ≤ s ∧ jumpLog (runIndex (testValuation j k) r) -
    jumpLog (runIndex v s) ≤ contrastAllowance i j

def densityContrastPass (B j : ℕ) : Prop :=
  ∃ i k v : ℕ, B ≤ i ∧ 4 ≤ i ∧ i < j ∧ 0 < v ∧ 4 + (v + 1).factorization 2 = i ∧
    ∀ N : ℕ, PositiveUpperDensity (contrastPositions i j k v N)

/-- If the modal gap beats the allowance, then at each nonexceptional
upper slope some lower cutoff gives density zero uniformly in interval
starts. The same cutoff also defeats the complete-window condition. -/
theorem contrastPositions_sparse {i j v : ℕ} (hi : 4 ≤ i) (hij : i < j)
    (hv : 0 < v) (hs : 4 + (v + 1).factorization 2 = i)
    (hgap : contrastAllowance i j < slopeRate j - slopeRate i)
    (hn : ¬ leaderException j) (k : ℕ) :
    ∃ N, UniformNegligible (contrastPositions i j k v N) ∧
      ¬ windowHits (contrastPositions i j k v N) := by
  obtain ⟨b,hl,hu⟩ := exists_between
    (show slopeRate i < slopeRate j - contrastAllowance i j by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (jumpLog_upper hv hs hl)
  have h₀ := add_nonneg ((slopeRate_nonneg i).trans hl.le) (contrastAllowance_pos hi hij).le
  have hp : b + contrastAllowance i j < slopeRate j := by linarith
  have hj := hi.trans hij.le
  have sub (r : ℕ) (hr : contrastPositions i j k v N r) :
      jumpLog (runIndex (testValuation j k) r) ≤ b + contrastAllowance i j := by
    obtain ⟨s,hs',he⟩ := hr
    linarith only [he,hN s hs']
  refine ⟨N,?_,?_⟩
  · classical
    intro ε hε
    obtain ⟨M,hM⟩ := subcritical_uniform hj hn k h₀ hp ε hε
    refine ⟨M,fun a L hL => lt_of_le_of_lt ?_ (hM a L hL)⟩
    unfold runFraction runCount
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (Nat.cast_nonneg L)
    intro r hr
    obtain ⟨hir,har,hp'⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hir,har,sub r hp'⟩
  · intro hw
    apply hn
    apply windowHits.exception (k := k) hj h₀ hp
    intro c hc
    filter_upwards [hw c hc] with M hM
    obtain ⟨r,hr,hq,hl'⟩ := hM
    exact ⟨r,hr,hq,sub r hl'⟩

/-- A single rate comparison protects all legal lower references.
A reference of rate zero uses monotonicity of the allowance. A positive
reference uses the strict secant floor. -/
theorem contrastPass_leaderException {B j : ℕ}
    (h : contrastAllowance (max B 4) j < slopeRate j)
    (hw : densityContrastPass B j ∨ singleContrastPass B j) : leaderException j := by
  by_contra hn
  have sparse (i k v : ℕ) (hi : B ≤ i) (h4 : 4 ≤ i) (hij : i < j)
      (hv : 0 < v) (hs : 4 + (v + 1).factorization 2 = i) :
      ∃ N, UniformNegligible (contrastPositions i j k v N) ∧
        ¬ windowHits (contrastPositions i j k v N) := by
    refine contrastPositions_sparse h4 hij hv hs ?_ hn k
    rcases eq_or_lt_of_le (slopeRate_nonneg i) with hz|hp
    · rw [← hz, sub_zero]
      refine lt_of_le_of_lt ?_ h
      have hI : 0 < max B 4 := by omega
      have hi' : 0 < i := by omega
      have hj := hi'.trans hij
      rw [contrastAllowance_eq hi' hj, contrastAllowance_eq hI hj]
      exact sub_le_sub (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (Nat.cast_le.mpr (max_le hi h4))) le_rfl
    · exact slopeRate_secant_floor h4 hij hp
  rcases hw with hw|hw
  · obtain ⟨i,k,v,hi,h4,hij,hv,hs,hpass⟩ := hw
    obtain ⟨N,hN,_⟩ := sparse i k v hi h4 hij hv hs
    exact (hpass N).not_uniform hN
  · obtain ⟨i,k,v,hi,h4,hij,hv,hs,hpass⟩ := hw
    obtain ⟨N,_,hN⟩ := sparse i k v hi h4 hij hv hs
    apply hN
    intro c hc
    filter_upwards [hpass c hc,eventually_ge_atTop N] with M hM hNM
    obtain ⟨r,s,hr,hs',hq,he⟩ := hM
    exact ⟨r,hr,hq,s,hNM.trans hs',he⟩

theorem slopeRate_lt_contrastAllowance {i j : ℕ} (hi : 4 ≤ i) (hij : i < j)
    (hd : maximalDisplacement ≤ (1012174 / 10000) / (i : ℝ)) :
    slopeRate j < contrastAllowance i j := by
  have hj := hi.trans hij.le
  have hpos := contrastAllowance_pos hi hij
  rcases eq_or_lt_of_le (slopeRate_nonneg j) with h|h
  · exact h.symm.trans_lt hpos
  obtain ⟨z,hz⟩ := slopeRate_attained h
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
  rw [← he]
  refine (rate_lt_clipped hj hm).trans_le (max_le hpos.le ?_)
  have hi' : 0 < i := by omega
  rw [contrastAllowance_eq hi' (hi'.trans hij)]
  exact sub_le_sub hd le_rfl

/-- On the closed strip endpoint the strict clipped bound on each mode
still leaves a positive margin. Every sufficiently late upper position
passes against *every* lower reading, including early ones. -/
theorem eventual_all_contrasts {i j : ℕ} (hi : 4 ≤ i) (hij : i < j)
    (hd : maximalDisplacement ≤ (1012174 / 10000) / (i : ℝ)) (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ v s : ℕ, jumpLog (runIndex (testValuation j k) r) -
      jumpLog (runIndex v s) < contrastAllowance i j := by
  have hj := hi.trans hij.le
  have hrate := slopeRate_lt_contrastAllowance hi hij hd
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  filter_upwards [jumpLog_upper hv hs hrate] with r hr
  intro v s
  exact (sub_le_self _ (jumpLog_nonneg _)).trans_lt hr

theorem contrastPass_of_rate {B j : ℕ} (hj : max B 4 < j)
    (hrate : slopeRate j < contrastAllowance (max B 4) j) :
    densityContrastPass B j ∧ singleContrastPass B j := by
  let i := max B 4
  have hi : 4 ≤ i := le_max_right _ _
  obtain ⟨hv,hs⟩ := testValuation_spec hi 0
  obtain ⟨hv',hs'⟩ := testValuation_spec (hi.trans hj.le) 0
  have ht := jumpLog_upper hv' hs' hrate
  constructor
  · refine ⟨i,0,testValuation i 0,le_max_left _ _,hi,hj,hv,hs,fun N => ?_⟩
    apply PositiveUpperDensity.of_eventually
    filter_upwards [ht] with r hr
    exact ⟨N,le_rfl,(sub_le_self _ (jumpLog_nonneg _)).trans hr.le⟩
  · refine ⟨i,0,testValuation i 0,le_max_left _ _,hi,hj,hv,hs,?_⟩
    intro c hc
    filter_upwards [ht,odd_index_le_exp hc] with N hN he
    exact ⟨N,N,le_rfl,le_rfl,he,(sub_le_self _ (jumpLog_nonneg _)).trans hN.le⟩

theorem contrastPass_of_strip {B j : ℕ} (hj : max B 4 < j)
    (hd : maximalDisplacement ≤ (1012174 / 10000) / ((max B 4 : ℕ) : ℝ)) :
    densityContrastPass B j ∧ singleContrastPass B j :=
  contrastPass_of_rate hj (slopeRate_lt_contrastAllowance (le_max_right _ _) hj hd)

/-- Completely unconditional for the original prime contrasts. -/
theorem eventual_all_contrasts_through_202 {i j : ℕ} (hi : 4 ≤ i) (hu : i ≤ 202)
    (hij : i < j) (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ v s : ℕ, jumpLog (runIndex (testValuation j k) r) -
      jumpLog (runIndex v s) < contrastAllowance i j := by
  refine eventual_all_contrasts hi hij ?_ k
  have hip : 0 < i := by omega
  refine le_trans (b := (1:ℝ)/2) ?_ ?_
  · apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl|⟨T,ρ,hρ,rfl⟩)
    · norm_num
    · obtain ⟨⟨_,h₀,h₁⟩,_,_⟩ := ActualZeroOrdinate.mem_cutoff.mp hρ
      rw [abs_le]
      constructor <;> linarith
  · rw [le_div_iff₀ (by positivity : (0:ℝ) < i)]
    linarith only [show (i : ℝ) ≤ 202 by exact_mod_cast hu]

#print axioms contrastPositions_sparse
#print axioms contrastPass_leaderException
#print axioms eventual_all_contrasts_through_202
#print axioms contrastPass_of_strip
end RiemannResearch.Analysis.PrimeRuns
