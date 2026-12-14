import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunRiseExcess
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Comparing two upper positions with one lower position

The lower slope provides a supporting line even when different zeros
maximize at the two endpoints. Only the upper slope needs visibility.
The lower reading may come from any fixed progression at the lower
slope. Its position and the position of the upper pair may tend to
infinity independently. Count each upper slope only once.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- Normalized difference of two modal rates recovers the intercept exactly. -/
theorem rate_secant_identity {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (z : ℂ) :
    (i : ℝ) * j * (rate j z - rate i z) = riseIntercept z * ((j : ℝ) - i) := by
  unfold rate riseIntercept
  field_simp
  <;> ring

/-- Only the lower slope needs to have a positive rate. -/
theorem slopeRate_secant_floor {i j : ℕ} (hi : 4 ≤ i) (hij : i < j)
    (hp : 0 < slopeRate i) :
    1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j) < slopeRate j - slopeRate i := by
  obtain ⟨z, hz⟩ := slopeRate_attained hp
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp hz
  have hm' : z ∈ modes j := by
    obtain ⟨h₁, h₂, h₃⟩ := mem_cutoff.mp hm
    exact mem_cutoff.mpr ⟨h₁, h₂, h₃.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij.le) (by norm_num))⟩
  have hq := riseIntercept_gt_of_nonneg_rate hi hm (hp.le.trans_eq he.symm)
  have hi' : 0 < i := by omega
  have hj' := hi'.trans hij
  have hd : 0 < (j : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr hij)
  rw [div_lt_iff₀ (by positivity : 0 < (i : ℝ) * j), mul_comm (slopeRate j - slopeRate i)]
  refine (mul_lt_mul_of_pos_right hq hd).trans_le ?_
  rw [← rate_secant_identity hi' hj', he]
  exact mul_le_mul_of_nonneg_left (by linarith only [rate_le_slopeRate hm']) (by positivity)

/-- One late lower position can offset two late upper positions.
The indices k and v stay fixed as the lower time cutoff N increases. -/
def contrastPass (B j : ℕ) : Prop :=
  ∃ i k v : ℕ, B ≤ i ∧ 4 ≤ i ∧ i < j ∧ 0 < v ∧ 4 + (v + 1).factorization 2 = i ∧
    ∀ N : ℕ, ∃ r s : ℕ, N ≤ r ∧ N ≤ s ∧
      pairLog j k r - jumpLog (runIndex v s) ≤
        1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j)

/-- Failure of the strict contrast bound can only occur at an upper
exception once all allowed lower slopes have positive rate. -/
theorem contrastPass_miss {B j : ℕ} (hb : ∀ i ≥ B, 0 < slopeRate i)
    (h : contrastPass B j) : pairMiss j := by
  obtain ⟨i, k, v, hi, h4, hij, hv, hs, hw⟩ := h
  by_contra hm
  let d := 1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j)
  have hd : d < slopeRate j - slopeRate i := slopeRate_secant_floor h4 hij (hb i hi)
  obtain ⟨b, hl, hu⟩ := exists_between (show slopeRate i < slopeRate j - d by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (jumpLog_upper hv hs hl)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((pairLog_tendsto (h4.trans hij.le) hm k).eventually_const_lt
      (show b + d < slopeRate j by linarith))
  obtain ⟨r, s, hr, hs', he⟩ := hw (max M N)
  change pairLog j k r - jumpLog (runIndex v s) ≤ d at he
  linarith only [he, hN s ((le_max_right _ _).trans hs'), hM r ((le_max_left _ _).trans hr)]

/-- Under a zero displacement, every fixed reference works eventually. -/
theorem contrastPass_of_zero (hd : maximalDisplacement = 0) (B : ℕ) :
    ∀ᶠ j : ℕ in atTop, contrastPass B j := by
  let i := max B 4
  have hi : 4 ≤ i := le_max_right _ _
  obtain ⟨hv, hs⟩ := testValuation_spec hi 0
  filter_upwards [eventually_gt_atTop i] with j hij
  have hj := hi.trans hij.le
  have hzero := le_antisymm ((slopeRate_le_displacement hj).trans_eq hd) (slopeRate_nonneg j)
  have hm : ¬ pairMiss j := by
    rintro ⟨k, u, hu, _, z, hz, hr⟩
    exact (hu.trans_lt hr).not_ge ((rate_le_slopeRate hz).trans_eq hzero)
  have ht := pairLog_tendsto hj hm 0
  rw [hzero] at ht
  have hi' : 0 < i := by omega
  have hj' := hi'.trans hij
  have hd' : 0 < (j : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr hij)
  have hp : 0 < 1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j) := by positivity
  refine ⟨i, 0, testValuation i 0, le_max_left _ _, hi, hij, hv, hs, ?_⟩
  intro N
  obtain ⟨r, hr, he⟩ := ((eventually_ge_atTop N).and (ht.eventually_lt_const hp)).exists
  exact ⟨r, N, hr, le_rfl, (sub_le_self _ (jumpLog_nonneg _)).trans he.le⟩

/-- A positive displacement bounds the entire inverse-root weight of
successful upper slopes for a single sufficiently high lower cutoff. -/
theorem contrastMass_bound (hd : 0 < maximalDisplacement) :
    ∃ B : ℕ, ∃ C : ℝ, ∀ J, slopeMass (contrastPass B) (1/2) J ≤ C := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp (slopeRate_tendsto.eventually_const_lt hd)
  refine ⟨B, ?_⟩
  have h : ∀ᶠ j : ℕ in atTop, contrastPass B j → pairMiss j :=
    Eventually.of_forall fun _ => contrastPass_miss hB
  have hb := slopeMass_bound_of_eventually_pairMiss le_rfl (by norm_num) hd h
  norm_num at hb
  exact hb

/-- Only the contrast of prime readings occurs on the left. Divergence
of this weight from arithmetic alone remains open. -/
theorem contrastMass_iff_RH :
    (∀ B : ℕ, ∀ C : ℝ, ∃ J, C < slopeMass (contrastPass B) (1/2) J) ↔ RiemannHypothesis := by
  constructor
  · intro h
    by_contra hn
    have hd := lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp hn))
    obtain ⟨B, C, hc⟩ := contrastMass_bound hd
    obtain ⟨J, hJ⟩ := h B C
    exact hJ.not_ge (hc J)
  · intro h B
    exact slopeMass_unbounded_of_eventually (by norm_num) le_rfl
      (contrastPass_of_zero (maximalDisplacement_eq_zero_iff_RH.mpr h) B)

#print axioms rate_secant_identity
#print axioms slopeRate_secant_floor
#print axioms contrastPass_miss
#print axioms contrastMass_bound
#print axioms contrastMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
