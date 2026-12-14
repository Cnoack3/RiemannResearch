import RiemannResearch.Analysis.RunGapLog
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunPairContrast
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunSelfAlias
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunRiseDensity
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ActualZeroDensityWindow
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# One exceptional set for all fixed separations

Three odd denominators can be cleared simultaneously without losing
the parity obstruction. Hence arbitrary fixed separations, even with
no bound across slopes, cost the same as consecutive positions.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

private theorem clear_odd {j k : ℕ} {A B : ℝ} {n m : ℤ} (hm : Odd m)
    (he : stride (testValuation j k) * (A + B / (j : ℝ)) * n = (m : ℝ))
    {D t : ℤ} (ht : Odd t) (hd : D = n * t) :
    ∃ a : ℤ, Odd a ∧ stride (testValuation j k) *
      ((D : ℝ)*A + ((D : ℝ)*B) / (j : ℝ)) = (a : ℝ) := by
  refine ⟨m*t, hm.mul ht, ?_⟩
  rw [hd, Int.cast_mul, Int.cast_mul, ← he]
  ring

/-- The odd factors may depend freely on the slope and progression. -/
theorem no_three_oddResonance {M a b c : ℕ} (hM : 16 ≤ M) (ha : M ≤ a)
    (hab : a < b) (hbc : b < c) (hc : c ≤ M^2) {z : ℂ}
    (hx : oddResonance a z) (hy : oddResonance b z) (hz : oddResonance c z) : False := by
  obtain ⟨p,x,m,hx,hm,ex⟩ := hx
  obtain ⟨q,y,n,hy,hn,ey⟩ := hy
  obtain ⟨r,w,l,hw,hl,ew⟩ := hz
  let D := x*y*w
  exact no_three_band ((D : ℝ) * (z.im / Real.pi))
    ((D : ℝ) * (z.im * z.re / (2 * Real.pi))) (p := p) (q := q) (r := r)
    hM ha hab hbc hc (clear_odd hm ex (hy.mul hw) (by unfold D; ring))
      (clear_odd hn ey (hx.mul hw) (by unfold D; ring))
      (clear_odd hl ew (hx.mul hy) (by unfold D; ring))

/-- Include the last slope of a leader and exact odd resonances. This
set is independent of the method used to observe a small jump. -/
def leaderException (j : ℕ) : Prop :=
  0 < slopeRate j ∧ ∀ d : ℕ, j < d → ∀ z, FirstLeader j z → FirstLeader d z →
    oddResonance j z

open scoped Classical in
def leaderExceptionBand (M : ℕ) := (Finset.Icc M (M^2)).filter leaderException

theorem leaderExceptionBand_count {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ M : ℕ in atTop, ((leaderExceptionBand M).card : ℝ) ≤
      3 * rightInclusiveCount (2 * (M : ℝ)) (1/2+b) := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.mp (eventually_first hb hd)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (16 : ℕ)] with M hA' hM
  have bounds (j) (hj : j ∈ leaderExceptionBand M) : M ≤ j ∧ j ≤ M^2 :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
  refine leader_charge_bound (leaderExceptionBand M) id oddResonance ?_ ?_
  · intro j hj
    obtain ⟨hl,hu⟩ := bounds j hj
    obtain ⟨z,hz,hr⟩ := hA j (hA'.trans hl)
    have h4 : 4 ≤ j := by omega
    have ht := mode_height_of_pos_rate h4 hu hz.1 (hb.trans_lt hr)
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg M)] at ht
    refine ⟨z,hz,ht,by linarith only [hr,rate_lt h4 hz.1],?_⟩
    intro d _ hjd hz'
    exact (Finset.mem_filter.mp hj).2.2 d hjd z hz hz'
  · intro i hi j _ l hl hij hjl w h₁ h₂ h₃
    exact no_three_oddResonance hM (bounds i hi).1 hij hjl (bounds l hl).2 h₁ h₂ h₃

theorem leaderExceptionBand_power_zero {b s : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (hu : b < 1/2) (hq : 3 * (1 - (1/2+b)) / (2 - (1/2+b)) < s) :
    Tendsto (fun M : ℕ => ((leaderExceptionBand M).card : ℝ) / (2*(M:ℝ))^s) atTop (𝓝 0) :=
  charged_power_zero hb _ (leaderExceptionBand_count hb hd) hu hq

theorem leaderException_mass :
    ∃ C : ℝ, ∀ J, slopeMass leaderException (1/2) J ≤ C := by
  classical
  rcases maximalDisplacement_nonneg.eq_or_lt with hd | hd
  · refine ⟨0,fun J => ?_⟩
    have he : (Finset.Icc 4 J).filter leaderException = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hi,hp,_⟩ := Finset.mem_filter.mp hj
      exact hp.not_ge
        ((slopeRate_le_displacement (Finset.mem_Icc.mp hi).1).trans_eq hd.symm)
    simp only [slopeMass,he,Finset.sum_empty,le_refl]
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hd (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨hd',hu⟩ := lt_min_iff.mp hb'
  have hq : 3 * (1 - (1/2+b)) / (2 - (1/2+b)) < 1 := by
    rw [div_lt_iff₀ (by linarith : 0 < 2 - (1/2+b))]
    linarith
  obtain ⟨s,hs,hs'⟩ := exists_between hq
  refine slopeMass_bound_of_band (Q := leaderException) (s := s) (by norm_num)
    (by linarith) (Eventually.of_forall fun _ => id) ?_
  filter_upwards [(leaderExceptionBand_power_zero hb.le hd' hu hs).eventually_le_const zero_lt_one,
    eventually_gt_atTop (0 : ℕ)] with M hm hM
  exact (div_le_one (by positivity : (0:ℝ) < (2*(M:ℝ))^s)).mp hm

theorem gapMiss.to_leaderException {j : ℕ} (hj : 4 ≤ j) (hm : gapMiss j) :
    leaderException j := by
  refine ⟨?_,fun _ hd _ hz hz' => gapMiss.resonance hj hd hz hz' hm⟩
  obtain ⟨_,_,_,_,hu,hp,_⟩ := hm
  exact hu.trans_lt hp

open scoped Classical in
def gapMissBand (M : ℕ) := (Finset.Icc M (M^2)).filter gapMiss

theorem gapMissBand_count {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ M : ℕ in atTop, ((gapMissBand M).card : ℝ) ≤
      3 * rightInclusiveCount (2 * (M : ℝ)) (1/2+b) := by
  classical
  filter_upwards [leaderExceptionBand_count hb hd,eventually_ge_atTop (4 : ℕ)] with M hm hM
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hm
  intro j hj
  obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hi,gapMiss.to_leaderException
    (hM.trans (Finset.mem_Icc.mp hi).1) hh⟩

theorem gapMissBand_power_zero {b s : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (hu : b < 1/2) (hq : 3 * (1 - (1/2+b)) / (2 - (1/2+b)) < s) :
    Tendsto (fun M : ℕ => ((gapMissBand M).card : ℝ) / (2*(M:ℝ))^s) atTop (𝓝 0) :=
  charged_power_zero hb _ (gapMissBand_count hb hd) hu hq

theorem gapMiss_mass :
    ∃ C : ℝ, ∀ J, slopeMass gapMiss (1/2) J ≤ C := by
  classical
  obtain ⟨C,hC⟩ := leaderException_mass
  refine ⟨C,fun J => le_trans ?_ (hC J)⟩
  unfold slopeMass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
  intro j hj
  obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hi,gapMiss.to_leaderException (Finset.mem_Icc.mp hi).1 hh⟩

/-- Any positive fixed gap is allowed in the upper comparison. -/
def gapContrastPass (B j : ℕ) : Prop :=
  ∃ i k v h : ℕ, 0 < h ∧ B ≤ i ∧ 4 ≤ i ∧ i < j ∧ 0 < v ∧ 4 + (v + 1).factorization 2 = i ∧
    ∀ N : ℕ, ∃ r s : ℕ, N ≤ r ∧ N ≤ s ∧
      max (jumpLog (runIndex (testValuation j k) r))
        (jumpLog (runIndex (testValuation j k) (r+h))) - jumpLog (runIndex v s) ≤
        1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j)

/-- Failure of the strict contrast bound can only occur at an upper
exception once all allowed lower slopes have positive rate. -/
theorem gapContrastPass_miss {B j : ℕ} (hb : ∀ i ≥ B, 0 < slopeRate i)
    (hwit : gapContrastPass B j) : gapMiss j := by
  obtain ⟨i, k, v, h, hh, hi, h4, hij, hv, hs, hw⟩ := hwit
  by_contra hm
  let d := 1012174 / 10000 * ((j : ℝ) - i) / ((i : ℝ) * j)
  have hd : d < slopeRate j - slopeRate i := slopeRate_secant_floor h4 hij (hb i hi)
  obtain ⟨b, hl, hu⟩ := exists_between (show slopeRate i < slopeRate j - d by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (jumpLog_upper hv hs hl)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((gapLog_tendsto (h4.trans hij.le) hm k hh).eventually_const_lt
      (show b + d < slopeRate j by linarith))
  obtain ⟨r, s, hr, hs', he⟩ := hw (max M N)
  change max (jumpLog (runIndex (testValuation j k) r))
    (jumpLog (runIndex (testValuation j k) (r+h))) - jumpLog (runIndex v s) ≤ d at he
  linarith only [he, hN s ((le_max_right _ _).trans hs'), hM r ((le_max_left _ _).trans hr)]

/-- Divergence remains a prime arithmetic obligation. The chosen gaps
can grow arbitrarily quickly with the slope. -/
theorem gapContrastMass_iff_RH :
    (∀ B : ℕ, ∀ C : ℝ, ∃ J, C < slopeMass (gapContrastPass B) (1/2) J) ↔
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
    exact Finset.mem_filter.mpr ⟨hj',gapContrastPass_miss hB hp⟩
  · intro h B
    apply slopeMass_unbounded_of_eventually (by norm_num) le_rfl
    filter_upwards [contrastPass_of_zero (maximalDisplacement_eq_zero_iff_RH.mpr h) B]
      with j hj
    obtain ⟨i,k,v,hi,h₄,hij,hv,hs,hw⟩ := hj
    exact ⟨i,k,v,1,by decide,hi,h₄,hij,hv,hs,hw⟩

#print axioms no_three_oddResonance
#print axioms gapMissBand_count
#print axioms gapMiss_mass
#print axioms gapContrastMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
