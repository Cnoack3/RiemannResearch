/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.RunForcedRise
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunPrimeCriterion
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunTrough
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Fixed positive tolerances for clipped readings and upward jumps

At a positive rate the leading wave can be tested at a small fixed
negative level. This permits a first harmonic weight and a choice of
frequency by multiplicity. The resulting mean bound depends only on
the slope. Neither the starting point nor the length cutoff is uniform.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

def clippedSource (n : ℕ) : ℝ := min (1/2) (max 0 (-sampled runReading n))

def unitRiseCost (n : ℕ) : ℝ :=
  if 1 < sampled runReading (n+1) - sampled runReading n then 1/2 else 0

/-- More than three tenths of j successful valuations. Each may use its own blocks. -/
def lowCostBlocks (j : ℕ) (F : ℕ → ℝ) : Prop :=
  ∃ V : Finset ℕ, 3*j < 10*V.card ∧ ∀ v ∈ V, 0 < v ∧ 4 + (v+1).factorization 2 = j ∧
    ∀ A K : ℕ, ∃ a N : ℕ, A ≤ a ∧ K ≤ N ∧
      (j:ℝ) * (∑ k ∈ Finset.range N, F (runIndex v (a+k))) < N

/-- Any positive rate forces a fixed lower mean on every sufficiently late,
sufficiently long block outside a bounded number of valuation classes. -/
theorem source_mass_of_positive_rate {j : ℕ} (hj : 11 ≤ j)
    {z : ℂ} (hz : z ∈ modes j) (hr : 0 < rate j z)
    {F : ℕ → ℝ} (hf : ∀ n, 0 ≤ F n)
    (hpay : ∀ᶠ n : ℕ in atTop, sampled runReading n < -1 → 1/2 ≤ F n) :
    ∃ B : Finset ℕ, 10 * B.card ≤ 3*j ∧ ∀ v ∉ B, 4 + (v+1).factorization 2 = j →
      ∃ A K : ℕ, ∀ a N : ℕ, A ≤ a → K ≤ N →
        (N:ℝ) ≤ (j:ℝ) * ∑ k ∈ Finset.range N, F (runIndex v (a+k)) := by
  have hj' : 4 ≤ j := by omega
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image (modes j) (rate j) ⟨z,hz⟩
  let d := rate j u
  have hd : 0 < d := hr.trans_le (hm z hz)
  have hne : (leaders j d).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨B,hB,hg⟩ := leading_trough_mass hj hd.le hne
  refine ⟨B,hB,fun v hv hs => ?_⟩
  apply hg v hv (fun r => F (runIndex v r)) (fun r => hf _)
  have he : Tendsto (fun t : ℝ => Real.exp (-(t*d))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hd)
  have ht := runCenter_tendsto.comp (runIndex_tendsto v)
  filter_upwards [(runIndex_tendsto v).eventually hpay,
    ht.eventually (he.eventually_lt_const (by norm_num : (0:ℝ) < 1/100)),
    ht.eventually ((leaders_approx hm).eventually_lt_const (by norm_num : (0:ℝ) < 1/100)),
    ht.eventually ((prime_comparison j hj').eventually_lt_const
      (by norm_num : (1/2:ℝ) < 1))] with r hp he' hl hc hw
  apply hp
  rw [sampled, runSlope_on, hs]
  let t := runCenter (runIndex v r)
  change Real.exp (-(t*d)) < 1/100 at he'
  change Real.exp (-(t*d)) * runTrace j t - leadingWave j d t < 1/100 at hl
  change leadingWave j d t < -(1/20:ℝ) at hw
  change runReading j t - runTrace j t < 1 at hc
  have hneg : runTrace j t < -2 := by
    apply lt_of_mul_lt_mul_left _ (Real.exp_pos (-(t*d))).le
    linarith only [he',hl,hw]
  linarith only [hneg,hc]

theorem lowCostBlocks_iff_RH {F : ℕ → ℝ} (hf : ∀ n, 0 ≤ F n)
    (hpay : ∀ᶠ n : ℕ in atTop, sampled runReading n < -1 → 1/2 ≤ F n)
    (hfree : ∀ n, 0 ≤ sampled runReading n → sampled runReading (n+1) ≤ 1 → F n = 0) :
    (∃ᶠ j : ℕ in atTop, lowCostBlocks j F) ↔ RiemannHypothesis := by
  constructor
  · intro h
    by_contra hn
    have hd : 0 < maximalDisplacement := lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp hn))
    obtain ⟨i,hi,d,hd',⟨z,hz⟩,_⟩ := leading_above le_rfl hd
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    have hp := fixed_mode_above hm ((hd'.trans_eq he.symm).trans (rate_lt hi hm))
    obtain ⟨j,⟨V,hV,hv⟩,hj,hz',hr⟩ :=
      (h.and_eventually ((eventually_ge_atTop 11).and hp)).exists
    obtain ⟨B,hB,hg⟩ := source_mass_of_positive_rate hj hz' hr hf hpay
    have hsub : V ⊆ B := by
      intro v hmem
      by_contra hnot
      obtain ⟨_,hs,hw⟩ := hv v hmem
      obtain ⟨A,K,hAK⟩ := hg v hnot hs
      obtain ⟨a,N,ha,hN,hlt⟩ := hw A K
      exact hlt.not_ge (hAK a N ha hN)
    have hc := Finset.card_le_card hsub
    omega
  · intro h
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (5:ℕ)] with j hj
    refine ⟨(Finset.range (j+1)).image (testValuation j), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (testValuation_strictMono j).injective,
        Finset.card_range]
      omega
    intro v hmem
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hmem
    have hj' : 4 ≤ j := by omega
    obtain ⟨hv,hs⟩ := testValuation_spec hj' k
    refine ⟨hv,hs,?_⟩
    let w := testValuation j k
    have hz := runTrace_small hj' (maximalDisplacement_eq_zero_iff_RH.mpr h).le
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at hz
    have hl := (prime_comparison j hj').add hz
    rw [add_zero] at hl
    have ht := runCenter_tendsto.comp (runIndex_tendsto w)
    have hb := future_lag_band (e := 1) (D := 2) (by decide) (by decide)
      (by norm_num : (0:ℝ) < 1/2)
    have hzero : ∀ᶠ r : ℕ in atTop, F (runIndex w r) = 0 := by
      filter_upwards [ht.eventually (hl.eventually_const_lt (by norm_num : (0:ℝ) < 1/2)),
        (runIndex_tendsto w).eventually hb] with r hr hg
      have hsj : runSlope (runIndex w r) = j := (runSlope_on w r).trans hs
      apply hfree
      · rw [sampled,hsj]
        change 0 < runReading j (runCenter (runIndex w r)) -
          runTrace j (runCenter (runIndex w r)) + runTrace j (runCenter (runIndex w r)) at hr
        linarith only [hr]
      · have hu := (abs_lt.mp (hg (by omega) 1 (by decide))).2
        linarith only [hu]
    obtain ⟨R,hR⟩ := eventually_atTop.mp hzero
    intro A K
    refine ⟨A+R,K+1,by omega,by omega,?_⟩
    have he : (∑ i ∈ Finset.range (K+1), F (runIndex w (A+R+i))) = 0 :=
      Finset.sum_eq_zero fun i _ => hR _ (by omega)
    change (j:ℝ) * (∑ i ∈ Finset.range (K+1), F (runIndex w (A+R+i))) < ((K+1:ℕ):ℝ)
    rw [he,mul_zero]
    positivity

theorem clippedSource_iff_RH :
    (∃ᶠ j : ℕ in atTop, lowCostBlocks j clippedSource) ↔ RiemannHypothesis := by
  apply lowCostBlocks_iff_RH
  · intro n
    unfold clippedSource
    exact le_min (by norm_num) (le_max_left _ _)
  · filter_upwards with n hn
    apply le_min le_rfl
    exact (show (1/2:ℝ) ≤ -sampled runReading n by linarith only [hn]).trans (le_max_right _ _)
  · intro n hn _
    unfold clippedSource
    rw [max_eq_left (neg_nonpos.mpr hn), min_eq_right (by norm_num : (0:ℝ) ≤ 1/2)]

theorem unitRiseCost_iff_RH :
    (∃ᶠ j : ℕ in atTop, lowCostBlocks j unitRiseCost) ↔ RiemannHypothesis := by
  apply lowCostBlocks_iff_RH
  · intro n
    unfold unitRiseCost
    split <;> norm_num
  · filter_upwards [forcedRise_of_low (e := 1) (D := 2) (by decide) (by decide) 0] with n h hn
    have hf := h (by simpa only [mul_zero, Real.exp_zero] using hn)
    have hj := hf.2 1 (by decide)
    rw [mul_zero, Real.exp_zero] at hj
    rw [unitRiseCost, if_pos hj]
  · intro n hn hs
    rw [unitRiseCost, if_neg (by linarith only [hn,hs])]

#print axioms source_mass_of_positive_rate
#print axioms lowCostBlocks_iff_RH
#print axioms clippedSource_iff_RH
#print axioms unitRiseCost_iff_RH

end RiemannResearch.Analysis.PrimeRuns
