import RiemannResearch.Analysis.RunWave
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunPrimeReading

/-!
# Consecutive prime inequalities from fixed-slope comparisons

Only a separate comparison for each fixed integral slope is needed.
A growing interval can be placed where only finitely many slopes occur.
Conversely an off-line zero gives a *fixed* slope with a positive leading
rate. Both signs then occur at bounded gaps. The unconditional assertions
for the zero trace and the conditional transfer to primes are separate.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

def FixedComparison (P : ℕ → ℝ → ℝ) : Prop :=
  ∀ j : ℕ, 4 ≤ j → Tendsto (fun t => P j t - runTrace j t) atTop (𝓝 (1/2))

def sampled (P : ℕ → ℝ → ℝ) (n : ℕ) := P (runSlope n) (runCenter n)

def correctedTrace (j : ℕ) (t : ℝ) := runTrace j t + 1 / 2

theorem correctedTrace_comparison : FixedComparison correctedTrace := by
  intro j _
  simp only [correctedTrace,add_sub_cancel_left]
  exact tendsto_const_nhds

theorem longRuns_fixed {p : ℕ → ℝ → Prop}
    (h : ∀ j : ℕ, 4 ≤ j → ∀ᶠ t : ℝ in atTop, p j t) :
    LongRuns (fun n => p (runSlope n) (runCenter n)) := by
  intro L
  have hfixed : ∀ᶠ n : ℕ in atTop, ∀ j : ↥(Finset.Icc 4 (L+4)), p j.1 (runCenter n) :=
    Filter.eventually_all.mpr fun j =>
      runCenter_tendsto.eventually (h j.1 (Finset.mem_Icc.mp j.2).1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hfixed
  obtain ⟨a,ha,hb⟩ := bounded_slopes_run L N
  exact ⟨a,fun n hn hm => hN n (ha.trans hn) ⟨runSlope n, Finset.mem_Icc.mpr
    ⟨runSlope_ge n,hb n hn hm⟩⟩⟩

private theorem decay {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ => Real.exp (-(t*b))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hb)

private theorem sampled_leading {P : ℕ → ℝ → ℝ} (hp : FixedComparison P)
    {j : ℕ} (hj : 4 ≤ j) {d : ℝ} (hd : 0 < d) (hm : ∀ z ∈ modes j, rate j z ≤ d) :
    Tendsto (fun t : ℝ => Real.exp (-(t*d)) * P j t - leadingWave j d t) atTop (𝓝 0) := by
  have hx := ((decay hd).mul (hp j hj)).add (leaders_approx hm)
  rw [zero_mul,zero_add] at hx
  apply hx.congr'
  exact Eventually.of_forall fun t => by dsimp; ring

theorem both_gaps {P : ℕ → ℝ → ℝ} (hp : FixedComparison P)
    {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    BoundedGaps (fun n => sampled P n < -Real.exp (runCenter n * b)) ∧
    BoundedGaps (fun n => Real.exp (runCenter n * b) < sampled P n) := by
  obtain ⟨j,hj,d,hd',hne,hm⟩ := leading_above hb hd
  obtain ⟨v,hv,ε,hε,L,hL⟩ := waves_both hj hne
  have hh := sampled_leading hp hj (hb.trans_lt hd') hm
  have hlim : ∀ᶠ r : ℕ in atTop,
      let t := runCenter (runIndex v r)
      (leadingWave j d t < -ε → sampled P (runIndex v r) < -Real.exp (t*b)) ∧
      (ε < leadingWave j d t → Real.exp (t*b) < sampled P (runIndex v r)) := by
    have ht := runCenter_tendsto.comp (runIndex_tendsto v)
    have he : 0 < ε / 2 := by positivity
    filter_upwards [ht.eventually (hh.eventually_lt_const he),
      ht.eventually (hh.eventually_const_lt (neg_lt_zero.mpr he)),
      ht.eventually ((decay (sub_pos.mpr hd')).eventually_lt_const he)] with r h₁ h₂ h₃
    let t := runCenter (runIndex v r)
    have hs : sampled P (runIndex v r) = P j t := by
      rw [sampled,runSlope_on,hv]
    have hl : Real.exp (-(t*d)) * P j t - leadingWave j d t < ε / 2 := h₁
    have hu : -(ε/2) < Real.exp (-(t*d)) * P j t - leadingWave j d t := h₂
    have hx : Real.exp (-(t*d)) * Real.exp (t*b) < ε/2 := by
      rw [← Real.exp_add,show -(t*d)+t*b = -(t*(d-b)) by ring]
      exact h₃
    dsimp only
    rw [hs]
    constructor
    · intro hw
      apply lt_of_mul_lt_mul_left _ (Real.exp_pos (-(t*d))).le
      rw [mul_neg]
      linarith only [hw,hl,hx]
    · intro hw
      apply lt_of_mul_lt_mul_left _ (Real.exp_pos (-(t*d))).le
      linarith only [hw,hu,hx]
  have hl : BoundedGaps (fun r => leadingWave j d (runCenter (runIndex v r)) < -ε) :=
    ⟨L,fun a => (hL a).1⟩
  have hu : BoundedGaps (fun r => ε < leadingWave j d (runCenter (runIndex v r))) :=
    ⟨L,fun a => (hL a).2⟩
  exact ⟨lift_gaps (v := v) (hl.eventually_mono (hlim.mono fun _ hh => hh.1)),
    lift_gaps (v := v) (hu.eventually_mono (hlim.mono fun _ hh => hh.2))⟩

theorem longRuns_nonneg_iff_RH {P : ℕ → ℝ → ℝ} (hp : FixedComparison P) :
    LongRuns (fun n => 0 ≤ sampled P n) ↔ RiemannHypothesis := by
  constructor
  · intro h
    by_contra hn
    have hd : 0 < maximalDisplacement := lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp hn))
    apply gaps_not_long (both_gaps hp (le_refl 0) hd).1
    intro L
    obtain ⟨a,ha⟩ := h L
    exact ⟨a,fun n hl hu => not_lt.mpr
      ((neg_nonpos.mpr (Real.exp_pos _).le).trans (ha n hl hu))⟩
  · intro h
    apply longRuns_fixed (p := fun j t => 0 ≤ P j t)
    intro j hj
    have hz := runTrace_small hj (maximalDisplacement_eq_zero_iff_RH.mpr h).le
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at hz
    have hl := (hp j hj).add hz
    rw [add_zero] at hl
    filter_upwards [hl.eventually_const_lt (by norm_num : (0:ℝ) < 1/2)] with t ht
    linarith only [ht]

theorem longRuns_lower_iff_strip {P : ℕ → ℝ → ℝ} (hp : FixedComparison P)
    {b : ℝ} (hb : 0 ≤ b) :
    LongRuns (fun n => -Real.exp (runCenter n * b) ≤ sampled P n) ↔ maximalDisplacement ≤ b := by
  constructor
  · intro h
    by_contra! hd
    apply gaps_not_long (both_gaps hp hb hd).1
    simpa only [not_lt] using h
  · intro hd
    apply longRuns_fixed (p := fun j t => -Real.exp (t*b) ≤ P j t)
    intro j hj
    have hz := runTrace_small hj hd
    filter_upwards [hz.eventually_const_lt (by norm_num : (-1:ℝ) < 0),
      (hp j hj).eventually_const_lt (by norm_num : (0:ℝ) < 1/2)] with t ht he
    rw [Real.exp_neg, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)] at ht
    linarith only [ht,he]

theorem longRuns_correctedTrace_iff_RH :
    LongRuns (fun n => 0 ≤ sampled correctedTrace n) ↔ RiemannHypothesis :=
  longRuns_nonneg_iff_RH correctedTrace_comparison

theorem longRuns_prime_iff_RH (hp : FixedComparison runReading) :
    LongRuns (fun n => runPrimeSum (runSlope n) (runCenter n) ≤
      runMain (runSlope n) (runCenter n)) ↔ RiemannHypothesis := by
  simpa only [sampled,runReading_nonneg_iff] using longRuns_nonneg_iff_RH hp

theorem sparse_prime_overshoots_iff_RH (hp : FixedComparison runReading) :
    (∀ ε : ℝ, 0 < ε → ∀ A K : ℕ, ∃ a N : ℕ, A ≤ a ∧ K < N ∧
      runFraction (fun n => runMain (runSlope n) (runCenter n) <
        runPrimeSum (runSlope n) (runCenter n)) a N < ε) ↔ RiemannHypothesis := by
  rw [← longRuns_iff_sparse_intervals]
  simpa only [not_lt] using longRuns_prime_iff_RH hp

#print axioms longRuns_correctedTrace_iff_RH
#print axioms longRuns_prime_iff_RH
#print axioms sparse_prime_overshoots_iff_RH
#print axioms longRuns_lower_iff_strip

end RiemannResearch.Analysis.PrimeRuns
