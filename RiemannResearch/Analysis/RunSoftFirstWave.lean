/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunSoftRealThresholds
import RiemannResearch.Analysis.RunSoftAbsorption
import RiemannResearch.Analysis.RunGaussianTrace
import RiemannResearch.Analysis.RunGaussianRemainder
import RiemannResearch.Analysis.GaussianPrimeCancellation
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunTransfer
import Mathlib.Tactic.FieldSimp
import RiemannResearch.Analysis.RunSoftStrip
import RiemannResearch.Analysis.RunAdaptiveHalf
import RiemannResearch.Analysis.RunJumpBias
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunSingleFifth
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.EndpointTransport
import Mathlib.Analysis.SpecificLimits.Normed
import RiemannResearch.Analysis.RunJumpBand
import RiemannResearch.Analysis.RunHalfFrequency
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The first zero and negative thresholds

At a negative threshold under RH, the statistic magnifies the decay of the
first zero. The resulting law differs from absorption at threshold zero.
The separation of the first zero uses the repository's verified bracket.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate XiFirstOrdinateCertificate
open RiemannResearch.Analysis.EndpointTransport

/-- A remainder after removing the full contribution of the first ordinate. -/
private theorem trace_first (hr : RiemannHypothesis) {j : ℕ} (hj : 0 < j)
    {h : ℝ} (hh : (j : ℝ) ≤ h) {ρ : ℂ} (hρ : cutoff 15 = {ρ}) :
    |fullRunTrace j h - heatPair j h ρ| ≤
      lineTraceCost 55 * Real.exp (-55 * (h / j)) := by
  classical
  have hm : ρ ∈ cutoff 15 := by rw [hρ]; simp
  have hx := mem_cutoff_iff_zeta.mp hm
  let z₀ : PositiveZero := ⟨ρ, hx.1, hx.2.1⟩
  let f (z : PositiveZero) := heatPair j h z.1
  let g (z : PositiveZero) := if z = z₀ then heatPair j h ρ else 0
  have hg : HasSum g (heatPair j h ρ) := hasSum_ite_eq z₀ (heatPair j h ρ)
  have ht : Summable (f - g) := (heatPair_summable hj hh).sub hg.summable
  have hs : fullRunTrace j h - heatPair j h ρ = ∑' z, (f - g) z := by
    change (∑' z, f z) - heatPair j h ρ = ∑' z, (f z - g z)
    rw [Summable.tsum_sub (show Summable f from heatPair_summable hj hh) hg.summable,
      hg.tsum_eq]
  rw [hs, ← Real.norm_eq_abs, lineTraceCost, gaussianZeroCost, mul_assoc, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum ?_
    (gaussianZeroWeight_summable.mul_right _))
  intro z
  by_cases hz : z = z₀
  · subst z
    change ‖heatPair j h ρ - g z₀‖ ≤ _
    rw [show g z₀ = heatPair j h ρ from if_pos rfl, sub_self, norm_zero]
    unfold gaussianZeroWeight
    positivity
  have hi : 15 < z.1.im := by
    by_contra! hle
    have hmem : z.1 ∈ cutoff 15 := mem_cutoff_iff_zeta.mpr ⟨z.2.1, z.2.2, hle⟩
    rw [hρ] at hmem
    exact hz (Subtype.ext (Finset.mem_singleton.mp hmem))
  simp only [Pi.sub_apply, f, g, if_neg hz, sub_zero]
  exact line_pair_bound hr hj hh z (by nlinarith only [hi])

def firstWaveCost := twoScaleCost + lineTraceCost 0 + lineTraceCost 55

theorem reading_first_wave (hr : RiemannHypothesis) {j : ℕ} (hj : 550 ≤ j)
    {h : ℝ} (hw : 4 ≤ h / (j : ℝ)) {ρ : ℂ} (hρ : cutoff 15 = {ρ}) :
    |runReading j h - 1 / 2 - heatPair j h ρ| ≤ firstWaveCost * Real.exp (-55 * (h / j)) := by
  have hj' : (550 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < (j : ℝ) := by linarith
  have hl := (le_div_iff₀ hp).mp hw
  have hh : 0 < h := by linarith
  have he : 55 * (h / j) ≤ h / 10 := by
    have he' := mul_le_mul_of_nonneg_right hj' (show 0 ≤ h / (j : ℝ) by positivity)
    rw [show (j : ℝ) * (h / j) = h by field_simp] at he'
    linarith
  have hm := (twoScaleTrace_exponential (by omega : 4 ≤ j) hw).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith : -h / 10 - 9 * (h / j) / 400 ≤ -55 * (h / j))) twoScaleCost_nonneg)
  have h₁ := trace_first hr (by omega : 0 < j) (by linarith : (j : ℝ) ≤ h) hρ
  have hd : ((2 * j : ℕ) : ℝ) ≤ h / 2 := by push_cast; linarith
  have h₂ := fullRunTrace_gap hr (r := 0) (fun z => by simpa using sq_nonneg z.1.im)
    (by omega) hd
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one] at h₂
  have h₃ : |squareTraceFactor j h * fullRunTrace (2 * j) (h / 2)| ≤
      lineTraceCost 0 * Real.exp (-55 * (h / j)) := by
    have hl' := squareTraceFactor_bounds (j := j) hh.le
    rw [abs_mul, abs_of_nonneg hl'.1, mul_comm (lineTraceCost 0)]
    exact mul_le_mul (hl'.2.trans (Real.exp_le_exp.mpr (by linarith))) h₂
      (abs_nonneg _) (Real.exp_pos _).le
  unfold twoScaleTrace at hm
  unfold firstWaveCost
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
    (abs_le.mp h₃).1, (abs_le.mp h₃).2, (abs_le.mp hm).1, (abs_le.mp hm).2]

private theorem center_double (n : ℕ) : runCenter n ≤ 2 * (n : ℝ) := by
  rw [runCenter, mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : Real.sqrt 2 / ((n.factorization 2 : ℝ) + 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (n.factorization 2)])
  linarith

theorem rise_first_wave_bound (hr : RiemannHypothesis) {j v : ℕ} (hj : 1100 ≤ j)
    (hv : 0 < v) (hs : 4 + (v + 1).factorization 2 = j) {ρ : ℂ} (hρ : cutoff 15 = {ρ}) :
    ∀ᶠ r : ℕ in atTop,
      |riseAt v r + heatPair j (runCenter (runIndex v r)) ρ| ≤
        (firstWaveCost + cancellationCost (2 / 5)) *
          Real.exp (-55 * (runCenter (runIndex v r) / j)) := by
  have ht : Tendsto (fun r => runIndex v r + 1) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_succ _) (runIndex_tendsto v)
  filter_upwards [(runBandwidth_tendsto.comp (runIndex_tendsto v)).eventually_ge_atTop 4,
    (runBandwidth_tendsto.comp ht).eventually_ge_atTop 4] with r hw hw'
  let n := runIndex v r
  have hodd : runSlope (n + 1) = 4 := by
    have hd : 2 ∣ n := dvd_mul_of_dvd_left (dvd_pow_self 2 hv.ne') _
    rw [runSlope, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ n + 1)]
    simp
  have hs' : runSlope n = j := (runSlope_on v r).trans hs
  change 4 ≤ runBandwidth n at hw
  change 4 ≤ runBandwidth (n + 1) at hw'
  rw [runBandwidth, hs'] at hw
  have hm := reading_first_wave hr (by omega : 550 ≤ j) hw hρ
  have hj' : (1100 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < (j : ℝ) := by linarith
  have he : -(2 / 5) * runBandwidth (n + 1) ≤ -55 * (runCenter n / j) := by
    rw [runBandwidth, hodd, Nat.cast_ofNat]
    have ha := mul_le_mul_of_nonneg_right hj' (show 0 ≤ runCenter n / (j : ℝ) by linarith)
    rw [show (j : ℝ) * (runCenter n / j) = runCenter n by field_simp] at ha
    have hb := le_runCenter (n + 1)
    rw [Nat.cast_succ] at hb
    linarith only [ha, hb, center_double n]
  have hn := (sampled_run_envelope hr hw').trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (cancellationCost_nonneg _))
  change |sampled runReading (n + 1) - sampled runReading n + heatPair j (runCenter n) ρ| ≤
    (firstWaveCost + cancellationCost (2 / 5)) * Real.exp (-55 * (runCenter n / j))
  rw [show sampled runReading n = runReading j (runCenter n) by rw [sampled, hs'], abs_le]
  constructor <;> linarith only [(abs_le.mp hm).1, (abs_le.mp hm).2, (abs_le.mp hn).1,
    (abs_le.mp hn).2]

theorem rise_first_wave_limit (hr : RiemannHypothesis) {j v : ℕ} (hj : 1100 ≤ j)
    (hv : 0 < v) (hs : 4 + (v + 1).factorization 2 = j) {ρ : ℂ}
    (hρ : cutoff 15 = {ρ}) (hβ : ρ.re = 1 / 2) :
    Tendsto (fun r => Real.exp (-(runCenter (runIndex v r) * rate j ρ)) *
      riseAt v r + wave j (runCenter (runIndex v r)) ρ) atTop (𝓝 0) := by
  have hm : ρ ∈ cutoff 15 := by rw [hρ]; simp
  obtain ⟨hl, hu⟩ := XiEvenGridZeroWindow.first_ordinate_bracket hm
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hp : 0 < rate j ρ + 55 / j := by
    rw [rate, hβ]
    field_simp
    nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 73 / 5 + ρ.im by linarith)]
  have hd := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((runCenter_tendsto.comp (runIndex_tendsto v)).atTop_mul_const hp)
  have ht := (tendsto_const_nhds (x := firstWaveCost + cancellationCost (2 / 5))).mul hd
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [rise_first_wave_bound hr hj hv hs hρ] with r hh
  let t := runCenter (runIndex v r)
  have h := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-(t * rate j ρ))).le
  rw [← abs_of_pos (Real.exp_pos (-(t * rate j ρ))), ← abs_mul] at h
  change |Real.exp (-(t * rate j ρ)) * riseAt v r + wave j t ρ| ≤
    (firstWaveCost + cancellationCost (2 / 5)) * Real.exp (-(t * (rate j ρ + 55 / j)))
  change |Real.exp (-(t * rate j ρ)) * (riseAt v r + heatPair j t ρ)| ≤
    |Real.exp (-(t * rate j ρ))| * ((firstWaveCost + cancellationCost (2 / 5)) *
      Real.exp (-55 * (t / j))) at h
  rw [heatPair, mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
    abs_of_pos (Real.exp_pos _), mul_left_comm (Real.exp _), ← Real.exp_add,
    show -(t * rate j ρ) + -55 * (t / j) = -(t * (rate j ρ + 55 / j)) by ring] at h
  exact h

/-- Above the first rate the continuous statistic is eventually exactly one.
At equality we retain the asymptotic lower bound 1 / 2 via an arbitrary ε. -/
theorem first_wave_transition (hr : RiemannHypothesis) {j : ℕ} (hj : 1100 ≤ j)
    {ρ : ℂ} (hρ : cutoff 15 = {ρ}) (hβ : ρ.re = 1 / 2) (hm : zeroMult ρ = 1)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) {d : ℝ} (hd : rate j ρ < d) :
    ∀ᶠ r : ℕ in atTop,
      1 / (2 + ε) ≤ softAt (testValuation j k) (rate j ρ) r ∧
      ∀ b ≥ d, softAt (testValuation j k) b r = 1 := by
  obtain ⟨hv, hs⟩ := testValuation_spec (by omega : 4 ≤ j) k
  let v := testValuation j k
  have ht := rise_first_wave_limit hr hj hv hs hρ hβ
  have hc := Real.tendsto_exp_atTop.comp
    ((runCenter_tendsto.comp (runIndex_tendsto v)).atTop_mul_const (sub_pos.mpr hd))
  filter_upwards [ht.eventually_lt_const he, hc.eventually_ge_atTop (2 + ε)] with r hn hx
  let t := runCenter (runIndex v r)
  have hcos : -2 ≤ wave j t ρ := by
    rw [wave, hm, Nat.cast_one]
    linarith only [Real.neg_one_le_cos (t * freq j ρ)]
  change Real.exp (-(t * rate j ρ)) * riseAt v r + wave j t ρ < ε at hn
  have hu : Real.exp (-(t * rate j ρ)) * riseAt v r ≤ 2 + ε := by linarith only [hcos, hn]
  constructor
  · exact one_div_le_one_div_of_le (zero_lt_one.trans_le (le_max_left _ _))
      (max_le (by linarith only [he]) hu)
  intro b hb
  apply softAt_one
  have hh : Real.exp (-(t * rate j ρ)) * riseAt v r ≤ Real.exp (t * (d - rate j ρ)) :=
    hu.trans hx
  rw [show t * (d - rate j ρ) = -(t * rate j ρ) + t * d by ring, Real.exp_add] at hh
  have ht' : 0 ≤ t := (Nat.cast_nonneg _).trans (le_runCenter _)
  exact (le_of_mul_le_mul_left hh (Real.exp_pos _)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb ht'))

/-- Even allowing k to depend on the slope, at most one slope ≥ 4 can
resonate with a fixed positive ordinate on the critical line. -/
theorem line_eventually_nonresonant {ρ : ℂ} (hi : 0 < ρ.im) (hβ : ρ.re = 1 / 2) :
    ∀ᶠ j : ℕ in atTop, ¬ rationalStep j ρ := by
  by_cases h : ∃ j, 4 ≤ j ∧ rationalStep j ρ
  · obtain ⟨i, h₁, h₂⟩ := h
    filter_upwards [eventually_gt_atTop i] with j hj
    exact fun h₃ => hj.ne (rationalStep_line_unique h₁ (by omega) hi hβ h₂ h₃)
  exact (eventually_ge_atTop (4 : ℕ)).mono fun j hj hr => h ⟨j, hj, hr⟩

theorem compact_below_first_rate (hr : RiemannHypothesis) {j : ℕ} (hj : 1100 ≤ j)
    {ρ : ℂ} (hρ : cutoff 15 = {ρ}) (hβ : ρ.re = 1 / 2) (hn : ¬ rationalStep j ρ)
    {K : Set ℝ} (hc : IsCompact K) (hs : K ⊆ Set.Iio (rate j ρ)) :
    CompactSoftLaw K j := by
  have hz : ρ ∈ cutoff 15 := by rw [hρ]; simp
  apply compact_of_frequencies hc hs
  intro k d hd
  obtain ⟨hk, hs'⟩ := testValuation_spec (by omega : 4 ≤ j) k
  exact frequency_of_scaled_wave (multiplicity_pos hz) (rise_first_wave_limit hr hj hk hs' hρ hβ)
    (Classical.byContradiction fun h => hn ⟨k, h⟩) hd

/-- Each fixed compact set of negative thresholds works at all sufficiently large slopes. -/
theorem negative_compact_RH (hr : RiemannHypothesis) {K : Set ℝ} (hc : IsCompact K)
    (hs : K ⊆ Set.Iio 0) : ∀ᶠ j in atTop, CompactSoftLaw K j := by
  rcases K.eq_empty_or_nonempty with h | h
  · subst K
    exact Eventually.of_forall fun _ _ _ _ =>
      Eventually.of_forall fun _ _ _ hd => (hd 0).elim
  obtain ⟨u, hu, hmax⟩ := hc.exists_isMaxOn h continuousOn_id
  obtain ⟨ρ, hρ, _, _, hβ, _⟩ := unique_first_ordinate
  have hz : ρ ∈ cutoff 15 := by rw [hρ]; simp
  have hgap : u < ρ.re - 1 / 2 := by rw [hβ, sub_self]; exact hs hu
  filter_upwards [eventually_ge_atTop (1100 : ℕ), fixed_mode_above hz hgap,
    line_eventually_nonresonant (mem_cutoff.mp hz).2.1 hβ] with j hj hv hn
  exact compact_below_first_rate hr hj hρ hβ hn hc (fun _ hx => lt_of_le_of_lt (hmax hx) hv.2)

/-- One exceptional set works simultaneously for all fixed compact sets below D.
At D = 0 it can be empty. -/
theorem all_real_compacts :
    ∃ E : ℕ → Prop,
      (∀ t : ℝ, stripPower maximalDisplacement < t → Summable (slopeWeight E t)) ∧
      (∀ K : Set ℝ, IsCompact K → K ⊆ Set.Iio maximalDisplacement →
        ∀ᶠ j in atTop, ¬ E j → CompactSoftLaw K j) := by
  rcases maximalDisplacement_nonneg.eq_or_lt with he | hp
  · refine ⟨fun _ => False, ?_, ?_⟩
    · intro t _
      have h : slopeWeight (fun _ => False) t = fun _ => (0 : ℝ) := by
        funext j
        exact if_neg id
      rw [h]
      exact summable_zero
    · intro K hc hs
      rw [← he] at hs
      exact (negative_compact_RH (maximalDisplacement_eq_zero_iff_RH.mp he.symm) hc hs).mono
        fun _ h _ => h
  · exact ⟨realJumpOutlier, fun _ ht => real_outlier_power hp ht,
      fun _ hc hs => real_compact_positive hc hs hp⟩


/-- Compactness cannot be replaced by the entire open half-line.
For each large slope a single subcritical threshold already gives a tail of ones. -/
theorem near_edge_absorption {j : ℕ} (hj : 1100 ≤ j) :
    ∃ d < maximalDisplacement, ∀ k, ∀ᶠ r in atTop, softAt (testValuation j k) d r = 1 := by
  have hp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  rcases maximalDisplacement_nonneg.eq_or_lt with he | hd
  · obtain ⟨ρ, hρ, hγ, _, hβ, hm⟩ := unique_first_ordinate
    have hneg : rate j ρ < maximalDisplacement := by
      rw [← he, rate, hβ, sub_self, zero_add]
      exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    obtain ⟨d, hd, hd'⟩ := exists_between hneg
    refine ⟨d, hd', fun k => ?_⟩
    have hr := maximalDisplacement_eq_zero_iff_RH.mp he.symm
    exact (first_wave_transition hr hj hρ hβ hm k zero_lt_one hd).mono
      (fun _ hh => hh.2 d le_rfl)
  · refine ⟨softEdge maximalDisplacement j, ?_, fun k => ?_⟩
    · have hh := displacement_at_most_half
      exact max_lt hd (sub_lt_self _ (div_pos (by nlinarith) (by positivity)))
    · exact (softEdge_absorption (by omega : 4 ≤ j) k (u := maximalDisplacement) le_rfl).mono
        fun _ hh => hh _ le_rfl

theorem not_uniform_below {j : ℕ} (hj : 1100 ≤ j) :
    ¬ CompactSoftLaw (Set.Iio maximalDisplacement) j := by
  intro h
  obtain ⟨d, hd, hk⟩ := near_edge_absorption hj
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hk 0)
  obtain ⟨N, hN, hp⟩ := ((h 0 (1 / 4) (by norm_num)).and (eventually_gt_atTop 0)).exists
  have ht := (hN a (fun _ => d) (fun _ => hd)).test (softSample_bounds _ _ _ _)
    (fun x => x) (fun _ _ => le_rfl)
  have he (i : ℕ) : softSample j 0 a (fun _ => d) i = 1 := ha (a + i) (by omega)
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at ht
  have hp' : (0 : ℝ) < N := by exact_mod_cast hp
  linarith only [(abs_le.mp ht).2, hp']

#print axioms not_uniform_below

#print axioms reading_first_wave
#print axioms rise_first_wave_limit
#print axioms negative_compact_RH
#print axioms all_real_compacts

end RiemannResearch.Analysis.PrimeRuns
