import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunSparseStrip
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunPrimeCriterion
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunVerifiedHeight
import RiemannResearch.Analysis.RunTrough
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# One-sided first differences on individual valuation classes

The index n = 2^v (2r+1), v > 0, is followed by a slope-four sample.
The two square corrections cancel. Thus the increment at n sees the
negative of the zero trace at n with an error tending to zero. All limits
in r fix v first. No uniformity in the slope or stride is assumed.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- Test only the rise leaving the even sample. -/
def riseAt (v r : ℕ) : ℝ :=
  runDifference 1 (sampled runReading) (runIndex v r)

theorem rise_trace_limit {v j : ℕ} (hv : 0 < v) (hj : 4 + (v + 1).factorization 2 = j) :
    Tendsto (fun r => riseAt v r + runTrace j (runCenter (runIndex v r))) atTop (𝓝 0) := by
  have hodd (r : ℕ) : runSlope (runIndex v r + 1) = 4 := by
    have hd : 2 ∣ runIndex v r :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 hv.ne') _
    rw [runSlope,Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ runIndex v r + 1)]
    simp
  have hsucc : Tendsto (fun r => runIndex v r + 1) atTop atTop := by
    apply tendsto_atTop_mono (fun r => Nat.le_succ (runIndex v r)) (runIndex_tendsto v)
  have ha := (prime_limit_of_checked (by norm_num) checkedBelow_evenGrid
    (j := 4) le_rfl (by norm_num)).comp (runCenter_tendsto.comp hsucc)
  have he := (prime_comparison j (by omega)).comp (runCenter_tendsto.comp (runIndex_tendsto v))
  have ht := ha.sub he
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards with r
  simp only [Function.comp_apply, riseAt, runDifference, sampled, hodd, runSlope_on, hj]
  ring

private theorem rise_scaled_error {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun r => Real.exp (-(runCenter (runIndex v r) * b)) *
      (riseAt v r + runTrace j (runCenter (runIndex v r)))) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hb with h | h
  · subst b
    simpa only [mul_zero, neg_zero, Real.exp_zero, one_mul] using rise_trace_limit hv hj
  · have ht := (runCenter_tendsto.comp (runIndex_tendsto v)).atTop_mul_const h
    have hl := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).mul (rise_trace_limit hv hj)
    rw [zero_mul] at hl
    exact hl

/-- Below a fixed exponent in every mode, even the absolute scaled rise
vanishes. Zero exponent is allowed. -/
theorem rise_small_of_rates {v j : ℕ} (hv : 0 < v) (hj : 4 + (v + 1).factorization 2 = j)
    {b : ℝ} (hb : 0 ≤ b) (hr : ∀ z ∈ modes j, rate j z < b) :
    Tendsto (fun r => Real.exp (-(runCenter (runIndex v r) * b)) * riseAt v r)
      atTop (𝓝 0) := by
  have hz : Tendsto (fun t : ℝ => Real.exp (-(t*b)) * runTrace j t) atTop (𝓝 0) := by
    simp_rw [runTrace_scaled]
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (modes j) (fun z h => mode_decay j z (hr z h))
  have ht := (rise_scaled_error hv hj hb).sub
    (hz.comp (runCenter_tendsto.comp (runIndex_tendsto v)))
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with r
  dsimp
  ring

/-- An unconditional exponent at every fixed slope. For j ≤ 202 take b = 0.
For larger slopes the admissible positive exponent approaches 1/2. -/
theorem prime_rise_small {v j : ℕ} (hv : 0 < v) (hj : 4 + (v + 1).factorization 2 = j)
    {b : ℝ} (hb : 0 ≤ b) (he : 2 * (j : ℝ) + 3 / 4 ≤ (1007 / 50 : ℝ) ^ 2 + 4 * (j : ℝ) * b) :
    Tendsto (fun r => Real.exp (-(runCenter (runIndex v r) * b)) * riseAt v r)
      atTop (𝓝 0) :=
  rise_small_of_rates hv hj hb (fun _ hz =>
    rate_lt_of_checked (by norm_num) checkedBelow_evenGrid (by omega) hb he hz)

private theorem rise_leaders {v j : ℕ} (hv : 0 < v) (hj : 4 + (v + 1).factorization 2 = j)
    {d : ℝ} (hd : 0 ≤ d) (hm : ∀ z ∈ modes j, rate j z ≤ d) :
    Tendsto (fun r => Real.exp (-(runCenter (runIndex v r) * d)) * riseAt v r +
      leadingWave j d (runCenter (runIndex v r))) atTop (𝓝 0) := by
  have ht := (rise_scaled_error hv hj hd).sub
    ((leaders_approx hm).comp (runCenter_tendsto.comp (runIndex_tendsto v)))
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with r
  dsimp
  ring

/-- Even equality of a mode rate with the tested exponent forces strict
upward violations. At most j valuations need to be removed. -/
theorem rise_gaps_of_mode {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hb : 0 ≤ b)
    {z : ℂ} (hz : z ∈ modes j) (hr : b ≤ rate j z) :
    ∃ B : Finset ℕ, B.card ≤ j ∧ ∀ v ∉ B, 0 < v → 4 + (v + 1).factorization 2 = j →
      BoundedGaps (fun r => Real.exp (runCenter (runIndex v r) * b) < riseAt v r) := by
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image (modes j) (rate j) ⟨z,hz⟩
  let d := rate j u
  have hd : b ≤ d := hr.trans (hm z hz)
  have hne : (leaders j d).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨B,hB,hg⟩ := leading_troughs hj hne
  refine ⟨B,hB.trans (leading_test_budget hj (hb.trans hd)),fun v hnot hv hs => ?_⟩
  apply (hg v hnot).eventually_mono
  have hl := rise_leaders hv hs (hb.trans hd) hm
  filter_upwards [hl.eventually_const_lt (by norm_num : -(1 / 3 : ℝ) < 0)] with r h₁ hwave
  let t := runCenter (runIndex v r)
  have hlow : -(1/3) < Real.exp (-(t*d)) * riseAt v r + leadingWave j d t := h₁
  have ht : 0 ≤ t := (Nat.cast_nonneg _).trans (le_runCenter _)
  have hsmall : Real.exp (-(t*d)) * Real.exp (t*b) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith only [mul_le_mul_of_nonneg_left hd ht]
  apply lt_of_mul_lt_mul_left _ (Real.exp_pos (-(t*d))).le
  change Real.exp (-(t*d)) * Real.exp (t*b) < Real.exp (-(t*d)) * riseAt v r
  change leadingWave j d t < -(4 / 3) at hwave
  linarith only [hlow,hsmall,hwave]

/-- A deterministic list of valuations. Starting the inner odd parameter
at three instead of one keeps even the slope-four valuations positive. -/
def testValuation (j k : ℕ) : ℕ := runIndex (j - 4) (k + 1) - 1

theorem testValuation_spec {j : ℕ} (hj : 4 ≤ j) (k : ℕ) :
    0 < testValuation j k ∧ 4 + (testValuation j k + 1).factorization 2 = j := by
  have hl := runIndex_lower (j - 4) (k + 1)
  unfold testValuation
  refine ⟨by omega, ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ runIndex (j - 4) (k + 1)),runIndex_factorization]
  omega

theorem testValuation_strictMono (j : ℕ) : StrictMono (testValuation j) := by
  intro a b hab
  have hl := runIndex_lower (j - 4) (a+1)
  have hi : runIndex (j - 4) (a+1) < runIndex (j - 4) (b+1) :=
    Nat.mul_lt_mul_of_pos_left (by omega : 2*(a+1)+1 < 2*(b+1)+1) (by positivity)
  unfold testValuation
  omega

/-- At slope j, use exactly j+1 prescribed progressions of even indices.
The selected intervals can be chosen separately for each progression. -/
def SparseRises (j : ℕ) (b : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ j →
    let v := testValuation j k
    SparseIntervals (fun r => Real.exp (runCenter (runIndex v r) * b) < riseAt v r)

theorem sparse_rises_iff_rates {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hb : 0 ≤ b) :
    SparseRises j b ↔ ∀ z ∈ modes j, rate j z < b := by
  constructor
  · intro hs z hz
    by_contra! h
    obtain ⟨B,hB,hg⟩ := rise_gaps_of_mode hj hb hz h
    have hex : ∃ k : ℕ, k ≤ j ∧ testValuation j k ∉ B := by
      by_contra! hall
      have hsub : (Finset.range (j+1)).image (testValuation j) ⊆ B := by
        intro v hv
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
        exact hall k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (testValuation_strictMono j).injective,
        Finset.card_range] at hc
      omega
    obtain ⟨k,hk,hn⟩ := hex
    obtain ⟨hv,hv'⟩ := testValuation_spec hj k
    exact gaps_not_long (hg _ hn hv hv') (longRuns_iff_sparse_intervals.mpr (hs k hk))
  · intro hm k _
    obtain ⟨hv,hs⟩ := testValuation_spec hj k
    apply longRuns_iff_sparse_intervals.mp
    obtain ⟨A,hA⟩ := eventually_atTop.mp
      ((rise_small_of_rates hv hs hb hm).eventually_lt_const zero_lt_one)
    intro L
    refine ⟨A,fun r hr _ => not_lt.mpr ?_⟩
    have h := hA r hr
    rw [Real.exp_neg, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _), one_mul] at h
    exact h.le

/-- The relaxed test with threshold exp(H_n / j) is discharged through
slope 204 using only the certified height window. -/
theorem sparse_rises_through_204 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 204) :
    SparseRises j (1 / (j : ℝ)) := by
  have hp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have h : (j : ℝ) ≤ 204 := by exact_mod_cast hu
  have hb : 0 ≤ 1 / (j : ℝ) := by positivity
  apply (sparse_rises_iff_rates hj hb).mpr
  intro z hz
  apply rate_lt_of_checked (by norm_num) checkedBelow_evenGrid hj hb _ hz
  rw [mul_assoc, one_div, mul_inv_cancel₀ hp.ne']
  linarith only [h]

/-- One successful relaxed slope test forces strictly negative rates
for a whole prefix of smaller slopes. The gain 101 comes from the
internally proved height window, with no external zero table. -/
theorem SparseRises.lower_rate {j : ℕ} (hj : 4 ≤ j) (hs : SparseRises j (1 / (j : ℝ)))
    {i : ℕ} (hi : 4 ≤ i) (hij : 102 * i ≤ 101 * j)
    {z : ℂ} (hz : z ∈ modes i) : rate i z < 0 := by
  have hip : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hij' : 102 * (i : ℝ) ≤ 101 * j := by exact_mod_cast hij
  obtain ⟨hz₀,hpos,hu⟩ := mem_cutoff.mp hz
  have hzj : z ∈ modes j := mem_cutoff.mpr
    ⟨hz₀,hpos,hu.trans (by linarith only [hij',hip])⟩
  have hupr := (sparse_rises_iff_rates hj (by positivity : 0 ≤ 1 / (j : ℝ))).mp hs z hzj
  by_contra! h
  have hδ := h.trans_lt (rate_lt hi hz)
  have hγ : 1007 / 50 ≤ z.im := by
    by_contra! hlt
    rw [checkedBelow_evenGrid z hz₀ hpos hlt, sub_self] at hδ
    exact lt_irrefl _ hδ
  have hsq : 404 < z.im^2 + 1/4 - z.re^2 := by
    obtain ⟨_,hl,hr⟩ := hz₀
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1007/50) hγ 2,
      mul_pos (sub_pos.mpr hr) (show 0 < 1 + z.re by positivity)]
  unfold rate at h hupr
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4 * (i:ℝ))] at h
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity : 0 < 4 * (j:ℝ)),
    sub_mul] at hupr
  have hcancel : 1 / (j:ℝ) * (4 * (j:ℝ)) = 4 := by
    rw [mul_comm 4, ← mul_assoc, div_mul_cancel₀ _ hjp.ne', one_mul]
  rw [hcancel] at hupr
  have hl : 101 < (i:ℝ) * (z.re-1/2) := by linarith only [hsq,h]
  have hm := mul_le_mul_of_nonneg_right hij' hδ.le
  linarith only [hl,hm,h,hupr]

/-- Quantitative return to the original first difference. The hypothesis
only tests j+1 progressions at the larger threshold exp(H_n / j). -/
theorem SparseRises.rise_count {j : ℕ} (hj : 4 ≤ j) (hs : SparseRises j (1 / (j : ℝ)))
    (e : ℕ) (he : 102 * (3 + e) ≤ 101 * j) {C : ℝ} (hC : 0 < C) :
    ∃ A : ℕ, ∀ a L : ℕ, runCount (fun n => C < runDifference 1 (sampled runReading) n) a L ≤
      A + ((L+1) / (2 ^ (2 ^ e - 1)) + 1) := by
  apply rise_count_of_limits e _ hC
  intro i hi hu
  exact prime_limit_of_neg_rates hi (fun _ hz => hs.lower_rate hj hi (by omega) hz)

/-- Closed strip detection from one-sided increments leaving even samples.
The exponential slack may depend on the slope and approach b from above. -/
theorem sparse_rises_iff_strip {b : ℝ} (hb : 0 ≤ b) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝 b)) (hlo : ∀ᶠ j in atTop, b ≤ β j) :
    (∃ᶠ j : ℕ in atTop, SparseRises j (β j)) ↔ maximalDisplacement ≤ b := by
  constructor
  · intro hs
    by_contra! hd
    obtain ⟨j,hj,d,hd',⟨z,hz⟩,_⟩ := leading_above hb hd
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    have hgap : b < z.re - 1/2 := (hd'.trans_eq he.symm).trans (rate_lt hj hm)
    obtain ⟨c,hc,hc'⟩ := exists_between hgap
    have hf := fixed_mode_above hm hc'
    obtain ⟨k,hk,h4,hl,hu,hm',hr⟩ := (hs.and_eventually
      ((eventually_ge_atTop 4).and (hlo.and ((hβ.eventually_lt_const hc).and hf)))).exists
    exact hr.not_ge (((sparse_rises_iff_rates h4 (hb.trans hl)).mp hk _ hm').trans hu).le
  · intro hd
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop 4,hlo] with j hj h
    apply (sparse_rises_iff_rates hj (hb.trans h)).mpr
    intro z hz
    exact (rate_lt hj hz).trans_le ((le_abs_self _).trans
      ((displacement_le_maximal hz).trans (hd.trans h)))

/-- Allow the threshold exp(H_n / j) on an arbitrarily thin cofinal
choice of slopes. No comparison with an absolute level is required. -/
theorem sparse_rises_iff_RH :
    (∃ᶠ j : ℕ in atTop, SparseRises j (1 / (j : ℝ))) ↔ RiemannHypothesis := by
  have ht : Tendsto (fun j : ℕ => 1 / (j : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  rw [sparse_rises_iff_strip le_rfl ht (Eventually.of_forall fun j => by positivity),
    ← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => le_antisymm h maximalDisplacement_nonneg, fun h => h.le⟩

#print axioms rise_trace_limit
#print axioms prime_rise_small
#print axioms rise_gaps_of_mode
#print axioms sparse_rises_iff_rates
#print axioms sparse_rises_through_204
#print axioms SparseRises.rise_count
#print axioms sparse_rises_iff_strip
#print axioms sparse_rises_iff_RH

end RiemannResearch.Analysis.PrimeRuns
