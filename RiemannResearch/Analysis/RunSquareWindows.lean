import RiemannResearch.Analysis.RunRiseDensity
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.HalfStepAlias
import RiemannResearch.Analysis.RunRiseGenerating
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunRiseRadius
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunVerifiedHeight
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Finite windows of upward prime increments on square slopes

Both edges adjacent to a sampled even index are tested from above. The
two odd neighbors have slope four. At each fixed slope, a finite window
repeated arbitrarily late suffices for finite exponential sum isolation.
No uniform estimate on the starting index is required.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate MontgomeryFormFactor

/-- Both forward differences incident to n are at most one. -/
def adjacentRises (n : ℕ) : Prop :=
  sampled runReading n - sampled runReading (n-1) ≤ 1 ∧
  sampled runReading (n+1) - sampled runReading n ≤ 1

/-- All offsets refer to one and the same progression, in progression units. -/
def riseWindows (v L : ℕ) : Prop :=
  ∀ A : ℕ, ∃ a : ℕ, A ≤ a ∧ ∀ k < L, adjacentRises (runIndex v (a+k))

/-- Both incident increments use the same even center in the tolerance.
The constant can depend on the progression, but not on the start. -/
def expRiseWindows (v L : ℕ) (d : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∃ a : ℕ, A ≤ a ∧ ∀ k < L,
    let n := runIndex v (a + k)
    let E := C * Real.exp (runCenter n * d)
    sampled runReading n - sampled runReading (n-1) ≤ E ∧
      sampled runReading (n+1) - sampled runReading n ≤ E

theorem riseWindows.to_exp {v L : ℕ} (h : riseWindows v L) :
    expRiseWindows v L 0 := by
  refine ⟨1, one_pos, ?_⟩
  simpa only [mul_zero, Real.exp_zero, one_mul, adjacentRises] using
    (show ∀ A : ℕ, ∃ a : ℕ, A ≤ a ∧ ∀ k < L, adjacentRises (runIndex v (a+k)) from h)

theorem eventually_odd_difference {v : ℕ} (hv : 0 < v) :
    ∀ᶠ r : ℕ in atTop,
      let n := runIndex v r
      |sampled runReading (n+1) - sampled runReading (n-1)| ≤ 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (band_of_checked (by norm_num) checkedBelow_evenGrid
    (J := 4) (by norm_num) (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [(runIndex_tendsto v).eventually (eventually_ge_atTop (N+1))] with r hr
  let n := runIndex v r
  have he : 2 ∣ n := dvd_mul_of_dvd_left (dvd_pow_self 2 hv.ne') _
  have hl : N+1 ≤ n := hr
  have h4 (i : ℕ) (ho : ¬ 2 ∣ i) : runSlope i ≤ 4 := by
    simp [runSlope, Nat.factorization_eq_zero_of_not_dvd ho]
  have ha := abs_lt.mp (hN (n-1) (by omega) (h4 _ (by omega)))
  have hb := abs_lt.mp (hN (n+1) (by omega) (h4 _ (by omega)))
  change |sampled runReading (n+1) - sampled runReading (n-1)| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem exp_center_one_le (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    1 ≤ Real.exp (runCenter n * d) :=
  Real.one_le_exp_iff.mpr (mul_nonneg ((Nat.cast_nonneg n).trans (le_runCenter n)) hd)

private theorem windows_of_scaled_bound {v : ℕ} (hv : 0 < v) {d : ℝ} (hd : 0 ≤ d)
    {C : ℝ} (hc : 0 < C)
    (h : ∀ᶠ r : ℕ in atTop, |Real.exp (-(runCenter (runIndex v r) * d)) * riseAt v r| < C)
    (L : ℕ) : expRiseWindows v L d := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_odd_difference hv))
  refine ⟨C+1, by positivity, fun A => ⟨A+N, by omega, ?_⟩⟩
  intro k _
  let r := A+N+k
  let n := runIndex v r
  obtain ⟨hl,ho⟩ := hN r (by unfold r; omega)
  change |Real.exp (-(runCenter n * d)) * riseAt v r| < C at hl
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _),
    mul_comm _ C] at hl
  change |sampled runReading (n+1) - sampled runReading n| < C * Real.exp (runCenter n * d) at hl
  change |sampled runReading (n+1) - sampled runReading (n-1)| ≤ 1 at ho
  change sampled runReading n - sampled runReading (n-1) ≤ (C+1) * Real.exp (runCenter n * d) ∧
    sampled runReading (n+1) - sampled runReading n ≤ (C+1) * Real.exp (runCenter n * d)
  obtain ⟨hl₁,hl₂⟩ := abs_lt.mp hl
  have := exp_center_one_le n hd
  constructor <;> linarith [(abs_le.mp ho).2]

/-- A vanishing scaled outgoing increment controls the incoming one as well. -/
theorem expRiseWindows_of_small {v : ℕ} (hv : 0 < v) {d : ℝ} (hd : 0 ≤ d)
    (h : Tendsto (fun r => Real.exp (-(runCenter (runIndex v r) * d)) * riseAt v r)
      atTop (𝓝 0)) (L : ℕ) : expRiseWindows v L d := by
  have hs := h.abs
  rw [abs_zero] at hs
  exact windows_of_scaled_bound hv hd one_pos (hs.eventually_lt_const one_pos) L

/-- At equality a fixed multiplicative constant absorbs every leading mode. -/
theorem expRiseWindows_of_le_rates {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) {d : ℝ} (hd : 0 ≤ d)
    (hr : ∀ z ∈ modes j, rate j z ≤ d) (L : ℕ) : expRiseWindows v L d := by
  let C := ∑ z ∈ modes j, 2 * (zeroMult z : ℝ)
  have hc : 0 ≤ C := by unfold C; positivity
  refine windows_of_scaled_bound hv hd (show 0 < C+1 by linarith) ?_ L
  have h := (rise_trace_limit hv hj).abs
  rw [abs_zero] at h
  filter_upwards [h.eventually_lt_const one_pos] with r he
  let t := runCenter (runIndex v r)
  have ht : 0 ≤ t := (Nat.cast_nonneg _).trans (le_runCenter _)
  have hb : |Real.exp (-(t*d)) * runTrace j t| ≤ C := by
    rw [runTrace_scaled]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro z hz
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have he' := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht
      (sub_nonpos.mpr (hr z hz)))
    apply (mul_le_of_le_one_left (abs_nonneg _) he').trans
    unfold wave
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(zeroMult z:ℝ))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have ha : |Real.exp (-(t*d)) * (riseAt v r + runTrace j t)| < 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg ht hd)))).trans_lt he
  rw [mul_add] at ha
  change |Real.exp (-(t*d)) * riseAt v r| < C+1
  rw [abs_lt] at ha ⊢
  rw [abs_le] at hb
  constructor <;> linarith

open scoped Classical in
def growingModes (j : ℕ) := (signedModes j).filter (fun i => 0 < rate j i.1)

/-- At a positive exponent only modes at or above that exponent require isolation. -/
theorem expRiseWindows.term_test_at {v j L : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (hL : ((signedModes j).filter (fun i => b ≤ rate j i.1)).card ≤ L)
    (hw : expRiseWindows v L d) :
    Tendsto (riseCoeff v b) atTop (𝓝 0) := by
  classical
  have hb := hd.trans_lt hdb
  obtain ⟨C,hC,hw⟩ := hw
  choose a ha hgood using hw
  have h0 := (runCenter_tendsto.comp (runIndex_tendsto v)).atTop_mul_const hb
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp h0
  have he : Tendsto (riseError j v b) atTop (𝓝 0) := by
    have h := ht.mul (rise_trace_limit hv hj)
    rw [zero_mul] at h
    have h' := (Complex.continuous_ofReal.tendsto _).comp h
    rw [Complex.ofReal_zero] at h'
    exact h'
  let R := (signedModes j).filter (fun i => ¬ b ≤ rate j i.1)
  let term := fun (r : ℕ) i => riseAmplitude j v b i * riseRatio j v b i ^ r
  have hr : Tendsto (fun r : ℕ => ∑ i ∈ R, term r i) atTop (𝓝 0) := by
    have ht' (i) (hi : i ∈ R) : Tendsto (fun r : ℕ => term r i) atTop (𝓝 0) := by
      have hq : ‖riseRatio j v b i‖ < 1 := by
        rw [riseRatio_norm, Real.exp_lt_one_iff]
        exact mul_neg_of_pos_of_neg (stride_pos v)
          (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hi).2))
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul (riseAmplitude j v b i)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum R ht'
  have splitSum (r : ℕ) : riseCoeff v b r = riseError j v b r +
      ((∑ i ∈ (signedModes j).filter (fun i => b ≤ rate j i.1), term r i) + ∑ i ∈ R, term r i) := by
    rw [riseCoeff_eq j]
    congr 1
    exact (Finset.sum_filter_add_sum_filter_not (signedModes j)
      (fun i => b ≤ rate j i.1) (term r)).symm
  have hs : Tendsto (fun r : ℕ => ∑ i ∈ (signedModes j).filter (fun i => b ≤ rate j i.1),
      riseAmplitude j v b i * riseRatio j v b i ^ r) atTop (𝓝 0) := by
    apply HalfStepAlias.tendsto_of_windows _ _ _ (a := a)
    intro k hk
    have hu : Tendsto (fun m : ℕ => a m + k) atTop atTop :=
      tendsto_atTop_mono (fun m => (ha m).trans (Nat.le_add_right _ _)) tendsto_id
    have hc : Tendsto (fun m : ℕ => riseCoeff v b (a m + k)) atTop (𝓝 0) := by
      have ht' := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((runCenter_tendsto.comp (runIndex_tendsto v)).atTop_mul_const (sub_pos.mpr hdb))
      have hl := (ht'.comp hu).mul_const (C+1)
      rw [zero_mul] at hl
      apply squeeze_zero_norm' _ hl
      filter_upwards [hu.eventually (eventually_odd_difference hv)] with m hm
      let n := runIndex v (a m + k)
      obtain ⟨h₁,h₂⟩ := hgood m k (hk.trans_le hL)
      change |sampled runReading (n+1) - sampled runReading (n-1)| ≤ 1 at hm
      change sampled runReading n - sampled runReading (n-1) ≤ C * Real.exp (runCenter n * d) at h₁
      change sampled runReading (n+1) - sampled runReading n ≤ C * Real.exp (runCenter n * d) at h₂
      have hbound : |riseAt v (a m + k)| ≤ Real.exp (runCenter n * d) * (C+1) := by
        change |sampled runReading (n+1) - sampled runReading n| ≤ _
        apply abs_le.mpr
        constructor <;> linarith [exp_center_one_le n hd, (abs_le.mp hm).1]
      rw [riseCoeff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      apply (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le).trans_eq
      change Real.exp (-(runCenter n * b)) * (Real.exp (runCenter n * d) * (C+1)) =
        Real.exp (-(runCenter n * (b-d))) * (C+1)
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
    have hd := (hc.sub (he.comp hu)).sub (hr.comp hu)
    rw [sub_zero, sub_zero] at hd
    apply hd.congr'
    filter_upwards with m
    simp only [splitSum, Function.comp_apply, add_sub_cancel_left, add_sub_cancel_right, term]
  have h := he.add (hs.add hr)
  rw [add_zero, add_zero] at h
  exact h.congr' (Eventually.of_forall fun r => (splitSum r).symm)

/-- At a positive exponent only modes at or above that exponent require isolation. -/
theorem riseWindows.term_test_at {v j L : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) {b : ℝ} (hb : 0 < b)
    (hL : ((signedModes j).filter (fun i => b ≤ rate j i.1)).card ≤ L)
    (hw : riseWindows v L) :
    Tendsto (riseCoeff v b) atTop (𝓝 0) := by
  exact expRiseWindows.term_test_at hv hj le_rfl hb hL hw.to_exp

/-- Fixed-length blocks test all modes, including ones hidden by faster modes. -/
theorem riseWindows.term_test {v j L : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) (hL : (growingModes j).card ≤ L)
    (hw : riseWindows v L) {b : ℝ} (hb : 0 < b) :
    Tendsto (riseCoeff v b) atTop (𝓝 0) := by
  refine riseWindows.term_test_at hv hj hb ?_ hw
  refine le_trans (Finset.card_le_card ?_) hL
  intro i hi
  obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm,hb.trans_le hr⟩

/-- A square slope m² needs only order m log m consecutive offsets.
The ceiling bound depends on m alone. -/
def squareWindowLength (m : ℕ) : ℕ :=
  ⌈(2 / 3 : ℝ) * m * Real.log (2 * m)⌉₊

theorem growingModes_square_bound :
    ∀ᶠ m : ℕ in atTop, (growingModes (m^2)).card ≤ squareWindowLength m := by
  classical
  have ht : Tendsto (fun m : ℕ => 2 * (m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have hc := eventually_count_le_log_of_lt (c := 1/6)
    (by rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith [Real.pi_gt_three])
  filter_upwards [ht.eventually hc, eventually_ge_atTop (2:ℕ)] with m hm h2
  have hs : growingModes (m^2) ⊆ (cutoff (2 * (m:ℝ))) ×ˢ (Finset.univ : Finset Bool) := by
    intro i hi
    obtain ⟨him,hp⟩ := Finset.mem_filter.mp hi
    have h4 : 4 ≤ m^2 := Nat.pow_le_pow_left h2 2
    have h := mode_height_of_pos_rate h4 le_rfl (Finset.mem_product.mp him).1 hp
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)] at h
    exact Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩
  have hz : (cutoff (2 * (m:ℝ))).card ≤ Ncount 0 (2 * (m:ℝ)) := by
    rw [count_eq_sum]
    exact (Finset.card_eq_sum_ones _).le.trans (Finset.sum_le_sum fun _ hw => multiplicity_pos hw)
  have hcard := Finset.card_le_card hs
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hcard
  have hle : ((growingModes (m^2)).card:ℝ) ≤ (Ncount 0 (2 * (m:ℝ)):ℝ) * 2 := by
    exact_mod_cast hcard.trans (Nat.mul_le_mul_right 2 hz)
  apply (Nat.cast_le (α := ℝ)).mp
  unfold squareWindowLength
  exact le_trans (by linarith only [hle,hm]) (Nat.le_ceil _)

theorem windows_of_RH (h : RiemannHypothesis) {j v : ℕ} (hj : 4 ≤ j)
    (hv : 0 < v) (hs : 4 + (v + 1).factorization 2 = j) (L : ℕ) :
    riseWindows v L := by
  have hlim (i : ℕ) (hi : 4 ≤ i) (_ : i ≤ j) :
      Tendsto (runReading i) atTop (𝓝 (1/2)) := by
    apply prime_limit_of_neg_rates hi
    intro z hz
    exact (rate_lt hi hz).trans_le ((le_abs_self _).trans ((displacement_le_maximal hz).trans
      (maximalDisplacement_eq_zero_iff_RH.mpr h).le))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (band_of_limits hlim (show (0:ℝ) < 1/2 by norm_num))
  intro A
  refine ⟨A+N+1,by omega,?_⟩
  intro k _
  let r := A+N+1+k
  let n := runIndex v r
  have he : 2 ∣ n := dvd_mul_of_dvd_left (dvd_pow_self 2 hv.ne') _
  have hl : N+1 ≤ n := (show N+1 ≤ 2*r+1 by unfold r; omega).trans (runIndex_lower v r)
  have h4 (i : ℕ) (ho : ¬ 2 ∣ i) : runSlope i ≤ j := by
    simpa [runSlope, Nat.factorization_eq_zero_of_not_dvd ho] using hj
  have ha := (abs_lt.mp (hN (n-1) (by omega) (h4 _ (by omega)))).1
  have hb := (abs_lt.mp (hN (n+1) (by omega) (h4 _ (by omega)))).2
  obtain ⟨hc,hd⟩ := abs_lt.mp (hN n (by omega) ((runSlope_on v r).trans hs).le)
  change adjacentRises n
  exact ⟨by linarith only [ha,hd],by linarith only [hb,hc]⟩

open scoped Classical in
def squareWindowTests (k : ℕ → ℕ) (M : ℕ) :=
  (Finset.Icc 2 M).filter fun m =>
    riseWindows (testValuation (m^2) (k m)) (squareWindowLength m)

/-- Positive upper density among square roots of slopes suffices.
Each successful m requires arbitrarily late blocks of one prescribed
finite length, with only upper bounds on the two forward increments. -/
theorem square_windows_iff_RH (k : ℕ → ℕ) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ᶠ M : ℕ in atTop, ε ≤ ((squareWindowTests k M).card:ℝ) / M)
      ↔ RiemannHypothesis := by
  classical
  constructor
  · rintro ⟨ε,hε,hf⟩
    by_contra h
    obtain ⟨N,hN⟩ := eventually_atTop.mp growingModes_square_bound
    have ht := ((tendsto_const_nhds (x := (N:ℝ))).div_atTop tendsto_natCast_atTop_atTop).add
      (squareRiseTests_zero k h)
    rw [add_zero] at ht
    obtain ⟨M,hM,hlt⟩ := (hf.and_eventually (ht.eventually_lt_const hε)).exists
    have hs : squareWindowTests k M ⊆ Finset.range N ∪ squareRiseTests k M := by
      intro m hm
      rcases lt_or_ge m N with hl | hl
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hl)
      obtain ⟨hi,hw⟩ := Finset.mem_filter.mp hm
      have h4 : 4 ≤ m^2 := Nat.pow_le_pow_left (Finset.mem_Icc.mp hi).1 2
      have hp : 0 < m^2 := by omega
      obtain ⟨hv,he⟩ := testValuation_spec h4 (k m)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hi, riseWindows.term_test hv he (hN m hl) hw (by positivity)⟩)
    have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at hc
    have hr : ((squareWindowTests k M).card:ℝ) ≤ N + ((squareRiseTests k M).card:ℝ) := by
      exact_mod_cast hc
    change (N:ℝ) / M + ((squareRiseTests k M).card:ℝ) / M < ε at hlt
    rw [← add_div] at hlt
    exact hlt.not_ge (hM.trans (div_le_div_of_nonneg_right hr (Nat.cast_nonneg M)))
  · intro h
    refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop (2:ℕ)] with M hM
    have he : squareWindowTests k M = Finset.Icc 2 M := by
      ext m
      refine Finset.mem_filter.trans ⟨And.left, fun hm => ⟨hm,?_⟩⟩
      have h4 : 4 ≤ m^2 := Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).1 2
      obtain ⟨hv,hs⟩ := testValuation_spec h4 (k m)
      exact windows_of_RH h h4 hv hs _
    rw [he,Nat.card_Icc,le_div_iff₀ (by exact_mod_cast (by omega : 0 < M) : 0 < (M:ℝ))]
    have hc : M ≤ 2*(M+1-2) := by omega
    have hc' : (M:ℝ) ≤ 2*((M+1-2:ℕ):ℝ) := by exact_mod_cast hc
    linarith only [hc']

#print axioms expRiseWindows_of_small
#print axioms expRiseWindows.term_test_at
#print axioms riseWindows.term_test_at
#print axioms riseWindows.term_test
#print axioms growingModes_square_bound
#print axioms square_windows_iff_RH

end RiemannResearch.Analysis.PrimeRuns
