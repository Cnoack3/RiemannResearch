import RiemannResearch.Analysis.RunRiseGenerating
import RiemannResearch.Analysis.HalfStepAlias
import RiemannResearch.Analysis.RunRiseRadius
import RiemannResearch.Analysis.GeometricPoles
import RiemannResearch.Analysis.RunProgressions
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact truncated radius and half-step balance
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, equations (3) and (4).
The radius comparison holds at every positive test radius inside the
remainder disk. Coincident ratios are combined before testing the modulus.
-/

noncomputable section
open Filter FormalMultilinearSeries Zeta23
open scoped Topology NNReal ENNReal
namespace RiemannResearch.Analysis.PrimeRuns
open GeometricPoles ActualZeroOrdinate

private theorem scaled_limit {u : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ENNReal.ofReal r < (ofScalars ℂ u).radius) :
    Tendsto (fun n => u n * (r:ℂ)^n) atTop (𝓝 0) := by
  let R : ℝ≥0 := ⟨r,hr.le⟩
  rw [show ENNReal.ofReal r = (R : ℝ≥0∞) by exact ENNReal.ofReal_coe_nnreal (p := R)] at h
  have ht := ((ofScalars ℂ u).summable_norm_mul_pow h).tendsto_atTop_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [show (R:ℝ) = r from rfl, ofScalars_norm, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
    using ht

private theorem scaled_lower {u : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun n => u n * (r:ℂ)^n) atTop (𝓝 0)) :
    ENNReal.ofReal r ≤ (ofScalars ℂ u).radius := by
  let R : ℝ≥0 := ⟨r,hr.le⟩
  rw [show ENNReal.ofReal r = (R : ℝ≥0∞) by exact ENNReal.ofReal_coe_nnreal (p := R)]
  apply FormalMultilinearSeries.le_radius_of_tendsto (l := 0)
  simpa only [show (R:ℝ) = r from rfl, ofScalars_norm, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
    norm_zero] using h.norm

private theorem scaled_sum {ι : Type*} (s : Finset ι) (q c : ι → ℂ) (r : ℝ) (n : ℕ) :
    (∑ i ∈ s, c i * q i ^ n) * (r:ℂ)^n =
      ∑ i ∈ s, c i * (q i * (r:ℂ)) ^ n := by
  simp only [Finset.sum_mul, mul_pow, mul_assoc]

open scoped Classical in
private theorem exact_comparison {ι : Type*} (s : Finset ι) (q c : ι → ℂ)
    {u e : ℕ → ℂ} (he : ∀ n, u n = e n + ∑ i ∈ s, c i * q i ^ n)
    {r : ℝ} (hr : 0 < r) (hR : ENNReal.ofReal r < (ofScalars ℂ e).radius) :
    ENNReal.ofReal r < (ofScalars ℂ u).radius ↔
      ∀ z ∈ s.image q, 1 ≤ ‖z‖ * r → ∑ i ∈ s with q i = z, c i = 0 := by
  constructor
  · intro h z _ hz
    have hz' : 1 ≤ ‖z * (r:ℂ)‖ := by
      rwa [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    have ht := (scaled_limit hr h).sub (scaled_limit hr hR)
    rw [sub_zero] at ht
    have ht' : Tendsto (fun n : ℕ => ∑ i ∈ s, c i * (q i * (r:ℂ)) ^ n)
        atTop (𝓝 0) := by
      apply ht.congr'
      filter_upwards with n
      rw [he, add_mul, add_sub_cancel_left, scaled_sum]
    have hh := HalfStepAlias.isolate s (fun i => q i * (r:ℂ)) c hz' ht'
    simpa only [mul_left_inj' (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne')] using hh
  · intro h
    let C := fun z => ∑ i ∈ s with q i = z, c i
    have all : ∀ᶠ t : ℝ in 𝓝[>] r, ∀ z ∈ s.image q, C z ≠ 0 → ‖z‖ * t < 1 := by
      apply (Finset.eventually_all _).mpr
      intro z hz
      by_cases hc : C z = 0
      · exact Eventually.of_forall fun _ h' => (h' hc).elim
      have hl : ‖z‖ * r < 1 := lt_of_not_ge fun hh => hc (h z hz hh)
      exact ((continuous_const.mul continuous_id).continuousWithinAt.eventually
        (gt_mem_nhds hl)).mono fun _ ht _ => ht
    have er : ∀ᶠ t : ℝ in 𝓝[>] r, ENNReal.ofReal t < (ofScalars ℂ e).radius :=
      ENNReal.continuous_ofReal.continuousWithinAt.eventually (gt_mem_nhds hR)
    obtain ⟨t,hrt,het,hct⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] r, r < t from self_mem_nhdsWithin).and
      (er.and all)).exists
    have ht := hr.trans hrt
    apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ht).mpr hrt)
    apply scaled_lower ht
    have hg (z : ℂ) (hz : z ∈ s.image q) :
        Tendsto (fun n : ℕ => C z * (z * (t:ℂ))^n) atTop (𝓝 0) := by
      by_cases hc : C z = 0
      · simp [hc]
      have hn : ‖z * (t:ℂ)‖ < 1 := by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
        exact hct z hz hc
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).const_mul (C z)
    have ht' := (scaled_limit ht het).add (tendsto_finsetSum (s.image q) hg)
    simp only [Finset.sum_const_zero,add_zero] at ht'
    apply ht'.congr'
    filter_upwards with n
    rw [he, add_mul,scaled_sum]
    congr 1
    conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (t := s.image q) (g := q)
      (fun i hi => Finset.mem_image_of_mem q hi)]
    exact Finset.sum_congr rfl fun z _ => by
      unfold C
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

/-- Exact truncated radius. A disk of radius r is strictly interior iff every
ratio with reciprocal of modulus at most r has zero total amplitude. -/
theorem rise_radius_pole_iff {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) {b r : ℝ}
    (hr : 0 < r) (hl : r < Real.exp (stride v * b)) :
    ENNReal.ofReal r < riseRadius v b ↔
      ∀ z ∈ (signedModes j).image (riseRatio j v b),
        1 ≤ ‖z‖ * r → aliasAmplitude j v b z⁻¹ = 0 := by
  have hR := ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hl).trans_le
    (rise_remainder_radius hv hj b)
  unfold riseRadius
  rw [exact_comparison (signedModes j) (riseRatio j v b) (riseAmplitude j v b)
    (fun n => riseCoeff_eq j v n b) hr hR]
  apply forall_congr' fun z => ?_
  apply forall_congr' fun hz => ?_
  have hn : z ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Complex.exp_ne_zero _
  simp only [aliasAmplitude,amplitude,← div_eq_mul_inv,div_eq_one_iff_eq hn]

def halfPhase (j v : ℕ) (b : ℝ) (i : ℂ × Bool) :=
  Complex.exp (stride v / 2 * riseExponent j b i)

theorem halfPhase_sq (j v : ℕ) (b : ℝ) (i : ℂ × Bool) :
    halfPhase j v b i ^ 2 = riseRatio j v b i := by
  rw [halfPhase,sq,← Complex.exp_add,riseRatio]
  congr 1
  ring

/-- Within each ratio class the two possible half-phases differ by sign.
The two sums count the even and odd winding numbers with multiplicity. -/
theorem alias_balance (j v : ℕ) (b : ℝ) (i : ℂ × Bool) :
    let s := (signedModes j).filter (fun k => riseRatio j v b k = riseRatio j v b i)
    let w := halfPhase j v b
    aliasAmplitude j v b (riseRatio j v b i)⁻¹ = 0 ↔
      ∑ k ∈ s with w k = w i, zeroMult k.1 =
        ∑ k ∈ s with w k ≠ w i, zeroMult k.1 := by
  intro s w
  have hn : riseRatio j v b i ≠ 0 := Complex.exp_ne_zero _
  have hwi : w i ≠ 0 := Complex.exp_ne_zero _
  have ha : aliasAmplitude j v b (riseRatio j v b i)⁻¹ =
      ∑ k ∈ s, -(zeroMult k.1 : ℂ) * w k := by
    simp only [aliasAmplitude,amplitude,← div_eq_mul_inv,div_eq_one_iff_eq hn]
    rfl
  have hp : (∑ k ∈ s with w k = w i, -(zeroMult k.1 : ℂ) * w k) =
      -((∑ k ∈ s with w k = w i, zeroMult k.1 : ℕ) : ℂ) * w i := by
    rw [Nat.cast_sum,← Finset.sum_neg_distrib,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
  have hm : (∑ k ∈ s with w k ≠ w i, -(zeroMult k.1 : ℂ) * w k) =
      ((∑ k ∈ s with w k ≠ w i, zeroMult k.1 : ℕ) : ℂ) * w i := by
    rw [Nat.cast_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk',hne⟩ := Finset.mem_filter.mp hk
    have he : w k ^ 2 = w i ^ 2 := (halfPhase_sq j v b k).trans
      ((Finset.mem_filter.mp hk').2.trans (halfPhase_sq j v b i).symm)
    rw [(sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hne, neg_mul_neg]
  rw [ha, ← Finset.sum_filter_add_sum_filter_not s (fun k => w k = w i), hp, hm,
      ← add_mul, mul_eq_zero, or_iff_left hwi, neg_add_eq_zero, Nat.cast_inj]

#print axioms rise_radius_pole_iff
#print axioms alias_balance
end RiemannResearch.Analysis.PrimeRuns
