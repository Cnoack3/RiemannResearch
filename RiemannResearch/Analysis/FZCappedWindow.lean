import RiemannResearch.Analysis.FZCappedSubunit
import RiemannResearch.Analysis.BandBound
import RiemannResearch.Analysis.HighDilationBounds
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.ZeroSumFilterBand
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.BandSpectral
import RiemannResearch.Analysis.SineGaussianMoment
import RiemannResearch.Analysis.ZeroSumFilter
import Mathlib.Tactic

/-!
# An RH provider for the short-window second moment

Only the spectrum through 1/2 needs its sharp estimate. On the compact
remainder use a single fixed tent. Beyond one use the uniform tail
and the proved unit-window moment. The resulting logarithmic allowance
is independent of the width apart from the displayed logarithm.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open MontgomeryPositiveGap MontgomeryPrimeTrace MarkedFourierTail TentFourierInversion
open MicroscopicSelbergPrimeTrace

theorem subunit_filtered (hRH : RiemannHypothesis) {B : ℝ} (hB : 0 ≤ B) (hb : B < 1)
    (q : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, zeroSumFilterBandEnergy T q B ≤
      4*q^2 + (∫ x in (0:ℝ)..B, zeroSumFilter q x * (2*x)) + ε := by
  have h := weighted_spectral_upper (show (0:ℝ) ≤ 0 from le_rfl) hB (flatFilter_continuous q)
    (g := fun x => 2*x) (by fun_prop) (zeroSumFilter_nonneg q)
    (fun x hx => mul_nonneg (by norm_num) hx.1) (subunit_of_RH hRH hb) he
  filter_upwards [h] with T ht
  rw [zeroSumFilterBandEnergy_folded hB]
  simpa [flatFilter_zero,initialSpectralAtom] using ht

private theorem filter_tail_point (q x : ℝ) :
    zeroSumFilter q x * x^2 ≤ 8 := by
  have h := tentTransform_mul_sq_le q x
  have hπ : 1 / Real.pi^2 ≤ 1 := div_le_self zero_le_one
    (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  unfold zeroSumFilter
  linarith only [h,hπ,mul_nonneg (tentTransform_nonneg (2*q) x) (sq_nonneg x)]

private theorem filter_cauchy (q : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    zeroSumFilter q x * (2*x) ≤ 32*q^2*x / (1 + q^2*x^2) := by
  have ht := mul_le_mul_of_nonneg_left (filter_tail_point q x) (sq_nonneg q)
  have hn := flatFilter_le q x
  apply (le_div_iff₀ (by positivity : 0 < 1+q^2*x^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left ht hx, mul_le_mul_of_nonneg_left hn hx]

theorem filter_log (q : ℝ) :
    (∫ x in (0:ℝ)..1/2, zeroSumFilter q x * (2*x)) ≤
      16 * Real.log (1 + q^2/4) := by
  let g := fun x : ℝ => 32*q^2*x / (1+q^2*x^2)
  have hg : Continuous g := by
    unfold g
    exact Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity
  have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ => 16*Real.log (1+q^2*y^2)) (g x) x := by
    have h := ((((hasDerivAt_id' x).pow 2).const_mul (q^2)).const_add 1).log
      (show 1+q^2*x^2 ≠ 0 by positivity)
    convert h.const_mul 16 using 1 <;> first | rfl | (dsimp [g]; ring)
  have hf : Continuous (fun x => zeroSumFilter q x * (2*x)) :=
    (flatFilter_continuous q).mul (by fun_prop)
  refine (intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1/2)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    (fun x hx => filter_cauchy q hx.1)).trans_eq ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hg.intervalIntegrable _ _)]
  simp only [show q^2*((1:ℝ)/2)^2 = q^2/4 by ring, zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,add_zero,Real.log_one,sub_zero]

private theorem half_to_one {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 1) (q : ℝ) :
    zeroSumFilter q x ≤ 192 * zeroSumFilter (1/4) x := by
  have hu : zeroSumFilter q x ≤ 32 := by
    have hx2 : (1:ℝ)/4 ≤ x^2 := by nlinarith [hx.1]
    linarith only [filter_tail_point q x,mul_le_mul_of_nonneg_left hx2 (zeroSumFilter_nonneg q x)]
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hxx : Real.pi*(1/4)*x ≤ 1 := by nlinarith [Real.pi_lt_four,hx.2]
  have hx1 : (Real.pi*(1/4)*x)^2 ≤ 1 :=
    by simpa using pow_le_pow_left₀ (by positivity) hxx 2
  have hl := four_mul_tentTransform_le_zeroSumFilter (1/4) x
  rw [flatTent_eq_sinc] at hl
  linarith only [hu,hl,hx1,GaussianGapTests.one_sub_sinc_sq_le (Real.pi*(1/4)*x)]

private theorem edge_band {T : ℝ} (ht : 1 < T) (q : ℝ) :
    zeroSumFilterBandEnergy T q 1 ≤ zeroSumFilterBandEnergy T q (1/2) +
      192 * zeroSumFilterBandEnergy T (1/4) 1 := by
  have hi (r : ℝ) (u v : ℝ) : IntervalIntegrable
      (fun x => zeroSumFilter r x * foldedZeroPower T x) volume u v :=
    ((flatFilter_continuous r).mul (folded_continuous T)).intervalIntegrable _ _
  have hn (x : ℝ) : 0 ≤ foldedZeroPower T x := by
    rw [fold_power]
    exact div_nonneg (by positivity) (flatBandMass_pos ht).le
  have hl : (0:ℝ) ≤ ∫ x in (0:ℝ)..1/2, zeroSumFilter (1/4) x * foldedZeroPower T x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ =>
      mul_nonneg (zeroSumFilter_nonneg _ _) (hn x)
  have hu : (∫ x in (1/2:ℝ)..1, zeroSumFilter q x * foldedZeroPower T x) ≤
      ∫ x in (1/2:ℝ)..1, 192 * (zeroSumFilter (1/4) x * foldedZeroPower T x) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hi _ _ _) ((hi _ _ _).const_mul _)
    intro x hx
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (half_to_one hx q) (hn _)
  rw [intervalIntegral.integral_const_mul] at hu
  have he (r : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (hi r 0 (1/2)) (hi r (1/2) 1)
  rw [zeroSumFilterBandEnergy_folded zero_le_one,
    zeroSumFilterBandEnergy_folded (by norm_num : (0:ℝ) ≤ 1/2),
    zeroSumFilterBandEnergy_folded zero_le_one]
  linarith only [he q,he (1/4),hl,hu]

/-- The height threshold can depend on q. The additive constant cannot. -/
theorem window_log_of_RH (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 1 ≤ q → ∀ᶠ T : ℝ in atTop,
      unfoldedWindowEnergy T q ≤ q^2 + 4 * Real.log (1+q^2/4) + K := by
  obtain ⟨C,hC,h⟩ := energy_envelope
  let k := 192 * (12 * Real.pi * 1 * (1/4)^2) + |zeroFilterTailConstant|
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨(1+k*(2*C))/4, by positivity,?_⟩
  intro q hq
  filter_upwards [h 1 zero_le_one,subunit_filtered hRH (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) q zero_lt_one, eventually_gt_atTop (1:ℝ)] with T ht hu hT
  have hq0 := zero_le_one.trans hq
  have h₁ := (zeroSumFilter_tail_bounds hT (le_refl 1) q).2
  rw [div_one,zeroSumFilterEnergy_eq hT hq0] at h₁
  have h₂ := zeroSumFilterBandEnergy_le_unit_moment hT (le_refl 1) (1/4)
  have h₃ := mul_le_mul_of_nonneg_left ht hk
  have hn : 0 ≤ unfoldedWindowEnergy T 1 := by
    unfold unfoldedWindowEnergy ActualZeroWindowVariance.actualPhysicalTriangleEnergy
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
      (zero_lt_one.trans hT).le
  have h₄ := mul_le_mul_of_nonneg_right (le_abs_self zeroFilterTailConstant) hn
  unfold k at h₃ ⊢
  linarith only [h₁,h₂,h₃,h₄,hu,edge_band hT q,filter_log q,
    unfoldedWindowEnergy_double_le hT hq0]

theorem short_window_of_RH (hRH : RiemannHypothesis) : ShortWindowSecondMomentUpper := by
  intro ε he
  obtain ⟨K,_,h⟩ := window_log_of_RH hRH
  have hl : Tendsto (fun q : ℝ => Real.log q / q) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hz := (hl.const_mul 8).add (tendsto_id.const_div_atTop K)
  rw [mul_zero,add_zero] at hz
  obtain ⟨q,hq,hu⟩ := ((eventually_ge_atTop (2:ℝ)).and (hz.eventually_le_const he)).exists
  have hq' : 1 ≤ q := by linarith
  have hp : 0 < q := zero_lt_one.trans_le hq'
  have hb : 8 * Real.log q + K ≤ ε*q := by
    change 8*(Real.log q/q) + K/q ≤ ε at hu
    rw [← mul_div_assoc,← add_div,div_le_iff₀ hp] at hu
    exact hu
  have hlog := Real.log_le_log (by positivity : 0 < 1+q^2/4)
    (show 1+q^2/4 ≤ q^2 by nlinarith [hq])
  rw [Real.log_pow,Nat.cast_ofNat] at hlog
  refine ⟨q,hq',?_⟩
  filter_upwards [h q hq'] with T ht
  change unfoldedWindowEnergy T q ≤ _
  linarith only [hb,hlog,ht]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.window_log_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_log_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.short_window_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms short_window_of_RH

end RiemannResearch.Analysis.AnnularPairs
