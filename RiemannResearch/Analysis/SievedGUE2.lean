import RiemannResearch.Analysis.SievedSelbergEdge
import RiemannResearch.Analysis.SievedLandauAnnuli
import RiemannResearch.Analysis.MicroscopicSelbergCriterion
import RiemannResearch.Analysis.MicroscopicSelbergEdge
import RiemannResearch.Analysis.DyadicGUE2Tests
import RiemannResearch.Analysis.DyadicAnchoredPairTransfer
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import RiemannResearch.Analysis.DyadicFujiiTriangle
import RiemannResearch.Analysis.DyadicMicroscopicVariance
import RiemannResearch.Analysis.MontgomeryArgumentWindowVariance
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.DyadicGUE2Dilation
import RiemannResearch.Analysis.GLSSArgumentVarianceCalibration
import RiemannResearch.Analysis.MicroscopicSelbergTrimmed
import RiemannResearch.Analysis.ActualZeroWindowVariance

/-! # GUE at order two from the full Selberg remainder

The input is the signed trace on the cumulative interval [0,T] with
all primes through 2T. No uniform prime-mode bound or separate hypothesis
on multiplicities is required. The high-frequency limit itself is open.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap
open ZeroOrdinate ActualZeroDiscrepancy GeneralFrequencyFMZ
open DyadicAnchoredSinePairs DyadicGapVarianceDuality ActualZeroWindowVariance

/-! ## Uniformity of the arithmetic estimate -/

private theorem trace_bound {T : ℝ} (ht : 1 < T) (h : ℝ) {p : ℕ}
    (hp : p.Prime) {B : ℝ} (_hb : 0 ≤ B) (hlog : Real.log T ≤ B * Real.log p) :
    |traceWeight T h p * modeError T p| ≤ 4*B^2*|edgeWeight T p| := by
  have hT := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hv := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have hs := Real.sqrt_pos.mpr (show (0:ℝ)<p by exact_mod_cast hp.pos)
  have hc : 0 ≤ 1-Real.cos (h*Real.log p) := sub_nonneg.mpr (Real.cos_le_one _)
  have hc' : 1-Real.cos (h*Real.log p) ≤ 2 := by linarith [Real.neg_one_le_cos (h*Real.log p)]
  rw [traceWeight,edgeWeight,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (1 - Real.cos (h * Real.log p)) /
      (Real.pi * T * Real.sqrt p * Real.log p)),
    abs_of_nonneg (by positivity : 0 ≤ Real.log p / (T * Real.sqrt p * (Real.log T)^2)),
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have he := pow_le_pow_left₀ hl.le hlog 2
  calc
    _ ≤ 4 / (Real.pi * T * Real.sqrt p * Real.log p) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by
      have hi := mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
        (sq_nonneg (B*Real.log p))
      field_simp
      linarith only [he,hi]

/-- Total variation uniformly over all physical shifts h, including shifts
that vary with T. -/
theorem uniform_landau_variation :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ h : ℝ,
      ∑ p ∈ primeCutoff (2*T), |traceWeight T h p * modeError T p| < ε := by
  obtain ⟨K,hK,hk⟩ := edge_mass_bound
  have hsmall : Tendsto (fun T : ℝ => 4*(2*Real.log T)^2*(K*Real.sqrt T/T))
      atTop (𝓝 0) := by
    have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_sqrt_atTop)).const_mul (64*K)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    have hs := Real.sqrt_pos.mpr hT
    simp only [Function.comp_apply,Real.exp_neg,Real.exp_log hs]
    rw [Real.log_sqrt hT.le]
    rw [show K*Real.sqrt T/T = K/Real.sqrt T by
      rw [div_eq_div_iff hT.ne' hs.ne',mul_assoc,Real.mul_self_sqrt hT.le]]
    ring
  have hlim := hsmall.add (edge_variation_tendsto.const_mul 16)
  rw [mul_zero,add_zero] at hlim
  intro ε hε
  filter_upwards [hk,hlim.eventually_lt_const hε,eventually_gt_atTop (1:ℝ)] with T hk' he ht
  have hl := Real.log_pos ht
  have hT := zero_lt_one.trans ht
  intro h
  let f := fun p : ℕ => (p:ℝ) ≤ Real.sqrt T
  let s := primeCutoff (2*T)
  apply lt_of_le_of_lt _ he
  rw [← Finset.sum_filter_add_sum_filter_not (primeCutoff (2*T)) f]
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (hk' (s.filter f) (Finset.filter_subset _ _) (Real.sqrt T) (by positivity)
        (fun _ hp => (Finset.mem_filter.mp hp).2)) (by positivity : 0 ≤ 4*(2*Real.log T)^2))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hv := IntervalSieve.half_le_log_two.trans (Real.log_le_log (by norm_num)
      (show (2:ℝ) ≤ p by exact_mod_cast hp'.two_le))
    exact trace_bound ht h hp' (by positivity) (by nlinarith)
  · rw [Finset.mul_sum]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun p => ¬f p) s) (fun _ _ _ => by positivity))
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hp
    have hv := Real.log_le_log (Real.sqrt_pos.mpr hT)
      (le_of_not_ge hn : Real.sqrt T ≤ p)
    rw [Real.log_sqrt hT.le] at hv
    simpa only [show (4:ℝ)*2^2 = 16 by norm_num] using
      (trace_bound ht h (Finset.mem_filter.mp hm).2 (by norm_num : (0:ℝ) ≤ 2) (by linarith))

theorem landauError_moving (q : ℝ → ℝ) :
    Tendsto (fun T => landauError T (q T)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform_landau_variation ε hε] with T h
  rw [Real.dist_eq,sub_zero,landauError]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt (h _)

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.uniform_landau_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_landau_variation

/-! ## Transfer to high frequencies -/

theorem full_sub_trimmed_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T => remainderTrace T q - trimmedTrace T q) atTop (𝓝 0) := by
  simpa only [mul_zero,add_zero,sub_add_cancel] using
    (full_sub_trimmed hq).add (edgeMass_tendsto_zero.const_mul (2*response q 1))

/-- The full Selberg error and the actual cumulative pair error differ by o(1). -/
theorem full_defect_transfer {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => unfoldedWindowEnergy T r - sineWindowEnergy r -
      (remainderTrace T r - highVariance r)) atTop (𝓝 0) := by
  have h := (unfoldedWindowEnergy_sub_sq_sub_pureArgument_tendsto hr.le).add
    (full_remainder_comparison hr)
  rw [add_zero] at h
  apply h.congr
  intro T
  linear_combination sineVariance_split hr

/-- The GLSS horizontal moment already controls dyadic ties. We use the
prefix-to-block normalization of DyadicAnchoredPairTransfer. -/
theorem ties_of_glss (hg : GLSSCountAsymptotics) : Tendsto tieMean atTop (𝓝 0) := by
  have n_intensity : Tendsto (fun T : ℝ => (Ncount 0 T:ℝ)/(T*unfoldingScale T))
      atTop (𝓝 1) := by
    simpa only [unfoldingScale,mul_div_assoc] using tendsto_count_div_mainTerm

  have n_grow : Tendsto (fun T : ℝ => (Ncount 0 T:ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [n_intensity.eventually_const_lt (show (1/2:ℝ)<1 by norm_num),
      scale_grow.eventually_ge_atTop 2, eventually_gt_atTop (0:ℝ),eventually_ge_atTop b]
      with T hn hl ht hb
    have he := (lt_div_iff₀ (mul_pos ht (by linarith))).mp hn
    nlinarith

  have n_add {T : ℝ} (hT : 0 ≤ T) :
      (Ncount 0 (2*T):ℝ) = Ncount 0 T + mass (block T) := by
    rw [block_mass hT, Ncount_add (a:=0) (b:=T) hT (by linarith), Nat.cast_add]

  have n_ratio : Tendsto (fun T : ℝ => (Ncount 0 T:ℝ)/mass (block T)) atTop (𝓝 1) := by
    have ht := n_intensity.div anchor_intensity_one one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ),block_mass_pos] with T hT hM
    have hL := scale_pos hT
    change (_ / (T*unfoldingScale T)) / (_ / (T*unfoldingScale T)) = _
    field_simp

  have double_grow : Tendsto (fun T:ℝ => 2*T) atTop atTop :=
    tendsto_atTop.mpr (fun b => (eventually_ge_atTop (b/2)).mono fun _ ht => by linarith)
  have hn := (n_grow.eventually_gt_atTop 0).mono fun _ ht => ht.ne'
  have hf : Tendsto (fun T : ℝ => (actualCollision T : ℝ)/(Ncount 0 T:ℝ)) atTop (𝓝 1) := by
    have h := (Asymptotics.isEquivalent_iff_tendsto_one hn).mp hg.horizontal
    apply h.congr
    intro T
    simp only [Pi.div_apply,actualCollision_eq_sum_multiplicity_sq,Nat.cast_sum,Nat.cast_pow]
  have hh := (((hf.comp double_grow).mul (n_ratio.add_const 1)).sub (hf.mul n_ratio)).sub_const 1
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),n_grow.eventually_gt_atTop 0,block_mass_pos]
    with T ht hp hm
  have h := dyadic_tie_identity ht hm
  rw [n_add (T:=T) (by linarith)]
  have hdiv := (eq_div_iff hm.ne').mpr (show tieMean T * mass (block T) =
      (actualCollision (2*T):ℝ) - actualCollision T - mass (block T) by rw [mul_comm,h])
  rw [hdiv]
  field_simp
  <;> ring

theorem dyadicGUE2_iff_highFrequencyLimit : DyadicGUE2 ↔ HighFrequencyLimit := by
  have h : DyadicGUE2 ↔ PositiveGapPCC ∧ GLSSCountAsymptotics :=
    ⟨fun hg => ⟨positiveGapPCC_of_dyadicGUE2 hg,glss_of_dyadicGUE2 hg⟩,
      fun hg => dyadicGUE2_iff_pcc_and_ties.mpr ⟨hg.1,ties_of_glss hg.2⟩⟩
  rw [h,positiveGapPCC_and_glss_iff_rationalArgumentVariance]
  unfold HighFrequencyLimit
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  have hr : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [sineVariance_split hr]
  constructor
  · intro hv
    have hh := (hv.sub (full_remainder_comparison hr)).sub_const (lowVariance q)
    rw [sub_zero,add_sub_cancel_left] at hh
    apply hh.congr
    intro T
    ring
  · intro hv
    have hh := (full_remainder_comparison hr).add (hv.const_add (lowVariance q))
    simpa only [zero_add,sub_add_cancel] using hh

/-- The one-sided upper test uses only the full remainder and its sine target. -/
def HighDilationUpper : Prop :=
  ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    (remainderTrace T (2*r) - highVariance (2*r)) -
      3/2 * (remainderTrace T r - highVariance r) ≤ ε

private def cumulativeDefect (T r : ℝ) := unfoldedWindowEnergy T r - sineWindowEnergy r
private def cumulativeDilation (T r : ℝ) := cumulativeDefect T (2*r) - 3/2*cumulativeDefect T r
private def CumulativeUpper : Prop :=
  ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, cumulativeDilation T r ≤ ε

private theorem cumulative_upper (H : HighDilationUpper) : CumulativeUpper := by
  intro r hr ε he
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have h := (full_defect_transfer (show 0 < 2*(r:ℝ) by positivity)).sub
    ((full_defect_transfer hp).const_mul (3/2))
  rw [mul_zero,sub_zero] at h
  filter_upwards [H r hr _ (half_pos he),h.eventually_lt_const (half_pos he)] with T ha hb
  unfold cumulativeDilation cumulativeDefect
  linarith only [ha,hb]

private theorem cumulative_double {T : ℝ} (ht : 0 < T) (r : ℝ) :
    2*unfoldedWindowEnergy T r ≤ unfoldedWindowEnergy T (2*r) := by
  unfold unfoldedWindowEnergy actualPhysicalTriangleEnergy
  rw [← mul_div_assoc]
  simp only [Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ ht.le
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_div_assoc 2 r]
  apply max_le
  · apply le_trans _ (le_max_left _ _)
    linarith only [abs_nonneg (i.1.1.im-j.1.1.im)]
  · simp

private theorem model_energy (r : ℝ) : sineWindowEnergy r = r + sineTriangle r := by
  rw [sineWindowEnergy,sineTriangle,intervalIntegral.integral_const_mul]

private theorem sine_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ sineVariance r := by
  unfold sineVariance
  linarith only [(sineTriangle_bounds hr).2]

private theorem cumulative_small (H : CumulativeUpper) (n : ℕ) :
    ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      cumulativeDefect T r ≤ (3/32)^n * (2 * (Real.pi^2 * (2*(r:ℝ))^4 / 18)) + ε := by
  induction n with
  | zero =>
    intro r hr ε he
    have hp : (0:ℝ) < r := by exact_mod_cast hr
    filter_upwards [H r hr _ (half_pos he),eventually_gt_atTop (0:ℝ)] with T ht hT
    unfold cumulativeDilation cumulativeDefect at ht
    unfold cumulativeDefect
    rw [pow_zero,one_mul]
    simp only [model_energy] at ht
    rw [model_energy]
    linarith only [ht,cumulative_double hT r, (sineTriangle_bounds hp.le).1,
      sineTriangle_le_quartic (show (0:ℝ) ≤ 2*r by positivity)]
  | succ n ih =>
    intro r hr ε he
    filter_upwards [H (r/2) (by positivity) (ε/2) (by positivity),
      ih (r/2) (by positivity) (ε/3) (by positivity)] with T ht hw
    unfold cumulativeDilation at ht
    push_cast at ht hw
    rw [show (2:ℝ)*((r:ℝ)/2)=(r:ℝ) by ring] at ht
    rw [pow_succ]
    linarith only [ht,hw]

private theorem cumulative_large (H : CumulativeUpper) (n : ℕ) :
    ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      -cumulativeDefect T r ≤ (5/6)^n * (sineVariance r + 4) + ε := by
  induction n with
  | zero =>
    intro r hr ε he
    have hp : (0:ℝ) < r := by exact_mod_cast hr
    filter_upwards [(unfoldedWindowEnergy_sub_sq_sub_pureArgument_tendsto hp.le).eventually_const_lt
      (show -ε < 0 by linarith),eventually_gt_atTop (0:ℝ)] with T ht hT
    have hpos : 0 ≤ pureArgumentWidthMoment T r := by
      unfold pureArgumentWidthMoment
      exact div_nonneg (intervalIntegral.integral_nonneg hT.le (fun t _ => sq_nonneg _)) hT.le
    unfold cumulativeDefect sineVariance
    rw [model_energy,pow_zero,one_mul]
    linarith only [ht,hpos]
  | succ n ih =>
    intro r hr ε he
    have hp : (0:ℝ) < r := by exact_mod_cast hr
    filter_upwards [H r hr _ (half_pos he),
      ih (2*r) (by positivity) _ (half_pos he)] with T ht hw
    unfold cumulativeDilation at ht
    push_cast at hw
    rw [pow_succ]
    have hm : sineVariance (2*r) + 4 ≤ 5/4 * (sineVariance r + 4) := by
      linarith only [sineVariance_double_le hp,sine_nonneg hp.le]
    linarith only [ht,hw,he,mul_le_mul_of_nonneg_left hm
      (show (0:ℝ) ≤ (5/6)^n by positivity)]


/-- Equivalence with one-sided tests on the full, untrimmed polynomial.
The estimate on the right is the remaining fixed-width problem. -/
theorem dyadicGUE2_iff_highDilationUpper : DyadicGUE2 ↔ HighDilationUpper := by
  rw [dyadicGUE2_iff_highFrequencyLimit]
  constructor
  · intro h r hr ε he
    have h₂ := h (2*r) (by positivity)
    push_cast at h₂
    have ht := (h₂.sub_const (highVariance (2*r))).sub
      (((h r hr).sub_const (highVariance r)).const_mul (3/2))
    simp only [sub_self,mul_zero] at ht
    exact (ht.eventually_lt_const he).mono fun _ hh => hh.le
  · intro h q hq
    have H := cumulative_upper h
    have hp : 0 < (q:ℝ) := by exact_mod_cast hq
    have hc : Tendsto (fun T => cumulativeDefect T q) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε he
      have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 3/32) (by norm_num)).mul_const
          (2 * (Real.pi^2 * (2*(q:ℝ))^4 / 18))
      have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num)).mul_const (sineVariance q + 4)
      rw [zero_mul] at hu hl
      obtain ⟨n,hn⟩ := (hu.eventually_lt_const (half_pos he)).exists
      obtain ⟨m,hm⟩ := (hl.eventually_lt_const (half_pos he)).exists
      filter_upwards [cumulative_small H n q hq _ (half_pos he),
        cumulative_large H m q hq _ (half_pos he)] with T ht hs
      rw [Real.dist_eq,sub_zero,abs_lt]
      constructor <;> linarith only [ht,hs,hn,hm]
    have hh := (hc.sub (full_defect_transfer hp)).add_const (highVariance q)
    rw [sub_zero,zero_add] at hh
    apply hh.congr
    intro T
    unfold cumulativeDefect
    ring

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.dyadicGUE2_iff_highFrequencyLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicGUE2_iff_highFrequencyLimit

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.dyadicGUE2_iff_highDilationUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicGUE2_iff_highDilationUpper

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
