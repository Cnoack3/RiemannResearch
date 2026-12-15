import RiemannResearch.Analysis.BinaryPairSimplicity
import RiemannResearch.Analysis.LogWidthPairUpper
import RiemannResearch.Analysis.MovingFactorialSimplicity
import RiemannResearch.Analysis.LogWidthContourPairs
import RiemannResearch.Analysis.MicroscopicMomentConsequences
import RiemannResearch.Analysis.ActualConsecutiveTieDensity
import RiemannResearch.Analysis.SineContourWindowExclusion
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.TranslatedSlitPairs
import RiemannResearch.Analysis.DyadicContourWindowExclusion
import RiemannResearch.Analysis.DyadicFactorialOverlap
import RiemannResearch.Analysis.DyadicGapVarianceDuality
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.MicroscopicDyadicMoments
import RiemannResearch.Analysis.ShrinkingWindowSquareTail
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import Mathlib.Tactic

/-!
# A binary test for horizontal multiplicity at shrinking widths

For the convention that occurrences at one ordinate include multiplicities
and reflected zeros, see Goldston–Lee–Schettler–Suriajaya, Part I, §7,
<https://arxiv.org/abs/2503.15449>. The proof uses the project's unconditional
microscopic moment and crowding estimates for the actual zeta zeros.
The binary event is sampled by height. A prescribed radius also tests close
distinct heights. Allowing a witness below any positive envelope isolates HMH.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23 Asymptotics
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ContourWindowExclusion
open ActualZeroOrdinate ActualZeroCollisionCertificate
open DyadicGapVarianceDuality DyadicPrimeGapZeroMode PrimeCountingWindow
open VerticalDisk (excessSquare excessSquare_nonneg excessSquare_integrable)

local notation "HMH" =>
  ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ) ^ 2)
    ~[atTop] (fun T => (Ncount 0 T : ℝ)))

/-- Fraction of starts containing two or more copies, per unit unfolded width. -/
def binarySlope (T r : ℝ) := pairProbability T (r / scale T) / r

private theorem excess_reflect {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) (M : ℝ) :
    IntegrableOn (fun v => excessSquare M h (2 * T - v)) (Ioc 0 T) ∧
      (∫ v in Ioc 0 T, excessSquare M h (2 * T - v)) =
        ∫ t in T..2 * T, excessSquare M h t := by
  have hi := (excessSquare_integrable M ht (by linarith : T ≤ 2 * T) hh).comp_sub_left (2 * T)
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    simpa only [sub_self, show 2 * T - T=T by ring] using hi.symm
  · rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_comp_sub_left,
      sub_zero, show 2 * T - T=T by ring]

private theorem binary_indicator {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) :
    let g := (pairStarts T h).indicator (fun _ => (1 : ℝ))
    IntegrableOn g (Ioc 0 T) ∧ (∫ v in Ioc 0 T, g v) = volume.real (pairStarts T h) := by
  have hs : MeasurableSet (pairStarts T h) :=
    measurableSet_Ioc.inter (measurableSet_le measurable_const (measurable_dyadicCount ht hh))
  refine ⟨(integrableOn_const (C := (1 : ℝ)) (by simp : volume (Ioc 0 T) ≠ ⊤)).indicator hs, ?_⟩
  rw [integral_indicator_const _ hs, smul_eq_mul, mul_one]
  change (volume.restrict (Ioc 0 T) (pairStarts T h)).toReal = (volume (pairStarts T h)).toReal
  rw [Measure.restrict_apply hs, inter_eq_self_of_subset_left
    (show pairStarts T h ⊆ Ioc 0 T from fun _ h' => h'.1)]

/-- Exact slack of capping each ordered pair count by a binary test and a
square tail. For n ≥ 2 it equals n + (M² - n²)₊. -/
def binarySlack (M T h v : ℝ) :=
  M^2 * (pairStarts T h).indicator (fun _ => (1 : ℝ)) v +
    excessSquare M h (2 * T - v) - 2 * choices T h 2 v

theorem binarySlack_nonneg {T h v : ℝ} (M : ℝ) (hv : v ∈ Ioc 0 T) :
    0 ≤ binarySlack M T h v := by
  let n := Ncount (2 * T - v) (2 * T - v + h)
  have hn : v ∈ pairStarts T h ↔ 2 ≤ n := by
    simp only [pairStarts, mem_inter_iff, hv, true_and, mem_ofPred_eq, count, indicator_of_mem hv]
    exact_mod_cast (Iff.rfl : 2 ≤ n ↔ 2 ≤ n)
  rw [binarySlack, choices_at_start hv]
  by_cases hge : 2 ≤ n
  · rw [indicator_of_mem (hn.mpr hge), TranslatedSlitPairs.choose_two_cast]
    change 0 ≤ M^2 * 1 + max ((n : ℝ)^2 - M^2) 0 - 2 * (((n : ℝ)^2 - n) / 2)
    linarith only [le_max_left ((n : ℝ)^2 - M^2) 0, Nat.cast_nonneg (α:=ℝ) n]
  · rw [indicator_of_notMem (mt hn.mp hge), Nat.choose_eq_zero_of_lt (lt_of_not_ge hge)]
    simpa using excessSquare_nonneg M h (2 * T - v)

theorem binary_cap_identity {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h) (M : ℝ) :
    IntegrableOn (binarySlack M T h) (Ioc 0 T) ∧
    2 * dyadicCoefficient T h 2 + (∫ v in Ioc 0 T, binarySlack M T h v) / T =
      M^2 * pairProbability T h + (∫ t in T..2 * T, excessSquare M h t) / T := by
  obtain ⟨hi, he⟩ := binary_indicator ht.le hh
  obtain ⟨hj, hf⟩ := excess_reflect ht.le hh M
  have hc := (choices_integrable ht.le hh 2).const_mul (2 : ℝ)
  have ha := hi.const_mul (M^2)
  have haj : IntegrableOn (fun v => M^2 * (pairStarts T h).indicator (fun _ => (1 : ℝ)) v +
      excessSquare M h (2 * T - v)) (Ioc 0 T) := ha.add hj
  refine ⟨haj.sub hc, ?_⟩
  unfold binarySlack
  rw [dyadicCoefficient, pairProbability, integral_sub haj hc,
    integral_add ha hj, integral_const_mul, integral_const_mul, he, hf]
  ring

private theorem scale_window_cap :
    ∀ᶠ T : ℝ in atTop, 0 < 1 / scale T ∧ 1 / scale T ≤ 1 ∧
      1 / scale T ≤ 32 / Real.log (3 * T) := by
  have hratio := (tendsto_order.mp scale_ratio_one).1 (1 / 2) (by norm_num)
  filter_upwards [hratio, eventually_gt_atTop (2 * Real.pi), scale_atTop.eventually_ge_atTop 1]
    with T hR ht hs
  have hp := scale_pos ht
  have hT : 3 ≤ T := by linarith [Real.pi_gt_three]
  have ht0 : 0 < T := by linarith
  have hh : (1 / 2) * MontgomeryPositiveGap.unfoldingScale T < scale T :=
    (lt_div_iff₀ (DyadicAnchoredSinePairs.scale_pos (by linarith : 1 < T))).mp hR
  refine ⟨one_div_pos.mpr hp, (div_le_one hp).mpr hs, ?_⟩
  apply (div_le_div_iff₀ hp (Real.log_pos (by linarith : 1 < 3 * T))).mpr
  calc
    1 * Real.log (3 * T) ≤ 2 * Real.log T := by
      rw [Real.log_mul (by norm_num) ht0.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) hT]
    _ = (8 * Real.pi) * (1 / 2 * MontgomeryPositiveGap.unfoldingScale T) := by
      unfold MontgomeryPositiveGap.unfoldingScale
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ (8 * Real.pi) * scale T := mul_le_mul_of_nonneg_left hh.le (by positivity)
    _ ≤ 32 * scale T := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hp.le

/-- Two-sided comparison for every width simultaneously. The upper error
decreases exponentially in k, with no inverse power of the radius. -/
theorem binarySlope_bounds {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 32 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      0 ≤ binarySlope T r ∧ 2 * binarySlope T r ≤ movingPairSlope T r ∧
      movingPairSlope T r ≤ (31000 * (k : ℝ))^2 * binarySlope T r + C * Real.exp (-(k : ℝ) / 4) := by
  obtain ⟨C, hC, hmain⟩ := VerticalDisk.shrinking_excessSquare hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hmain, scale_window_cap, eventually_gt_atTop (2 * Real.pi)] with T hm hw ht
  intro k hk hbk r hr hr1
  have ht0 : 0 < T := by linarith [Real.pi_pos]
  have hh := (div_pos hr (scale_pos ht)).le
  have hu := hm k hk hbk _ hw.1 hw.2.1 hw.2.2 r hr hr1
  rw [← mul_div_assoc, mul_one] at hu
  let M := 31000 * (k : ℝ)
  obtain ⟨_, he⟩ := binary_cap_identity ht0 hh M
  have hpos : 0 ≤ (∫ v in Ioc 0 T, binarySlack M T (r / scale T) v) / T :=
    div_nonneg (setIntegral_nonneg measurableSet_Ioc (fun v hv => binarySlack_nonneg M hv)) ht0.le
  refine ⟨div_nonneg (div_nonneg measureReal_nonneg ht0.le) hr.le, ?_, ?_⟩
  · rw [binarySlope, movingPairSlope, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pairProbability_le_second ht0 hh) (by norm_num)) hr.le
  · have hcap := div_le_div_of_nonneg_right hu ht0.le
    rw [show C * T * r * Real.exp (-(k : ℝ) / 4) / T = C * Real.exp (-(k : ℝ) / 4) * r by
      field_simp] at hcap
    rw [binarySlope, movingPairSlope, div_le_iff₀ hr, add_mul, mul_assoc, div_mul_cancel₀ _ hr.ne']
    unfold M at he hpos
    linarith only [he, hpos, hcap]

/-- At any fixed tolerance d, the loss from binary to quadratic testing is
at most quadratic in the logarithm. The constant is independent of d. -/
theorem binarySlope_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ᶠ T : ℝ in atTop,
      ∀ r : ℝ, 0 < r → r ≤ 1 → binarySlope T r ≤ d →
        movingPairSlope T r ≤ (31000 * (33 - 4 * Real.log d))^2 * d + C * d := by
  obtain ⟨C, hC, hmain⟩ := binarySlope_bounds (B := 1) zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro d hd hd1
  obtain ⟨k, hk0, hk1, hexp⟩ := VerticalDisk.exists_tail_cutoff hd hd1
  filter_upwards [hmain, (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (k : ℝ))] with T hT hkT
  intro r hr h1 hb
  obtain ⟨hn, _, hu⟩ := hT k hk0 (by rw [one_mul]; exact hkT) r hr h1
  exact hu.trans (add_le_add
    (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) hb hn (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hexp hC.le))

/-- The cubic input to the earlier fixed-width binary and marginal criteria
is available for the actual zeta counts, without any extra assumption. -/
theorem fujiiDyadicThird_actual : FujiiDyadicThird := by
  obtain ⟨C, hC, hcount⟩ := VerticalDisk.dyadic_count_moments 1
    (A := 8 * Real.pi) (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with T ht
  have ht0 : 0 < T := by linarith
  rw [div_le_iff₀ ht0, ← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
  exact hcount T ht

/-- For every tolerance a single binary threshold works simultaneously at
all sufficiently large heights and all widths through one spacing. -/
theorem movingPairSlope_uniform_of_binary {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 < r → r ≤ 1 →
      binarySlope T r ≤ δ → movingPairSlope T r < ε := by
  obtain ⟨C, hC, hm⟩ := binarySlope_bounds (B := 1) zero_lt_one
  have ht : Tendsto (fun k : ℕ => (k : ℝ) / 4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hz : Tendsto (fun k : ℕ => C * Real.exp (-(k : ℝ) / 4)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul C
  obtain ⟨k, hk, hsmall⟩ :=
    ((eventually_ge_atTop (32 : ℕ)).and (hz.eventually_lt_const (half_pos he))).exists
  have hp : 0 < (31000 * (k : ℝ))^2 := by
    have : 0 < k := by omega
    positivity
  refine ⟨(ε/2) / (31000 * (k : ℝ))^2, div_pos (half_pos he) hp, ?_⟩
  filter_upwards [hm, (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (k : ℝ))] with T hT hkT
  intro r hr h1 hb
  have hu := (hT k hk (by rw [one_mul]; exact hkT) r hr h1).2.2
  have hle := (le_div_iff₀ hp).mp hb
  linarith only [hle, hu, hsmall]

/-- A height-dependent binary test is equivalent to the full ordered-pair
test at the same radii. No lower bound on those radii enters the proof. -/
theorem binarySlope_iff_movingPairSlope {r : ℝ → ℝ} (hr : ∀ᶠ T in atTop, 0 < r T)
    (hu : ∀ᶠ T in atTop, r T ≤ 1) :
    Tendsto (fun T => binarySlope T (r T)) atTop (𝓝 0) ↔
      Tendsto (fun T => movingPairSlope T (r T)) atTop (𝓝 0) := by
  constructor
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [eventually_ge_atTop (0 : ℝ), hr] with T ht hp
      exact ha.trans_le (movingPairSlope_nonneg ht hp.le)
    · intro ε he
      obtain ⟨δ, hδ, hm⟩ := movingPairSlope_uniform_of_binary he
      filter_upwards [hr, hu, hm, h.eventually_le_const hδ] with T hp h1 hT hb
      exact hT _ hp h1 hb
  · intro h
    apply squeeze_zero' _ _ h
    · filter_upwards [eventually_ge_atTop (0 : ℝ), hr] with T ht hp
      exact div_nonneg (div_nonneg measureReal_nonneg ht) hp.le
    · filter_upwards [eventually_gt_atTop (2 * Real.pi), hr] with T ht hp
      have ht0 : 0 < T := by linarith [Real.pi_pos]
      have hh := (div_pos hp (scale_pos ht)).le
      rw [binarySlope, movingPairSlope]
      apply div_le_div_of_nonneg_right _ hp.le
      have hn : 0 ≤ pairProbability T (r T / scale T) := div_nonneg measureReal_nonneg ht0.le
      linarith only [pairProbability_le_second ht0 hh, hn]

/-- Prescribing the radii retains the strictly positive gap condition. -/
theorem binarySlope_iff_hmh_and_strict {r : ℝ → ℝ} (hr : ∀ᶠ T in atTop, 0 < r T)
    (hu : ∀ᶠ T in atTop, r T ≤ 1) :
    Tendsto (fun T => binarySlope T (r T)) atTop (𝓝 0) ↔
      HMH ∧ Tendsto (fun T => strictGapAverage T (r T)) atTop (𝓝 0) := by
  apply (binarySlope_iff_movingPairSlope hr hu).trans
  apply moving_slope_iff_hmh_and_strict hr
  filter_upwards [hu, scale_atTop.eventually_ge_atTop 1] with T hw ht
  exact (div_le_one (by linarith : 0 < scale T)).mpr (hw.trans ht)

/-- With adaptive radii the binary law characterizes HMH below any
prescribed envelope, however fast the envelope decreases. -/
theorem hmh_iff_shrinking_binary (b : ℝ → ℝ) (hb : ∀ T, 0 < b T) :
    HMH ↔ ∃ r : ℝ → ℝ, (∀ T, 0 < r T ∧ r T < min 1 (b T)) ∧
      Tendsto r atTop (𝓝 0) ∧ Tendsto (fun T => binarySlope T (r T)) atTop (𝓝 0) := by
  constructor
  · intro hm
    let d := fun T => min (b T) (Real.exp (-T))
    have hd (T : ℝ) : 0 < d T := lt_min (hb T) (by positivity)
    obtain ⟨r, hr, hs⟩ := (hmh_iff_moving_pairs_below d hd).mp hm
    have hp : ∀ T, 0 < r T ∧ r T < min 1 (b T) := fun T =>
      ⟨(hr T).1, (hr T).2.trans_le (min_le_min le_rfl (min_le_left _ _))⟩
    refine ⟨r, hp, ?_, (binarySlope_iff_movingPairSlope
      (Eventually.of_forall fun T => (hr T).1)
      (Eventually.of_forall fun T => (hr T).2.le.trans (min_le_left _ _))).mpr hs⟩
    have hz : Tendsto (fun T : ℝ => Real.exp (-T)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    exact squeeze_zero (fun T => (hr T).1.le)
      (fun T => (hr T).2.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hz
  · rintro ⟨r, hr, _, hs⟩
    exact ((binarySlope_iff_hmh_and_strict (Eventually.of_forall fun T => (hr T).1)
      (Eventually.of_forall fun T => (hr T).2.le.trans (min_le_left _ _))).mp hs).1

theorem hmh_iff_simpleCriticalDensity :
    HMH ↔ Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 1) :=
  (Iff.intro glss_counts_of_horizontal_multiplicity
    (fun h : GLSSCountAsymptotics => h.horizontal)).trans
      (VerticalDisk.glss_iff_adjacent_ties.trans
        zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one)

/-- info: 'RiemannResearch.Analysis.ContourWindowExclusion.binarySlope_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binarySlope_bounds

/-- info: 'RiemannResearch.Analysis.ContourWindowExclusion.binarySlope_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binarySlope_log_bound

/-- info: 'RiemannResearch.Analysis.ContourWindowExclusion.binarySlope_iff_hmh_and_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binarySlope_iff_hmh_and_strict

/-- info: 'RiemannResearch.Analysis.ContourWindowExclusion.hmh_iff_shrinking_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hmh_iff_shrinking_binary

/-- info: 'RiemannResearch.Analysis.ContourWindowExclusion.hmh_iff_simpleCriticalDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hmh_iff_simpleCriticalDensity

/-- info: 'RiemannResearch.Analysis.ContourWindowExclusion.fujiiDyadicThird_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fujiiDyadicThird_actual

end RiemannResearch.Analysis.ContourWindowExclusion
