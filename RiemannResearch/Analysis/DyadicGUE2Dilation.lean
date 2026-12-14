import RiemannResearch.Analysis.DyadicGUE2Tests
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.OrdinateWindowVariance
import RiemannResearch.Analysis.DyadicPrimeGapContourTail
import RiemannResearch.Analysis.DyadicVariancePCC
import RiemannResearch.Analysis.DyadicGapVarianceDuality
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import RiemannResearch.Analysis.DyadicMicroscopicVariance
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicFujiiTriangle
import RiemannResearch.Analysis.MontgomeryGapMesh
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.SampledHorizontalMidpoint
import RiemannResearch.Analysis.SineGapTail
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single family of upper tests for dyadic GUE at order two

The observable is a nonnegative combination of a tent and an adjacent-window
pair count. The lower control at large widths comes from the square in the
actual number variance. There is no Fujii estimate in the proof. The upper
comparison itself remains open. See DyadicGUE2Tests for the test convention.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open MontgomeryPositiveGap DyadicPrimeGapZeroMode DyadicAnchoredSinePairs
open OrdinateWindowVariance ActualZeroOrdinate

/-- Signed error in the factorial triangle with the self-label deleted. -/
def triangleDefect (T r : ℝ) := triangle T r - sineTriangle r

/-- Actual pair weight against the corresponding sine response. -/
def dilationDefect (T r : ℝ) := triangleDefect T (2*r) - 3/2 * triangleDefect T r

/-- In particular, the tie weight is r/2. -/
theorem dilation_weight {r d : ℝ} (hd : 0 ≤ d) :
    tent (2*r) d - 3/2 * tent r d =
      max (r - |d-r|) 0 + tent r d / 2 := by
  unfold tent
  rw [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

theorem triangle_double_lower (T r : ℝ) :
    2 * triangle T r ≤ triangle T (2*r) := by
  unfold triangle
  rw [← mul_div_assoc]
  simp only [Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have H (d : ℝ) (hd : 0 ≤ d) : 2 * tent r d ≤ tent (2*r) d := by
    unfold tent
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    apply max_le
    · linarith [le_max_left (2*r-d) 0]
    · simp
  exact H _ (abs_nonneg _)

private theorem sine_var_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ sineVariance r := by
  unfold sineVariance
  linarith only [(sineTriangle_bounds hr).2]

/-- The cost of doubling the radius is bounded independently of the radius. -/
theorem sineVariance_double_le {r : ℝ} (hr : 0 < r) :
    sineVariance (2*r) ≤ sineVariance r + 1 := by
  have hi := (sineTriangle_increment (show r ≤ 2*r by linarith)).2
  have h : (2 * sineGapMass r + 1 - 2*r)*r ≤ 1 := by
    rcases le_total r 1 with h|h
    · have hb := (sineGapMass_increment_bounds hr.le).2
      rw [show sineGapMass 0 = 0 by simp [sineGapMass]] at hb
      nlinarith
    · have hu := (abs_le.mp (SineGapTail.sinc_sq_tail_error_le hr)).2
      rw [← MontgomeryPrimeTrace.sineGapMass_sub_width_add_half hr.le] at hu
      calc
        _ ≤ 2*(1/(2*Real.pi^2*r)+1/(2*Real.pi^3*r^2))*r :=
          mul_le_mul_of_nonneg_right (by linarith only [hu]) hr.le
        _ ≤ 1 := by
          field_simp
          have hp := Real.pi_gt_three
          nlinarith [mul_le_mul_of_nonneg_right
            (show 2 ≤ Real.pi ^ 2 by nlinarith) (by positivity : 0 ≤ Real.pi * r)]
  unfold sineVariance
  linarith only [hi,h]

/-- The nonnegative remainder keeps the entire integer-count correction
on the extra strip of starting heights as well as the main block. -/
def integerRemainder (T h : ℝ) (k : ℕ) := ∫ v : ℝ,
  (blockCount T h v ^ 2 - blockCount T h v) -
  (2*(k:ℝ)*blockCount T h v - (k:ℝ)*((k:ℝ)+1)*pulse 0 (T+h) v)

theorem integerRemainder_nonneg (T h : ℝ) (k : ℕ) : 0 ≤ integerRemainder T h k := by
  apply integral_nonneg
  intro v
  dsimp only [Pi.zero_apply]
  have hz : ∃ n : ℕ, blockCount T h v = (n:ℝ) := by
    unfold blockCount windowCount windowPulse pulse
    simp only [Set.indicator]
    refine ⟨∑ i ∈ ranks T, if v ∈ Ioc
      (max 0 (2*T+h - cutoffOrdinate (2*T) i - h))
      (min (T+h) (2*T+h - cutoffOrdinate (2*T) i)) then 1 else 0, ?_⟩
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  obtain ⟨n,hn⟩ := hz
  by_cases hv : v ∈ Ioc 0 (T+h)
  · rw [hn,pulse,Set.indicator_of_mem hv]
    rcases le_or_gt n k with hnk|hnk
    · have hm : (n:ℝ) ≤ k := by exact_mod_cast hnk
      nlinarith [sq_nonneg ((n:ℝ)-k)]
    · have hm : (k:ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hnk
      nlinarith [sq_nonneg ((n:ℝ)-k-1)]
  · have hzero : blockCount T h v = 0 := by
      have he : blockCount T h v * pulse 0 (T+h) v = blockCount T h v :=
        windowCount_mul_support _ _ _ _ _
      simpa [pulse,hv] using he.symm
    simp [hzero,pulse,hv]

/-- Exact finite-height lower envelope, including the endpoint cost.
Choosing k=floor(r) recovers the lattice floor as the height grows. -/
theorem triangle_integer_identity {T h : ℝ} (ht : 2*Real.pi < T) (hh : 0 ≤ h) (k : ℕ) :
    triangle T (scale T * h) = scale T *
      (2*(k:ℝ)*(((ranks T).card:ℝ)*h) - (k:ℝ)*((k:ℝ)+1)*(T+h) + integerRemainder T h k) /
        ((ranks T).card : ℝ) := by
  have ht0 : 0 ≤ T := by linarith [Real.pi_pos]
  have hi : Integrable (blockCount T h) := windowCount_integrable _ _ _ _
  have hj : Integrable (fun v => blockCount T h v ^ 2) := windowCount_sq_integrable _ _ _ _
  have hm : (∫ v : ℝ, blockCount T h v) = ((ranks T).card:ℝ)*h := by
    unfold blockCount
    apply integral_windowCount_of_supported _ _ _ _ hh
    intro i hi'
    have hlo := ((mem_ranks_iff ht0).mp hi').2
    have hhi := cutoffOrdinate_le (2*T) i
    constructor <;> linarith
  have hu := hi.const_mul (2*(k:ℝ))
  have hv := (pulse_integrable 0 (T+h)).const_mul ((k:ℝ)*((k:ℝ)+1))
  have ha : Integrable (fun v => blockCount T h v ^ 2 - blockCount T h v) := hj.sub hi
  have hb : Integrable (fun v => 2*(k:ℝ)*blockCount T h v -
      (k:ℝ)*((k:ℝ)+1)*pulse 0 (T+h) v) := hu.sub hv
  rw [triangle_eq_block_factorial ht hh, integerRemainder,
    integral_sub ha hb, integral_sub hu hv,
    integral_const_mul, integral_const_mul, hm, integral_pulse,
    sub_zero, max_eq_left (add_nonneg ht0 hh)]
  ring

/-- In particular, k=floor(r) adds the positive fractional part correction
{r}(1-{r}) to the usual real-valued lower bound r^2-r. -/
theorem triangle_integer_lower {r ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop, 2*(k:ℝ)*r - (k:ℝ)*((k:ℝ)+1) - ε ≤ triangle T r := by
  have hd := contour_scale_intensity.inv₀ one_ne_zero
  rw [inv_one] at hd
  have hw := (scale_atTop.const_div_atTop r).div_atTop
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have hb := ((hd.mul (hw.const_add 1)).const_mul ((k:ℝ)*((k:ℝ)+1))).const_sub (2*(k:ℝ)*r)
  rw [add_zero,one_mul,mul_one] at hb
  filter_upwards [hb.eventually_const_lt (sub_lt_self _ he),
    eventually_gt_atTop (2*Real.pi),contour_scale_intensity.eventually_const_lt zero_lt_one]
      with T ht hT hpos
  have htp : 0 < T := by linarith [Real.pi_pos]
  have hs := DyadicPrimeGapZeroMode.scale_pos hT
  have hn : 0 < ((ranks T).card:ℝ) :=
    (div_pos_iff_of_pos_right (mul_pos htp hs)).mp hpos
  have hi := triangle_integer_identity hT (div_nonneg hr hs.le) k
  rw [mul_div_cancel₀ _ hs.ne'] at hi
  apply ht.le.trans
  rw [hi,inv_div,id_eq]
  have hh := div_nonneg (mul_nonneg hs.le (integerRemainder_nonneg T (r/scale T) k)) hn.le
  apply le_of_sub_nonneg
  convert hh using 1 <;> try rfl
  field_simp
  <;> ring

/-- A lower bound at every fixed unfolded width for actual zeros. The
finite-height errors from both endpoints are absorbed only after taking
the height large with the width fixed. -/
theorem actual_triangle_lower {r ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε) :
    ∀ᶠ T in atTop, r^2-r-ε ≤ triangle T r := by
  filter_upwards [triangle_integer_lower hr he ⌊r⌋₊] with T ht
  apply le_trans _ ht
  nlinarith only [mul_nonneg (sub_nonneg.mpr (Nat.floor_le hr))
    (sub_nonneg.mpr (Nat.lt_floor_add_one r).le)]

/-- The deficit on blowing up a fixed radius by a power of two costs at most
one additional unit per doubling, unconditionally. -/
theorem actual_deficit_dyadic_bound {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) (n : ℕ) :
    ∀ᶠ T in atTop, -triangleDefect T (2^n*r) ≤ sineVariance r + n + ε := by
  have H (k : ℕ) : sineVariance (2^k*r) ≤ sineVariance r + k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      push_cast
      linarith only [ih,sineVariance_double_le (show 0 < (2:ℝ)^k*r by positivity)]
  filter_upwards [actual_triangle_lower (show 0 ≤ (2:ℝ)^n*r by positivity) he] with T ht
  have h := H n
  unfold triangleDefect
  unfold sineVariance at h ⊢
  linarith only [ht,h]

/-- Exact sum with both endpoint errors retained. -/
theorem dilation_sum (T r : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (2/3)^(k+1) * dilationDefect T (2^k*r)) =
      (2/3)^n * triangleDefect T (2^n*r) - triangleDefect T r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, dilationDefect, pow_succ' (2:ℝ) n, mul_assoc (2:ℝ) (2^n) r]
    ring

/-- Even without the upper comparison, a negative discrepancy at r
forces compensating positive weighted error among its larger dilates. -/
theorem dilation_sum_lower {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) (n : ℕ) :
    ∀ᶠ T in atTop, -triangleDefect T r ≤
      (∑ k ∈ Finset.range n, (2/3)^(k+1) * dilationDefect T (2^k*r)) +
        (2/3)^n * (sineVariance r + n + ε) := by
  filter_upwards [actual_deficit_dyadic_bound hr he n] with T ht
  rw [dilation_sum]
  linarith only [mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ (2/3)^n by positivity)]

/-- The one outstanding estimate. No separate simplicity, spacing, or
uniformity in the radius is included here. -/
def DilationUpper : Prop :=
  ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, dilationDefect T r ≤ ε

private theorem upper_iterate (H : DilationUpper) (n : ℕ) :
    ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      triangleDefect T r ≤ (3/32)^n * (2 * (Real.pi^2 * (2*(r:ℝ))^4 / 18)) + ε := by
  induction n with
  | zero =>
    intro r hr ε he
    have hp : (0:ℝ) < r := by exact_mod_cast hr
    filter_upwards [H r hr _ (half_pos he)] with T ht
    unfold dilationDefect triangleDefect at ht
    unfold triangleDefect
    rw [pow_zero,one_mul]
    linarith only [ht,triangle_double_lower T r, (sineTriangle_bounds hp.le).1,
      sineTriangle_le_quartic (show (0:ℝ) ≤ 2*r by positivity)]
  | succ n ih =>
    intro r hr ε he
    filter_upwards [H (r/2) (by positivity) (ε/2) (by positivity),
      ih (r/2) (by positivity) (ε/3) (by positivity)] with T ht hw
    unfold dilationDefect at ht
    push_cast at ht hw
    rw [show (2:ℝ)*((r:ℝ)/2)=(r:ℝ) by ring] at ht
    rw [pow_succ]
    linarith only [ht,hw]

private theorem lower_iterate (H : DilationUpper) (n : ℕ) :
    ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      -triangleDefect T r ≤ (5/6)^n * (sineVariance r + 4) + ε := by
  induction n with
  | zero =>
    intro r hr ε he
    have hp : (0:ℝ) < r := by exact_mod_cast hr
    filter_upwards [actual_deficit_dyadic_bound hp he 0] with T ht
    simp only [pow_zero,one_mul,Nat.cast_zero,add_zero] at ht ⊢
    linarith only [ht]
  | succ n ih =>
    intro r hr ε he
    have hp : (0:ℝ) < r := by exact_mod_cast hr
    filter_upwards [H r hr _ (half_pos he),
      ih (2*r) (by positivity) _ (half_pos he)] with T ht hw
    unfold dilationDefect at ht
    push_cast at hw
    rw [pow_succ]
    have hm : sineVariance (2*r) + 4 ≤ 5/4 * (sineVariance r + 4) := by
      linarith only [sineVariance_double_le hp,sine_var_nonneg hp.le]
    linarith only [ht,hw,he,mul_le_mul_of_nonneg_left hm
      (show (0:ℝ) ≤ (5/6)^n by positivity)]

/-- The upper comparison alone is equivalent to the entire order-two
law for actual projected zeros. Each direction is proved here. -/
theorem dyadicGUE2_iff_dilationUpper : DyadicGUE2 ↔ DilationUpper := by
  rw [dyadicGUE2_iff_rationalVarianceLaw]
  constructor
  · intro hv q hq ε he
    have hp : (0:ℝ) < q := by exact_mod_cast hq
    have ht (r : ℝ) (hr : 0 < r) :
        Tendsto (fun T => triangleDefect T r) atTop (𝓝 0) := by
      simpa only [triangleDefect,sub_self] using
        (triangle_limit_of_variance hv hr).sub_const (sineTriangle r)
    have hd := (ht (2*q) (by positivity)).sub ((ht q hp).const_mul (3/2))
    rw [mul_zero,sub_zero] at hd
    exact (hd.eventually_lt_const he).mono fun _ h => h.le
  · intro H q hq
    apply (fixedWidth_variance_iff (by exact_mod_cast hq.le : (0:ℝ) ≤ q)).mpr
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
    filter_upwards [upper_iterate H n q hq _ (half_pos he),
      lower_iterate H m q hq _ (half_pos he)] with T ht hs
    rw [Real.dist_eq,abs_lt]
    unfold triangleDefect at ht hs
    constructor <;> linarith only [ht,hs,hn,hm]

/-- The same upper test on unscaled argument increments. The scale
factor on pair counts tends to one. No a priori bound on either
individual argument moment is required for the equivalence. -/
theorem dyadicGUE2_iff_argument_dilation :
    DyadicGUE2 ↔ ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop,
        argumentSecond T (2*(r:ℝ)/scale T) - 3/2 * argumentSecond T ((r:ℝ)/scale T) ≤
          sineVariance (2*r) - 3/2 * sineVariance r + ε := by
  have step (r : ℝ) (hr : 0 < r) :
      Tendsto (fun T => ((ranks T).card : ℝ) / (T * scale T) * dilationDefect T r -
        ((argumentSecond T (2*r/scale T) - 3/2 * argumentSecond T (r/scale T)) -
          (sineVariance (2*r) - 3/2 * sineVariance r))) atTop (𝓝 0) := by
    have h (s : ℝ) (hs : 0 < s) :=
      (scaled_triangle_sub_argument_tendsto hs.le).sub
        ((contour_scale_intensity.sub_const 1).mul_const (sineTriangle s))
    have ht := (h (2*r) (by positivity)).sub ((h r hr).const_mul (3/2))
    simp only [sub_self,zero_mul,mul_zero] at ht
    apply ht.congr
    intro T
    unfold dilationDefect triangleDefect
    ring
  constructor
  · intro h r hr ε he
    have hv := dyadicGUE2_iff_rationalVarianceLaw.mp h
    have hp : (0:ℝ) < r := by exact_mod_cast hr
    have ha (s : ℝ) (hs : 0 < s) :
        Tendsto (fun T => argumentSecond T (s/scale T)) atTop (𝓝 (sineVariance s)) := by
      have hv' := (fixedWidth_variance_iff hs.le).mpr (triangle_limit_of_variance hv hs)
      simpa only [sub_zero,sub_sub_cancel] using hv'.sub (variance_sub_argumentSecond_tendsto hs.le)
    exact (((ha (2*r) (by positivity)).sub ((ha r hp).const_mul (3/2))).eventually_lt_const
      (lt_add_of_pos_right _ he)).mono fun _ ht => ht.le
  · intro H
    apply dyadicGUE2_iff_dilationUpper.mpr
    intro r hr ε he
    have hp : (0:ℝ) < r := by exact_mod_cast hr
    filter_upwards [H r hr (ε/4) (by positivity),
      (step r hp).eventually_lt_const (show (0:ℝ) < ε/4 by positivity),
      contour_scale_intensity.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num)] with T ha hb hd
    by_contra! hg
    linarith only [ha,hb,mul_lt_mul_of_pos_left hg (by linarith only [hd] :
      0 < ((ranks T).card:ℝ) / (T * scale T)),mul_lt_mul_of_pos_right hd he]

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.triangle_integer_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triangle_integer_lower

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.dyadicGUE2_iff_argument_dilation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicGUE2_iff_argument_dilation

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.actual_deficit_dyadic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actual_deficit_dyadic_bound

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.dyadicGUE2_iff_dilationUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicGUE2_iff_dilationUpper

end RiemannResearch.Analysis.DyadicGapVarianceDuality
