import RiemannResearch.Analysis.MontgomeryReverseStopLoss
import RiemannResearch.Analysis.SineWindowLogarithm
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.MontgomeryMiddleStopLocalization
import RiemannResearch.Analysis.HighDilationBounds
import RiemannResearch.Analysis.MontgomeryLocalErrorRange
import RiemannResearch.Analysis.MontgomeryLocalStopLoss
import RiemannResearch.Analysis.MontgomeryWidthStopLoss
import RiemannResearch.Analysis.MontgomeryWidthEnvelopes
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryAverageArithmeticTest
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryMiddleFujii
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import Mathlib.Tactic


/-!
# One signed comparison at adjacent widths

The upper comparison below remains open. Its two ends use different
unconditional bounds. The logarithm is on the model side only.
-/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MontgomeryWidthLoss MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroCollisionCertificate



def adjacentResidual (T r : ℝ) := 2 * windowError T (2*r) - 3 * windowError T r

theorem adjacentResidual_middle {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    adjacentResidual T r =
      8 * (middleIntegral T r - modelIntegral r) + windowError T r := by
  unfold adjacentResidual
  linarith only [middleIntegral_error ht hr]

/-- The full chain retains both boundary energies. -/
theorem adjacentResidual_sum (T : ℝ) (R : ℕ → ℝ) (hR : ∀ j, R (j+1) = 2 * R j)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, ((2:ℝ)/3)^j * adjacentResidual T (R j) =
      3 * (((2:ℝ)/3)^n * windowError T (R n) - windowError T (R 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, hR n, adjacentResidual]
    ring

theorem reverse_log_floor :
    ∃ W : ℝ → ℝ, ∀ r : ℝ, 0 < r →
      W (2*r) ≤ 5/4 * W r ∧ ∀ᶠ T : ℝ in atTop, -windowError T r ≤ W r := by
  obtain ⟨B,hB,h⟩ := sineWindowEnergy_log_bounded
  refine ⟨fun r => B + 2 + (4 + Real.log (2+r)) / Real.pi^2, ?_⟩
  intro r hr
  have hl := Real.log_nonneg (show 1 ≤ 2+r by linarith)
  have hp := Real.pi_pos
  constructor
  · have hd := Real.log_le_log (by positivity : 0 < 2+2*r)
      (show 2+2*r ≤ 2*(2+r) by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hd
    have hu : (4 + Real.log (2+2*r)) / Real.pi^2 ≤
        5/4 * ((4 + Real.log (2+r)) / Real.pi^2) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hd,hl,Real.log_two_lt_d9]) (by positivity)
    linarith only [hu,hB]
  · have hm := (unfoldedWindowMean_tendsto r).pow 2
    filter_upwards [eventually_gt_atTop (0:ℝ),
      eventually_unfoldedWindowEnergy_eq_mean_sq_add_variance hr.le,
      hm.eventually_const_le (sub_lt_self _ one_pos)] with T ht he hm'
    have hv : 0 ≤ unfoldedWindowVariance T r := by
      unfold unfoldedWindowVariance
      exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) ht.le
    unfold windowError
    by_cases hr' : 1 ≤ r
    · have hl' := div_le_div_of_nonneg_right
        (show Real.log (2+r) ≤ 4 + Real.log (2+r) by linarith) (sq_nonneg Real.pi)
      linarith only [he,hm',hv,hl',(abs_le.mp (h r hr')).2]
    · have hz : 0 ≤ (4 + Real.log (2+r)) / Real.pi^2 := by positivity
      linarith only [he,hm',hv,hB,hz,hr',(model_bounds hr.le).2]

theorem adjacent_upper (h : Vanishing adjacentResidual) : Vanishing windowError := by
  obtain ⟨C,hc,hC⟩ := energy_envelope
  apply vanish_of_iterates (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)
    (fun r => C * (r+r^2))
  intro n
  induction n with
  | zero =>
    intro q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [hC _ hr.le] with T ht
    rw [pow_zero, one_mul, windowError]
    linarith only [ht,he,(model_bounds hr.le).1,sq_nonneg (q:ℝ)]
  | succ n ih =>
    intro q hq ε he
    have hi := ih (q/2) (by positivity) (ε/4) (by positivity)
    have hs := h (q/2) (by positivity) (ε/4) (by positivity)
    push_cast at hi hs
    filter_upwards [hi,hs] with T hu hv
    rw [adjacentResidual,show 2 * ((q:ℝ)/2) = q by ring] at hv
    rw [pow_succ]
    linarith only [hu,hv,he,show 0 ≤ ((3:ℝ)/4)^n * C * (q:ℝ)^2 by positivity]

theorem adjacent_lower (h : Vanishing adjacentResidual) :
    Vanishing (fun T r => -windowError T r) := by
  obtain ⟨W,hW⟩ := reverse_log_floor
  apply vanish_of_iterates (show (0:ℝ) ≤ 5/6 by norm_num) (by norm_num) W
  intro n
  induction n with
  | zero =>
    intro q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [(hW _ hr).2] with T ht
    simpa only [pow_zero, one_mul] using ht.trans (le_add_of_nonneg_right he.le)
  | succ n ih =>
    intro q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    have hi := ih (2*q) (by positivity) ε he
    push_cast at hi
    filter_upwards [hi,h q hq ε he] with T hu hv
    rw [adjacentResidual] at hv
    rw [pow_succ]
    linarith only [hu,hv,mul_le_mul_of_nonneg_left (hW _ hr).1
      (show 0 ≤ ((5:ℝ)/6)^n by positivity)]

theorem reverseStop_iff_adjacent : ReverseStopTest ↔ Vanishing adjacentResidual := by
  constructor
  · intro h q hq ε he
    have hi := h.limit (2*q) (by positivity)
    push_cast at hi
    filter_upwards [hi.eventually_le_const (show (0:ℝ) < ε/5 by positivity),
      (h.limit q hq).eventually_const_le (show -(ε/5) < 0 by linarith)] with T hu hv
    unfold adjacentResidual
    linarith only [hu,hv]
  · intro h q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    have hm : Tendsto (fun T => primeBlend T q) atTop (𝓝 (modelBlend q)) :=
      primeBlend_tendsto hr
    have hd : 0 < ε/64 := by positivity
    have hi := adjacent_upper h (2*q) (by positivity) _ hd
    have hj := adjacent_upper h (4*q) (by positivity) _ hd
    push_cast at hi hj
    filter_upwards [eventually_gt_atTop (1:ℝ), hi, hj, adjacent_lower h q hq _ hd,
      hm.eventually_const_le (sub_lt_self _ hd)] with T ht hu hv hw hm'
    have hb := local_blend_identity ht hr
    have hn : shortfall windowError T q ≤ ε/64 := max_le hw hd.le
    have hp : 0 ≤ surplus windowError T q := le_max_right _ _
    have hs : nextSurplus T q ≤ 3*(ε/64) := by
      unfold nextSurplus
      linarith only [show surplus windowError T (2*q) ≤ ε/64 from max_le hu hd.le,
        show surplus windowError T (4*q) ≤ ε/64 from max_le hv hd.le]
    linarith only [hb,hn,hp,hs,hu,hv,hw,hm',he]

theorem pcc_counts_of_adjacent (h : Vanishing adjacentResidual) :
    PositiveGapPCC ∧ GLSSCountAsymptotics :=
  pcc_counts_of_reverseStop (reverseStop_iff_adjacent.mpr h)

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.adjacentResidual_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjacentResidual_middle

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.adjacentResidual_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjacentResidual_sum

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.reverse_log_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reverse_log_floor

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.reverseStop_iff_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reverseStop_iff_adjacent

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.pcc_counts_of_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_counts_of_adjacent

end RiemannResearch.Analysis.MontgomeryPrimeTrace
