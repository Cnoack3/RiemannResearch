import RiemannResearch.Analysis.DyadicFujiiTriangle
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import RiemannResearch.Analysis.DyadicPrimeGapContourTail
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.DyadicMicroscopicVariance
import RiemannResearch.Analysis.ActualChronologicalHalfTurn
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.SineGapTail
import RiemannResearch.Analysis.SampledHorizontalMidpoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A sharper bound from the full prefix second moment

Goldston, Lee, Schettler and Suriajaya, https://arxiv.org/pdf/2503.15449#page=4,
Proposition 2, (5.6), supplies the external estimate `FujiiArgumentEstimate`.
Subtract the two prefix main terms at exactly the same physical shift.
The logarithmic sine variance cancels that main term up to a bounded cost.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open ActualZeroOrdinate ActualZeroDiscrepancy DyadicPrimeGapZeroMode MontgomeryPositiveGap

private theorem tail_lower {u : ℝ} (hu : 1 ≤ u) :
    1 / (2 + u) / Real.pi ^ 2 ≤ 2 * sineGapMass u + 1 - 2 * u := by
  have hp := zero_lt_one.trans_le hu
  have hb := (abs_le.mp (SineGapTail.sinc_sq_tail_error_le hp)).1
  rw [← MontgomeryPrimeTrace.sineGapMass_sub_width_add_half hp.le] at hb
  suffices 1 / (2 + u) / Real.pi ^ 2 ≤
      2 * (1 / (2 * Real.pi ^ 2 * u) - 1 / (2 * Real.pi ^ 3 * u ^ 2)) by
    linarith only [this, hb]
  field_simp
  nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp.le]

/-- For q ≥ 1 the derivative of the reference variance dominates
the derivative of the logarithmic main term. -/
theorem sineVariance_log_lower {q : ℝ} (hq : 1 ≤ q) :
    Real.log (2 + q) / Real.pi ^ 2 - Real.log 3 / Real.pi ^ 2 ≤ sineVariance q := by
  let f := fun u : ℝ => sineVariance u - Real.log (2 + u) / Real.pi ^ 2
  have hd (u : ℝ) (hu : u ∈ Ici (1 : ℝ)) : HasDerivAt f
      (2 * sineGapMass u + 1 - 2 * u - 1 / (2 + u) / Real.pi ^ 2) u := by
    have hn : 2 + u ≠ 0 := by linarith [show 1 ≤ u from hu]
    have hs := ((sineTriangle_hasDerivAt u).add (hasDerivAt_id' u)).sub
      ((hasDerivAt_id' u).pow 2)
    have hl := (((hasDerivAt_id' u).const_add 2).log hn).div_const (Real.pi ^ 2)
    simpa [f, sineVariance] using! hs.sub hl
  have hm : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hd u (interior_subset hu)).deriv]
      exact sub_nonneg.mpr (tail_lower (interior_subset hu))
  have hi := hm (mem_Ici.mpr (le_refl (1 : ℝ))) (mem_Ici.mpr hq) hq
  dsimp only [f] at hi
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at hi
  have hv : 0 ≤ sineVariance 1 := by
    unfold sineVariance
    linarith only [(sineTriangle_bounds zero_le_one).1]
  linarith only [hi, hv]

private def prefixModel (A X h : ℝ) :=
  let l := Real.log (2 + h * (Real.log X / (2 * Real.pi)))
  l / Real.pi ^ 2 + A * Real.sqrt l

private theorem prefixModel_tendsto {q c : ℝ} (hq : 0 < q) (hc : 0 < c) (A : ℝ) :
    Tendsto (fun T => prefixModel A (c * T) (q / scale T)) atTop
      (𝓝 (Real.log (2 + q) / Real.pi ^ 2 + A * Real.sqrt (Real.log (2 + q)))) := by
  have ha := ((scale_atTop.const_div_atTop q).mul_const (Real.log c)).add (width_log_tendsto q)
  have hb : Tendsto (fun T => q / scale T * (Real.log (c * T) / (2 * Real.pi))) atTop (𝓝 q) := by
    have he : (0 * Real.log c + 2 * Real.pi * q) / (2 * Real.pi) = q := by
      rw [zero_mul, zero_add, mul_div_cancel_left₀ _ (by positivity)]
    have hd := ha.div_const (2 * Real.pi)
    rw [he] at hd
    apply hd.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    rw [Real.log_mul hc.ne' ht.ne']
    ring
  have hl := (hb.const_add 2).log (by positivity)
  exact (hl.div_const (Real.pi ^ 2)).add (hl.sqrt.const_mul A)

theorem argumentSecond_prefix_difference (T : ℝ) (h : ℝ) :
    argumentSecond T h =
      ((∫ t in (0 : ℝ)..2 * T, (discrepancy (t + h) - discrepancy t) ^ 2) -
        (∫ t in (0 : ℝ)..T, (discrepancy (t + h) - discrepancy t) ^ 2)) / T := by
  have hi (a b : ℝ) : IntervalIntegrable
      (fun t => (discrepancy (t + h) - discrepancy t) ^ 2) volume a b := by
    simpa only [Real.norm_eq_abs, sq_abs] using discrepancy_increment_pow_intervalIntegrable h a b 2
  unfold argumentSecond
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (2 * T)),
    add_sub_cancel_left]

private theorem dyadic_prefix_upper (hf : FujiiArgumentEstimate) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ h : ℝ, 0 < h → h ≤ 1 →
      argumentSecond T h ≤ 2 * prefixModel A (2 * T) h - prefixModel (-A) T h := by
  obtain ⟨A, hA, h⟩ := hf
  refine ⟨A, hA, ?_⟩
  have ht2 : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop (by norm_num)
  filter_upwards [h, ht2.eventually h, eventually_gt_atTop (0 : ℝ)] with T h1 h2 ht
  intro w hw hle
  have lo := (abs_le.mp (h1 w hw hle)).1
  have hi := (abs_le.mp (h2 w hw hle)).2
  rw [argumentSecond_prefix_difference T w, div_le_iff₀ ht]
  dsimp only [prefixModel]
  simp only [div_eq_mul_inv] at lo hi ⊢
  linarith only [lo, hi]

/-- The full prefix estimate improves the logarithmic upper error to a
square root of a logarithm. The height threshold may depend on the radius. -/
theorem triangle_sqrt_log_of_prefix (hf : FujiiArgumentEstimate) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℝ, 1 ≤ q → ∀ᶠ T in atTop,
      triangle T q - sineTriangle q ≤ B * Real.sqrt (Real.log (2 + q)) := by
  obtain ⟨A, hA, hb⟩ := dyadic_prefix_upper hf
  have hl : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨3 * A + (Real.log 3 / Real.pi ^ 2 + 1), by positivity, ?_⟩
  intro q hq
  have hp := zero_lt_one.trans_le hq
  have h1 := prefixModel_tendsto hp (c := 1) zero_lt_one (-A)
  simp only [one_mul] at h1
  have h2 := prefixModel_tendsto hp (c := 2) (by norm_num) A
  have hu := triangle_error_of_argument_upper hp.le ((h2.const_mul 2).sub h1)
    (by
      filter_upwards [hb, eventually_gt_atTop (2 * Real.pi),
        (scale_atTop.const_div_atTop q).eventually_le_const zero_lt_one] with T ht hT hw
      exact ht _ (div_pos hp (scale_pos hT)) hw) zero_lt_one
  have hs : 1 ≤ Real.sqrt (Real.log (2 + q)) := by
    have hlog : 1 ≤ Real.log (2 + q) := (Real.le_log_iff_exp_le (by linarith)).mpr
      (Real.exp_one_lt_three.le.trans (by linarith))
    simpa using Real.sqrt_le_sqrt hlog
  filter_upwards [hu] with T hT
  linarith only [hT, sineVariance_log_lower hq,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ Real.log 3 / Real.pi ^ 2 + 1 by positivity)]

theorem triangleLogUpper_of_prefix (hf : FujiiArgumentEstimate) : TriangleLogUpper := by
  obtain ⟨B, hB, h⟩ := triangle_sqrt_log_of_prefix hf
  refine ⟨B, hB, ?_⟩
  intro q hq
  have hs : Real.sqrt (Real.log (2 + q)) ≤ Real.log (2 + q) :=
    Real.sqrt_le_self_iff.mpr (Or.inr ((Real.le_log_iff_exp_le (by linarith)).mpr
      (Real.exp_one_lt_three.le.trans (by linarith))))
  filter_upwards [h q hq] with T ht
  exact ht.trans (mul_le_mul_of_nonneg_left (hs.trans
    (Real.log_le_log (by linarith) (by linarith))) hB)

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.triangle_sqrt_log_of_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triangle_sqrt_log_of_prefix

end RiemannResearch.Analysis.DyadicGapVarianceDuality
