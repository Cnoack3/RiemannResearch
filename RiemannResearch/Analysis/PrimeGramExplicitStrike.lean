import RiemannResearch.Analysis.PrimeGramSharp
import RiemannResearch.Analysis.PrimeGramFactorialScan
import RiemannResearch.Analysis.PrimeGramStopLoss

/-! # The explicit single-strike bound for actual inclusive dyadic pairs

The estimates and proof strategy follow `PRIME_ORDINATE_GRAM_CURVATURE.md`, sections 2 and 4. -/
noncomputable section
open Set Finset MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature
open MontgomeryPositiveGap DyadicAnchoredSinePairs

def triangularPrimeModel (T s : ℝ) := ∫ u in (0:ℝ)..s,(s-u)*rawDet T u

theorem triangularPrimeModel_le {T s : ℝ} (ht : 1 < T) (hs : 0 ≤ s) :
    triangularPrimeModel T s ≤ (Real.pi^2/36)*(1+6/Real.log T)*s^4 := by
  let c := Real.pi^2/3+Real.pi^2*(2/Real.log T)
  have h (u : ℝ) := (pair_bound_of_one_sided_cdf ht (prime_cdf_one_sided ht) u).2
  have hc : Continuous (rawDet T) := by
    unfold rawDet MontgomeryPrimeTrace.primeOnlyKernel MontgomeryPrimeTrace.centeredLogPhase
    fun_prop
  calc
    triangularPrimeModel T s ≤ ∫ u in (0:ℝ)..s,(s-u)*(c*u^2) := by
      apply intervalIntegral.integral_mono_on hs
        (((continuous_const.sub continuous_id).mul hc).intervalIntegrable _ _)
        ((show Continuous (fun u : ℝ ↦ (s-u)*(c*u^2)) by fun_prop).intervalIntegrable _ _)
      intro u hu
      exact mul_le_mul_of_nonneg_left (h u) (sub_nonneg.mpr hu.2)
    _ = _ := by
      have id (u : ℝ) : (s-u)*(c*u^2)=(s*c)*u^2-c*u^3 := by ring
      simp_rw [id]
      rw [intervalIntegral.integral_sub
        ((show Continuous (fun u : ℝ ↦ (s*c)*u^2) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun u : ℝ ↦ c*u^3) by fun_prop).intervalIntegrable _ _)]
      simp only [intervalIntegral.integral_const_mul,integral_pow]
      dsimp [c]
      norm_num
      ring

theorem cubic_inclusive_of_signed_strike {T q e : ℝ} (ht : 1 < T) (hq : 0 < q)
    (hm : 0 < mass (block T))
    (hscan : dyadicLabelScan T 2 (4*q/3) ≤ triangularPrimeModel T (4*q/3)+e) :
    dyadicInclusiveClusters T 2 q ≤ (64*Real.pi^2/243)*(1+6/Real.log T)*q^3+3*e/q := by
  let K := Real.pi^2/36*(1+6/Real.log T)
  have hS : dyadicLabelScan T 2 ((4/3:ℝ)*q) ≤ K*((4/3:ℝ)*q)^(3+1)+e := by
    rw [show (4/3:ℝ)*q=4*q/3 by ring]
    have htq := triangularPrimeModel_le (T:=T) (s:=4*q/3) ht (by positivity)
    exact hscan.trans (by dsimp [K]; linarith)
  have H := dyadic_cluster_single_strike T 2 3 hq (by norm_num : 1 < (4/3:ℝ)) hm hS
  exact H.trans_eq (by dsimp [K];field_simp [hq.ne'] <;> ring)

open SignedOccurrenceSlidingDetector PrimeMellinJumps DyadicHMHContour

/-- The normalized factorial scan in (12), at physical window width s/L. -/
def zeroModePairStrike (T s : ℝ) : ℝ :=
  s * factorialScan 1 T (2*T) (s / unfoldingScale T) / (2 * mass (block T))

/-- The unordered inclusive count per anchor, computed from zero-mode jumps.
The subtraction in orderedInclusive removes each occurrence paired with itself. -/
def zeroModeInclusivePairs (T q : ℝ) : ℝ :=
  orderedInclusive (heights T (2*T)) (fun t ↦ jumpMoment 1 t 0 0) (q / unfoldingScale T) /
    (2 * mass (block T))

theorem zeroModePairStrike_secant {T q h : ℝ} (ht : 1 < T) (hq : 0 < q) (hh : q < h)
    (hm : 0 < mass (block T)) :
    (h - q) * zeroModeInclusivePairs T q ≤ zeroModePairStrike T h - zeroModePairStrike T q := by
  have hL := scale_pos ht
  have H := zeroMode_inclusive_secant T (2*T) (div_pos hq hL) ((div_lt_div_iff_of_pos_right hL).mpr hh)
  have K := mul_le_mul_of_nonneg_left H (show 0 ≤ unfoldingScale T / (2 * mass (block T)) by positivity)
  let L := unfoldingScale T
  let N := 2 * mass (block T)
  let O := orderedInclusive (heights T (2*T)) (fun t ↦ jumpMoment 1 t 0 0) (q/L)
  let F s := factorialScan 1 T (2*T) (s/L)
  have hL' : L ≠ 0 := hL.ne'
  have hN : N ≠ 0 := by dsimp [N]; positivity
  change (h-q)*(O/N) ≤ h*F h/N - q*F q/N
  calc
    _ = (L/N)*((h/L-q/L)*O) := by field_simp [hL', hN] <;> ring
    _ ≤ (L/N)*((h/L)*F h-(q/L)*F q) := K
    _ = _ := by field_simp [hL', hN] <;> ring

/-- The numerical single-strike corollary directly for the signed contour
factorial scan and the actual dyadic zero-mode jumps. -/
theorem cubic_inclusive_of_zeroMode_strike {T q e : ℝ} (ht : 1 < T) (hq : 0 < q)
    (hm : 0 < mass (block T))
    (hscan : zeroModePairStrike T (4*q/3) ≤ triangularPrimeModel T (4*q/3) + e) :
    zeroModeInclusivePairs T q ≤ (64*Real.pi^2/243)*(1+6/Real.log T)*q^3 + 3*e/q := by
  have hL := scale_pos ht
  have hT : T ≤ 2*T := by linarith
  have hties : 0 ≤ prefixTies (2*T) - prefixTies T := sub_nonneg.mpr (monotone_prefix_ties hT)
  have hf := hties.trans ((scan_bounds_and_attains zero_lt_one
    ActualZeroReciprocalConstant.cutoff_one_empty hT).1 (q / unfoldingScale T) (div_pos hq hL))
  have hS : 0 ≤ zeroModePairStrike T q := div_nonneg (mul_nonneg hq.le hf) (by positivity)
  have hsec := zeroModePairStrike_secant ht hq (show q < 4*q/3 by linarith) hm
  have hJ := triangularPrimeModel_le (T := T) (s := 4*q/3) ht (by positivity)
  have H := hsec.trans ((sub_le_self _ hS).trans (hscan.trans (add_le_add hJ (le_refl e))))
  let P := zeroModeInclusivePairs T q
  calc
    P = (3/q)*((4*q/3-q)*P) := by field_simp [hq.ne'] <;> ring
    _ ≤ (3/q)*((Real.pi^2/36)*(1+6/Real.log T)*(4*q/3)^4 + e) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by field_simp [hq.ne', (Real.log_pos ht).ne'] <;> ring

end RiemannResearch.Analysis.PrimeGramCurvature
