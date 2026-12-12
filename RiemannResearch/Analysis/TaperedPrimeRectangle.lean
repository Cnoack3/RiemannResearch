import RiemannResearch.Analysis.ActualZeroAbelPairing
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.BandContour
import RiemannResearch.Analysis.FiniteMarkedPrimePrefix
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.PrimeMellinIntegratedPrefix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-frequency signed contour integral for RH

The antiderivative (v − T) exp(iuv) is zero at the observation height.
Applying it to the signed Landau prefix at frequency −u makes the exact
residue weights (T − γ) exp(u(1 / 2 − β)) nonnegative. Only the upward Euler
edge is truncated. The signed omitted integral is kept in the identity.

The step expansion follows the Abel pairing in `ActualZeroAbelPairing`
and the phase cancellation in `PrimeMellinIntegratedPrefix`. No spacing or
density estimate is needed for the test. Its one-sided upper bound remains
an arithmetic obligation.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroAbelPairing ZeroOrdinate MontgomeryPrimeTrace
open PrimeMellinIntegratedPrefix MontgomeryFormFactor

/-- Derivative of (v − T) exp(iuv). -/
def taperWeight (T u v : ℝ) : ℂ :=
  (1 + ((v : ℂ) - T) * (u : ℂ) * Complex.I) * phase u v

/-- A single real observation with no endpoint evaluations. -/
def taperedRectangle (T u : ℝ) : ℝ :=
  (∫ v in (1 : ℝ)..T, taperWeight T u v * finiteMarkedPrimePrefix 4 1 v (-u)).re

/-- The omitted right-edge integral, including its original sign. -/
def taperedTail (T u : ℝ) : ℝ :=
  (∫ v in (1 : ℝ)..T, taperWeight T u v * markedPrimeTail 4 1 v (-u)).re

/-- Every residue at the endpoint has weight zero. -/
def taperedMass (T u : ℝ) : ℝ :=
  realSum T (fun z => (T - z.im) * Real.exp (u * (1 / 2 - z.re)))

private theorem taperWeight_continuous (T u : ℝ) : Continuous (taperWeight T u) := by
  unfold taperWeight phase
  fun_prop

private theorem taperWeight_deriv (T u v : ℝ) :
    HasDerivAt (fun t : ℝ => ((t : ℂ) - T) * phase u t) (taperWeight T u v) v := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) v := Complex.ofRealCLM.hasDerivAt
  apply ((h.sub_const (T : ℂ)).mul (hasDerivAt_ordinateWave u v)).congr_deriv
  unfold ordinateWaveDerivative taperWeight
  ring

private def weightedStep (T u y : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  taperWeight T u t * (if y ≤ t then w else 0)

private theorem weightedStep_integrable (T u y : ℝ) (w : ℂ) (a b : ℝ) :
    IntervalIntegrable (weightedStep T u y w) volume a b := by
  have hs : IntervalIntegrable (fun v : ℝ => if y ≤ v then w else 0) volume a b := by
    have he : (fun v : ℝ => if y ≤ v then w else 0) =
        (Ici y).indicator (fun _ => w) := by
      funext v
      simp [indicator]
    rw [he, intervalIntegrable_iff]
    exact (intervalIntegrable_const (c := w) (μ := volume) (a := a) (b := b)).def'.indicator
      measurableSet_Ici
  exact hs.continuousOn_mul (taperWeight_continuous T u).continuousOn

private theorem weightedStep_integral {T y : ℝ} (hy : 1 ≤ y) (hyT : y ≤ T)
    (u : ℝ) (w : ℂ) :
    (∫ t in (1 : ℝ)..T, weightedStep T u y w t) =
      (((T : ℂ) - y) * phase u y) * w := by
  have hbefore : (∫ t in (1 : ℝ)..y, weightedStep T u y w t) = 0 := by
    calc
      _ = ∫ _t in (1 : ℝ)..y, (0 : ℂ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hy
        intro t ht
        simp [weightedStep, not_le.mpr ht.2]
      _ = _ := by simp
  have hafter : (∫ t in y..T, weightedStep T u y w t) =
      (∫ t in y..T, taperWeight T u t) * w := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr_Ioo_of_le hyT
    intro t ht
    simp [weightedStep, ht.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (weightedStep_integrable T u y w 1 y) (weightedStep_integrable T u y w y T),
    hbefore, zero_add, hafter, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => taperWeight_deriv T u t) ((taperWeight_continuous T u).intervalIntegrable y T)]
  ring

/-- The full complex integral has vanishing imaginary part and explicitly
positive weights on the interior, including at multiple and tied zeros. -/
theorem tapered_full_integral {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    (∫ v in (1 : ℝ)..T, taperWeight T u v * markedPrimePrefix 1 v (-u)) =
      (taperedMass T u : ℂ) := by
  classical
  let w (z : ℂ) := (zeroMult z : ℂ) * Complex.exp (((-u : ℝ) : ℂ) * (z - 1 / 2))
  calc
    _ = ∫ v in (1 : ℝ)..T, ∑ z ∈ cutoff T, weightedStep T u z.im (w z) v := by
      apply intervalIntegral.integral_congr_Ioo_of_le hT
      intro v hv
      simp only [markedPrimePrefix_eq_landauSum zero_lt_one bandContour_base,
        landauSum, sum, cutoff_eq_filter hv.2.le, Finset.sum_filter, Finset.mul_sum,
        weightedStep, w]
    _ = ∑ z ∈ cutoff T, ∫ v in (1 : ℝ)..T, weightedStep T u z.im (w z) v := by
      apply intervalIntegral.integral_finsetSum
      intro z _
      exact weightedStep_integrable T u z.im (w z) 1 T
    _ = _ := by
      unfold taperedMass realSum
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨hzero,hp,hle⟩ := mem_cutoff.mp hz
      rw [weightedStep_integral (one_lt_im_of_positive_zero hzero hp).le hle]
      have hcancel : phase u z.im * phase (-u) z.im = 1 := by rw [← phase_add]; simp
      dsimp only [w]
      rw [exp_centered_eq, show -u * (z.re - 1 / 2) = u * (1 / 2 - z.re) by ring]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast]
      linear_combination ((T : ℂ) - z.im) * (zeroMult z : ℂ) *
        (Real.exp (u * (1 / 2 - z.re)) : ℂ) * hcancel

private theorem neg_logTwo {u : ℝ} (hu : 0 ≤ u) : -u ≤ Real.log (2 : ℕ) :=
  (neg_nonpos.mpr hu).trans (Real.log_nonneg (by norm_num))

/-- Exact signed identity for the fixed cutoff, retaining the whole omitted integral. -/
theorem tapered_rectangle_identity {T u : ℝ} (hT : 1 ≤ T) (hu : 0 ≤ u) :
    taperedRectangle T u + taperedTail T u = taperedMass T u := by
  have hp := markedPrefix_intervalIntegrable zero_lt_one bandContour_base hT (-u)
  have hq : IntervalIntegrable (markedPrimeTail 4 1 · (-u)) volume 1 T :=
      (markedPrimeTail_continuous (q := 2) (X := 4) le_rfl
        (by norm_num) (neg_logTwo hu) 1).intervalIntegrable 1 T
  have hk := (taperWeight_continuous T u).continuousOn (s := uIcc 1 T)
  have he : (∫ v in (1 : ℝ)..T, taperWeight T u v * finiteMarkedPrimePrefix 4 1 v (-u)) =
      (∫ v in (1 : ℝ)..T, taperWeight T u v * markedPrimePrefix 1 v (-u)) -
      (∫ v in (1 : ℝ)..T, taperWeight T u v * markedPrimeTail 4 1 v (-u)) := by
    rw [← intervalIntegral.integral_sub (hp.continuousOn_mul hk) (hq.continuousOn_mul hk)]
    apply intervalIntegral.integral_congr_Ioo_of_le hT
    intro v hv
    have h := markedPrimePrefix_sub_finite (q := 2) (X := 4) le_rfl (by norm_num)
      (neg_logTwo hu) zero_lt_one bandContour_base v
    rw [if_neg (not_lt.mpr hv.1.le)] at h
    try dsimp only
    rw [← mul_sub, ← h, sub_sub_cancel]
  rw [taperedRectangle, he, tapered_full_integral hT, Complex.sub_re, Complex.ofReal_re,
    taperedTail, sub_add_cancel]

/-- Uniform control of the omitted prime series at negative frequency. -/
theorem tapered_tail_le {T u : ℝ} (hT : 1 ≤ T) (hu : 0 ≤ u) :
    |taperedTail T u| ≤ T * (markedPrefixRadius 2 * (1 + u * T)) := by
  have hR := markedPrefixRadius_nonneg (q := 2) le_rfl
  have hp : 0 < T := zero_lt_one.trans_le hT
  have hbound (v : ℝ) (hv : v ∈ uIoc 1 T) :
      ‖taperWeight T u v * markedPrimeTail 4 1 v (-u)‖ ≤
        (1 + u * T) * markedPrefixRadius 2 := by
    rw [uIoc_of_le hT] at hv
    have he := norm_markedPrimePrefix_sub_finite (q := 2) le_rfl (neg_logTwo hu)
      zero_lt_one bandContour_base v
    rw [markedPrimePrefix_sub_finite (q := 2) le_rfl le_rfl (neg_logTwo hu)
      zero_lt_one bandContour_base, if_neg (not_lt.mpr hv.1.le)] at he
    have hk : ‖taperWeight T u v‖ ≤ 1 + u * T := by
      rw [taperWeight, norm_mul, phase_norm, mul_one]
      apply (norm_add_le _ _).trans
      rw [norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hv.2), abs_of_nonneg hu]
      linarith only [mul_nonneg hu (zero_le_one.trans hv.1.le)]
    rw [norm_mul]
    exact mul_le_mul hk he (norm_nonneg _) (by positivity)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := T)
    (f := fun v => taperWeight T u v * markedPrimeTail 4 1 v (-u)) hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hT)] at hi
  calc
    _ ≤ _ := (Complex.abs_re_le_norm _).trans hi
    _ ≤ _ := by linarith only [mul_nonneg (by positivity : 0 ≤ 1 + u*T) hR]

theorem tapered_cost :
    ∀ᶠ T : ℝ in atTop, (Ncount 0 T : ℝ) +
      markedPrefixRadius 2 * (1 + (Real.log T)^2 * T) ≤ T^2 := by
  obtain ⟨C,hC,hcount⟩ := exists_count_le_height_log
  let R := markedPrefixRadius 2
  have hR : 0 ≤ R := markedPrefixRadius_nonneg (q := 2) le_rfl
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    Real.tendsto_log_atTop).const_mul (C + 2*R)
  simp only [Function.comp_apply, mul_zero] at hlim
  filter_upwards [eventually_ge_atTop (9 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hlim.eventually_lt_const zero_lt_one] with T hT hL hsmall
  have hp : 0 < T := by linarith
  change (C + 2*R) * ((Real.log T)^2 * Real.exp (-(Real.log T))) < 1 at hsmall
  rw [Real.exp_neg, Real.exp_log hp, ← mul_assoc, ← div_eq_mul_inv,
    div_lt_iff₀ hp, one_mul] at hsmall
  have hsq : Real.log T ≤ (Real.log T)^2 := by nlinarith only [hL]
  have hr := le_mul_of_one_le_right hR (one_le_mul_of_one_le_of_one_le
    (hL.trans hsq) (by linarith : 1 ≤ T))
  change (Ncount 0 T : ℝ) + R * (1 + (Real.log T)^2 * T) ≤ T^2
  linarith only [hcount T hT, hr, mul_le_mul_of_nonneg_left hsq (mul_nonneg hC.le hp.le),
    mul_lt_mul_of_pos_right hsmall hp]

/-- The one-sided bound follows under RH at all sufficiently large heights. -/
theorem eventually_tapered_rectangle_le_of_RH (h : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, taperedRectangle T ((Real.log T)^2) ≤ T^3 := by
  have hall := (cofinal_fejer_critical_line_iff.symm.trans
    cofinal_fejer_critical_line_iff_RH).mpr h
  filter_upwards [eventually_ge_atTop (1 : ℝ), tapered_cost] with T hT hc
  have hp := zero_lt_one.trans_le hT
  have hm : taperedMass T ((Real.log T)^2) ≤ (Ncount 0 T : ℝ) * T := by
    calc
      _ ≤ realSum T (fun _ => 1 * T) := by
        apply realSum_mono
        intro z hz
        rw [hall T z hz, sub_self, mul_zero, Real.exp_zero, mul_one, one_mul]
        exact sub_le_self _ (mem_cutoff.mp hz).2.1.le
      _ = _ := by rw [realSum_mul_const T (fun _ => 1), realSum_one]
  have he := tapered_rectangle_identity hT (sq_nonneg (Real.log T))
  have hr := (abs_le.mp (tapered_tail_le hT (sq_nonneg (Real.log T)))).1
  linarith only [he, hr, hm, mul_le_mul_of_nonneg_left hc hp.le]

/-- A single fixed left-hand zero eventually defeats the test at every height. -/
theorem eventually_tapered_rectangle_gt_of_left {B : ℝ} {z : ℂ}
    (hz : z ∈ cutoff B) (hd : 0 < 1 / 2 - z.re) :
    ∀ᶠ T : ℝ in atTop, T^3 < taperedRectangle T ((Real.log T)^2) := by
  classical
  filter_upwards [eventually_gt_atTop (8 : ℝ), eventually_ge_atTop (2*z.im),
    Real.tendsto_log_atTop.eventually_ge_atTop (3 / (1 / 2 - z.re)),
    tapered_cost] with T hT hγ hL hc
  obtain ⟨hzero,hpos,_⟩ := mem_cutoff.mp hz
  have hp : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hpow : T^3 ≤ Real.exp ((Real.log T)^2 * (1 / 2 - z.re)) := by
    have h : 3 * Real.log T ≤ (Real.log T)^2 * (1 / 2 - z.re) := by
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hL) hlog]
    calc
      _ = Real.exp ((3:ℕ) * Real.log T) := by rw [Real.exp_nat_mul, Real.exp_log hp]
      _ ≤ _ := Real.exp_le_exp.mpr (by simpa only [Nat.cast_ofNat] using h)
  have hzT : z ∈ cutoff T := mem_cutoff.mpr ⟨hzero,hpos,by linarith⟩
  have hmult : (1:ℝ) ≤ zeroMult z := by
    exact_mod_cast (show 1 ≤ zeroMult z from multiplicity_pos hzT)
  have hm : 4 * T^3 ≤ taperedMass T ((Real.log T)^2) := by
    let g := fun w : ℂ => (T-w.im) * Real.exp ((Real.log T)^2 * (1 / 2-w.re))
    have hg (w : ℂ) (hw : w ∈ cutoff T) : 0 ≤ g w :=
      mul_nonneg (sub_nonneg.mpr (mem_cutoff.mp hw).2.2) (Real.exp_pos _).le
    calc
      _ ≤ g z := mul_le_mul (by linarith : 4 ≤ T-z.im) hpow (by positivity)
        (by linarith : 0 ≤ T-z.im)
      _ ≤ (zeroMult z : ℝ) * g z := le_mul_of_one_le_left (hg z hzT) hmult
      _ ≤ _ := Finset.single_le_sum (f := fun w => (zeroMult w : ℝ) * g w)
        (fun w hw => mul_nonneg (Nat.cast_nonneg _) (hg w hw)) hzT
  have h1 : 1 ≤ T := by linarith
  have he := tapered_rectangle_identity h1 (sq_nonneg (Real.log T))
  have hr := (abs_le.mp (tapered_tail_le h1 (sq_nonneg (Real.log T)))).2
  have ht := mul_le_mul_of_nonneg_left hc hp.le
  linarith only [hm, he, hr, ht, mul_nonneg hp.le (Nat.cast_nonneg (Ncount 0 T) :
    0 ≤ (Ncount 0 T : ℝ)), show 0 < T^3 by positivity]

/-- Only a one-sided bound for a single signed integral is required on a
cofinal set. In particular the test needs no height regularity assumption. -/
theorem cofinal_tapered_rectangle_iff_RH :
    (∃ᶠ T : ℝ in atTop, taperedRectangle T ((Real.log T)^2) ≤ T^3) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    have hl (T : ℝ) (z : ℂ) (hz : z ∈ cutoff T) : 1 / 2 ≤ z.re := by
      by_contra! hbad
      exact h (eventually_tapered_rectangle_gt_of_left hz (sub_pos.mpr hbad) |>.mono
        (fun _ ht => not_le.mpr ht))
    apply (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mp
    intro T z hz
    have hr := hl T _ (reflect_mem hz)
    rw [Zeta23.reflect_re] at hr
    linarith only [hr, hl T z hz]
  · exact fun h => (eventually_tapered_rectangle_le_of_RH h).frequently

#print axioms tapered_full_integral
#print axioms tapered_rectangle_identity
#print axioms cofinal_tapered_rectangle_iff_RH

end RiemannResearch.Analysis.PrimeCountingWindow
