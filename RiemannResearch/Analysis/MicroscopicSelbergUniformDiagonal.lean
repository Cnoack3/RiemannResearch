import RiemannResearch.Analysis.MicroscopicSelbergDiagonal
import RiemannResearch.Analysis.MontgomeryPrimeProbeLogSpectrum
import RiemannResearch.Analysis.MontgomeryCenteredMertens
import RiemannResearch.Analysis.MontgomeryPrimeLogFourier
import RiemannResearch.Analysis.SelbergPrimeCubeIncrement

/-! # A uniform diagonal estimate for the Selberg comparison

Apply the centered Abel identity on the unscaled log line. Its constant
term is real and drops out of the imaginary part. Thus the discrepancy
is bounded by the *physical* frequency, even when the unfolded interval
grows. The constants below are independent of both height and width.
Source: user-provided cutoff question and the repository's centered Mertens formula.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open MontgomeryPrimeTrace ZeroOrdinate

/-- The real Mertens center makes no contribution to the sine transform. -/
theorem primeLogDiscrepancy_im_bound :
    ∃ C > (0 : ℝ), ∀ {L t : ℝ}, 0 < L → 0 ≤ t →
      |(primeLogDiscrepancy L t).im| ≤ C * t := by
  obtain ⟨D, hD, hR⟩ := logMertensRemainder_inverse_square
  let J := ∫ y in Ioi (0 : ℝ), |logMertensRemainder y|
  have hJ : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
  refine ⟨D + J, by positivity, fun {L t} hL ht => ?_⟩
  have he : |((logMertensRemainder L : ℂ) * phase L t).im| ≤ D * t := by
    have hr : |logMertensRemainder L| ≤ D / L :=
      (hR L hL.le).trans (div_le_div_of_nonneg_left hD.le hL (by nlinarith [sq_nonneg L]))
    have hs : |(phase L t).im| ≤ L*t := by
      have hi : (phase L t).im = Real.sin (L*t) := by simp [phase, Complex.exp_im]
      rw [hi]
      simpa only [abs_of_nonneg (mul_nonneg hL.le ht)] using
        (show |Real.sin (L*t)| ≤ |L*t| from Real.abs_sin_le_abs)
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul]
    exact (mul_le_mul hr hs (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  have hi : ‖∫ y in (0 : ℝ)..L, (logMertensRemainder y : ℂ) * phase y t‖ ≤ J := by
    have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun y => (logMertensRemainder y : ℂ) * phase y t) hL.le
    simp only [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs] at hn
    apply hn.trans
    rw [intervalIntegral.integral_of_le hL.le]
    exact setIntegral_mono_set integrableOn_logMertensRemainder.abs
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ hy => hy.1)
  rw [primeLogDiscrepancy_abel hL, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
    zero_add, add_mul, mul_comm J]
  apply (abs_sub _ _).trans (add_le_add he ((Complex.abs_im_le_norm _).trans ?_))
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left hi ht

/-- Uniform over the entire band, with a quadratic denominator in log Y. -/
theorem primeFourierProbe_im_bound :
    ∃ C > (0 : ℝ), ∀ {Y u : ℝ}, 1 < Y → 0 ≤ u →
      |(primeFourierProbe Y u - primeContinuumProbe u).im| ≤
        C * (2 * Real.pi * u) / (Real.log Y)^2 := by
  obtain ⟨C, hC, hc⟩ := primeLogDiscrepancy_im_bound
  refine ⟨C, hC, fun {Y u} hY hu => ?_⟩
  have hl := Real.log_pos hY
  have hh := hc hl (show 0 ≤ 2 * Real.pi * u / Real.log Y by positivity)
  rw [primeLogDiscrepancy_eq_scaled hl, Real.exp_log (zero_lt_one.trans hY),
    show Real.log Y * (2 * Real.pi * u / Real.log Y) / (2 * Real.pi) = u by field_simp,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    abs_mul, abs_of_pos hl] at hh
  apply (mul_le_mul_iff_right₀ hl).mp
  exact hh.trans_eq (by field_simp)

/-- The integrated sine error is quadratic in physical scale. -/
theorem allPowers_quadratic :
    ∃ C > (0 : ℝ), ∀ {Y b : ℝ}, 1 < Y → 0 < b →
      |allPowers Y b - lowVariance b| ≤ C * (b / Real.log Y)^2 := by
  obtain ⟨C, hC, hc⟩ := primeFourierProbe_im_bound
  refine ⟨4*C, by positivity, fun {Y b} hY hb => ?_⟩
  have hL := Real.log_pos hY
  let f := fun u : ℝ => (primeFourierProbe Y u).im
  let g := fun u : ℝ => Real.pi * u * Real.sinc (Real.pi * u) ^ 2
  have hf : Continuous f := by unfold f primeFourierProbe; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hl : lowVariance b = (2 / Real.pi) * ∫ u in (0 : ℝ)..b, g u := by
    dsimp [g]
    simp_rw [mul_assoc Real.pi]
    rw [lowVariance_eq hb, intervalIntegral.integral_const_mul]
    rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
  rw [allPowers_integral hY b, hl, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < 2 / Real.pi),
    ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hi : |∫ u in (0 : ℝ)..b, (f u - g u)| ≤
      C * (2 * Real.pi * b) / (Real.log Y)^2 * b := by
    rw [← Real.norm_eq_abs]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b)
      (f := fun u => f u - g u) (C := C * (2 * Real.pi * b) / (Real.log Y)^2)
    rw [sub_zero, abs_of_pos hb] at hh
    apply hh
    intro u hu
    rw [uIoc_of_le hb.le] at hu
    dsimp [f, g]
    rw [← continuum_im, ← Complex.sub_im]
    apply (hc hY hu.1.le).trans
    gcongr
    exact hu.2
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 / Real.pi)).trans_eq
  field_simp
  ring

/-- Keep the actual logarithmic endpoint in the low-frequency integral.
No comparability of log Y with log T is needed in this estimate. -/
theorem diagonal_quadratic :
    ∃ C > (0 : ℝ), ∀ {T Y q : ℝ}, 1 < T → 1 < Y → 0 < q →
      |primeDiagonal T (shift T q) (primeCutoff Y) -
        lowVariance (q * (Real.log Y / Real.log T))| ≤ C * (q / Real.log T)^2 := by
  obtain ⟨C, hC, hc⟩ := allPowers_quadratic
  refine ⟨6148 + C, by positivity, fun {T Y q} hT hY hq => ?_⟩
  have hL := Real.log_pos hY
  have ht := Real.log_pos hT
  let b := q * (Real.log Y / Real.log T)
  have hb : 0 < b := by dsimp [b]; positivity
  have he : shift Y b = shift T q := by dsimp [shift, b]; field_simp
  have hs (n : ℕ) (hn : n ∈ primeCutoff Y) := (Finset.mem_filter.mp hn).2
  have hh := higher_power_diagonal_le hY b
  rw [he, primeDiagonal_eq_cosine _ _ _ (zero_lt_one.trans hY).ne' hs,
    ← primeDiagonal_eq_cosine T _ _ (zero_lt_one.trans hT).ne' hs, abs_sub_comm] at hh
  apply (abs_sub_le _ (allPowers Y b) _).trans
  apply (add_le_add hh (hc hY hb)).trans_eq
  dsimp [shift, b]
  field_simp
  ring

/-- On the upper half of the band the lost integral is small independently
of the unfolded width. In particular this error does not grow like q². -/
theorem lowVariance_band {q r : ℝ} (hq : 0 < q) (hr : 1/2 ≤ r) (hr' : r ≤ 1) :
    |lowVariance (q*r) - lowVariance q| ≤ 4 / Real.pi^2 * (1-r) := by
  have hr0 : 0 < r := by linarith
  have ha : q*r ≤ q := mul_le_of_le_one_right hq.le hr'
  let f := fun u : ℝ => u * Real.sinc (Real.pi*u)^2
  have hf : Continuous f := by unfold f; fun_prop
  have hi : |∫ u in q*r..q, f u| ≤ 2 / (Real.pi^2*q) * (q-q*r) := by
    rw [← Real.norm_eq_abs]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := q*r) (b := q)
      (f := f) (C := 2 / (Real.pi^2*q))
    rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hh
    apply hh
    intro u hu
    rw [uIoc_of_le ha] at hu
    have hu0 : 0 < u := (mul_pos hq hr0).trans hu.1
    have huq : q ≤ 2*u := by nlinarith only [hu.1, mul_le_mul_of_nonneg_left hr hq.le]
    dsimp [f]
    rw [abs_of_nonneg (by positivity),
      Real.sinc_of_ne_zero (by positivity : Real.pi*u ≠ 0)]
    have hs := Real.sin_sq_le_one (Real.pi*u)
    generalize Real.sin (Real.pi*u) = w at hs ⊢
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hs hq.le, huq]
  rw [abs_sub_comm, lowVariance_eq hq, lowVariance_eq (mul_pos hq hr0), ← mul_sub]
  change |2 * ((∫ u in (0 : ℝ)..q, f u) - ∫ u in (0 : ℝ)..q*r, f u)| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (q*r)) (hf.intervalIntegrable (q*r) q),
    add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  field_simp
  <;> ring

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
