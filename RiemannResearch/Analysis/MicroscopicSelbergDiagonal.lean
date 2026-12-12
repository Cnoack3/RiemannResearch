import RiemannResearch.Analysis.MontgomeryPrimeProbeEnergy
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.RH.WeilExplicitFormula.Chebyshev
import RiemannResearch.Analysis.SelbergPrimeCubeIncrement

/-! # Selberg's full prime diagonal

We integrate the imaginary part of the actual Mangoldt Fourier sum and
control the higher prime powers by the explicit Chebyshev defect estimate.
This proves the low-frequency diagonal limit in
`RIEMANN_MICROSCOPIC_SELBERG_TRACE_20261125.md`.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open MontgomeryPrimeTrace MontgomeryPositiveGap ArithmeticFunction

/-- Contribution of the ramp on the unit band. -/
def lowVariance (q : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, (1 - Real.cos (2 * Real.pi * q * x)) / x) / Real.pi ^ 2

/-- Tail of the constant part of the sine structure factor. -/
def highVariance (q : ℝ) : ℝ :=
  (∫ x in Ioi (1 : ℝ), (1 - Real.cos (2 * Real.pi * q * x)) / x ^ 2) / Real.pi ^ 2

theorem lowVariance_eq {q : ℝ} (hq : 0 < q) :
    lowVariance q = 2 * ∫ u in (0 : ℝ)..q, u * Real.sinc (Real.pi * u) ^ 2 := by
  let f := fun u : ℝ => u * Real.sinc (Real.pi * u) ^ 2
  have e : (fun x : ℝ => (1 - Real.cos (2 * Real.pi * q * x)) / x) =
      fun x => (2 * Real.pi ^ 2 * q) * f (x * q) := by
    funext x
    by_cases hx : x = 0
    · simp [hx, f]
    dsimp [f]
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (mul_ne_zero hx hq.ne')),
      show 2 * Real.pi * q * x = 2 * (Real.pi * (x * q)) by ring, Real.cos_two_mul_eq_one_sub]
    field_simp [Real.pi_ne_zero, hx, hq.ne']
    ring
  rw [lowVariance, e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right f hq.ne', one_mul, zero_mul, smul_eq_mul]
  change (2 * Real.pi ^ 2 * q) * (q⁻¹ * _) / Real.pi ^ 2 = 2 * ∫ u in (0 : ℝ)..q, f u
  field_simp [Real.pi_ne_zero, hq.ne']

theorem highVariance_eq {q : ℝ} (hq : 0 < q) :
    highVariance q = 2 * q * ∫ u in Ioi q, Real.sinc (Real.pi * u) ^ 2 := by
  let f := fun u : ℝ => Real.sinc (Real.pi * u) ^ 2
  have e : (∫ x in Ioi (1 : ℝ), (1 - Real.cos (2 * Real.pi * q * x)) / x ^ 2) =
      ∫ x in Ioi (1 : ℝ), (2 * Real.pi ^ 2 * q ^ 2) * f (x * q) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 := (zero_lt_one.trans (mem_Ioi.mp hx)).ne'
    dsimp [f]
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (mul_ne_zero hx0 hq.ne')),
      show 2 * Real.pi * q * x = 2 * (Real.pi * (x * q)) by ring, Real.cos_two_mul_eq_one_sub]
    field_simp [Real.pi_ne_zero, hx0, hq.ne']
    ring
  rw [highVariance, e, integral_const_mul, integral_comp_mul_right_Ioi f 1 hq,
    one_mul, smul_eq_mul]
  dsimp only [f]
  field_simp [Real.pi_ne_zero, hq.ne']

/-- Exact low and high frequency decomposition including the unit intensity term. -/
theorem sineVariance_split {q : ℝ} (hq : 0 < q) :
    sineWindowEnergy q - q ^ 2 = lowVariance q + highVariance q := by
  have hi : IntegrableOn (fun u : ℝ => Real.sinc (Real.pi * u) ^ 2) (Ioi 0) := by
    by_contra hn
    have hz := integral_undef hn
    rw [integral_sinc_sq_pi_Ioi] at hz
    norm_num at hz
  have ht := intervalIntegral.integral_Ioi_sub_Ioi hi hq.le
  rw [integral_sinc_sq_pi_Ioi] at ht
  have h1 : Continuous (fun u : ℝ => q * Real.sinc (Real.pi * u) ^ 2) := by fun_prop
  have h2 : Continuous (fun u : ℝ => u * Real.sinc (Real.pi * u) ^ 2) := by fun_prop
  rw [sineWindowEnergy_eq, lowVariance_eq hq, highVariance_eq hq]
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, ← ht]
  ring


/-- The physical shift corresponding to unfolded width q at height T. -/
def shift (T q : ℝ) : ℝ := q / (Real.log T / (2 * Real.pi))

def mangoldtTerm (h : ℝ) (n : ℕ) : ℝ :=
  vonMangoldt n * (1 - Real.cos (h * Real.log n)) /
    (Real.pi ^ 2 * n * Real.log n)

def allPowers (Y b : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, mangoldtTerm (shift Y b) n

private theorem allPowers_integral {Y : ℝ} (hY : 1 < Y) (b : ℝ) :
    allPowers Y b = (2 / Real.pi) * ∫ u in (0 : ℝ)..b, (primeFourierProbe Y u).im := by
  have hl := Real.log_pos hY
  let w := fun n : ℕ => 2 * Real.pi * (Real.log n / Real.log Y)
  have e (u : ℝ) : (primeFourierProbe Y u).im =
      ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, vonMangoldt n / (n : ℝ) / Real.log Y * Real.sin (u * w n) := by
    rw [primeFourierProbe, Complex.im_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one,
      sub_zero, add_zero, Real.exp_zero, one_mul]
    dsimp [w]
    ring
  simp_rw [e]
  rw [allPowers, intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro n hn
    by_cases hen : n = 1
    · simp [hen, mangoldtTerm]
    have hn' : 1 < (n : ℝ) := by
      have hn0 := (Finset.mem_Ioc.mp hn).1
      exact_mod_cast (by omega : 1 < n)
    have hn0 : 0 < (n : ℝ) := zero_lt_one.trans hn'
    have hln := Real.log_pos hn'
    have hw : w n ≠ 0 := by dsimp [w]; positivity
    have he : shift Y b * Real.log n = b * w n := by
      dsimp [shift, w]
      field_simp [hl.ne', Real.pi_ne_zero]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_right Real.sin hw, integral_sin, smul_eq_mul,
      zero_mul, Real.cos_zero, mangoldtTerm, he]
    dsimp [w]
    field_simp [hl.ne', Real.pi_ne_zero, hn0.ne', hln.ne']
  · intro i _
    exact (by fun_prop : Continuous (fun u : ℝ =>
      vonMangoldt i / (i : ℝ) / Real.log Y * Real.sin (u * w i))).intervalIntegrable _ _

private theorem continuum_im (u : ℝ) :
    (primeContinuumProbe u).im = Real.pi * u * Real.sinc (Real.pi * u) ^ 2 := by
  by_cases hu : u = 0
  · simp [primeContinuumProbe, hu]
  have hw : (2 * Real.pi * u : ℝ) ≠ 0 := by positivity
  have hz : ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hw) Complex.I_ne_zero
  rw [primeContinuumProbe, integral_exp_mul_complex hz, Complex.ofReal_one, Complex.ofReal_zero,
    mul_one, mul_zero, Complex.exp_zero, Complex.div_im, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_I, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hu)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_im, Complex.one_re, mul_zero, sub_zero, add_zero,
    Real.exp_zero, mul_one, one_mul]
  rw [show 2 * Real.pi * u = 2 * (Real.pi * u) by ring, Real.cos_two_mul_eq_one_sub]
  field_simp [Real.pi_ne_zero, hu]
  ring

private theorem allPowers_error {Y b : ℝ} (hY : 1 < Y) (hb : 0 < b) :
    |allPowers Y b - lowVariance b| ≤
      (2 / Real.pi) * (((Real.log 4 + 4) / Real.log Y) * (1 + 2 * Real.pi * b) * b) := by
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
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.norm_eq_abs]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b)
    (f := fun u => f u - g u) (C := (Real.log 4 + 4) / Real.log Y * (1 + 2 * Real.pi * b))
  rw [sub_zero, abs_of_pos hb] at hh
  apply hh
  intro u hu
  rw [uIoc_of_le hb.le] at hu
  dsimp [f, g]
  rw [← continuum_im, ← Complex.sub_im]
  apply (Complex.abs_im_le_norm _).trans
  apply (primeFourierProbe_error hY u).trans
  have hlY := Real.log_pos hY
  rw [abs_of_pos hu.1]
  gcongr
  exact hu.2

private theorem nonprime_log {n : ℕ} (hn : ¬ n.Prime) (hp : IsPrimePow n) :
    Real.log n ≤ 2 * (Real.log n - vonMangoldt n) := by
  obtain ⟨p, k, hpr, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hp
  have h2 : 2 ≤ k := by
    by_contra! h
    have h1 : k = 1 := by omega
    simp [h1, hpr] at hn
  rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hpr, Nat.cast_pow, Real.log_pow]
  have hm : 2 * Real.log p ≤ (k : ℝ) * Real.log p :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
      (Real.log_nonneg (by exact_mod_cast hpr.one_le))
  linarith

/-- The entire contribution from higher powers is bounded independently
of the moving cutoff after division by the square of the physical shift. -/
theorem higher_power_diagonal_le {Y : ℝ} (hY : 1 < Y) (b : ℝ) :
    |allPowers Y b - primeDiagonal Y (shift Y b) (primeCutoff Y)| ≤
      (shift Y b) ^ 2 / Real.pi ^ 2 * 1537 := by
  let h := shift Y b
  let s := Finset.Ioc 0 ⌊Y⌋₊
  have he : primeDiagonal Y h (primeCutoff Y) =
      ∑ n ∈ s with n.Prime, mangoldtTerm h n := by
    rw [primeDiagonal_eq_cosine Y h (primeCutoff Y) (zero_lt_one.trans hY).ne'
      (fun p hp => (Finset.mem_filter.mp hp).2)]
    apply Finset.sum_congr rfl
    intro n hn
    have hp : n.Prime := (Finset.mem_filter.mp hn).2
    have hl := Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast hp.one_lt)
    rw [mangoldtTerm, vonMangoldt_apply_prime hp]
    field_simp [hl.ne']
  change |(∑ n ∈ s, mangoldtTerm h n) - primeDiagonal Y h (primeCutoff Y)| ≤ _
  rw [he, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (Zeta23.Cheb.defect_bounded_explicit Y)
    (by positivity : 0 ≤ h ^ 2 / Real.pi ^ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hp : n.Prime
  · simp [hp, vonMangoldt_apply_prime hp]
  rw [if_neg hp, sub_zero]
  by_cases hpp : IsPrimePow n
  · have hn1 : 1 < (n : ℝ) := by exact_mod_cast hpp.one_lt
    have hn0 := zero_lt_one.trans hn1
    have hl := Real.log_pos hn1
    have hv : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have hc := sub_nonneg.mpr (Real.cos_le_one (h * Real.log n))
    rw [mangoldtTerm, abs_of_nonneg (by positivity)]
    calc
      _ ≤ vonMangoldt n * ((h * Real.log n) ^ 2 / 2) / (Real.pi ^ 2 * n * Real.log n) := by
        gcongr
        linarith [Real.one_sub_sq_div_two_le_cos (x := h * Real.log n)]
      _ = h ^ 2 / Real.pi ^ 2 * (vonMangoldt n * (Real.log n / 2) / n) := by
        field_simp [hl.ne', hn0.ne', Real.pi_ne_zero]
      _ ≤ _ := by
        gcongr
        linarith only [nonprime_log hp hpp]
  · simp [mangoldtTerm, vonMangoldt_eq_zero_iff.mpr hpp]

private theorem moving_width {q : ℝ} :
    Tendsto (fun T : ℝ => q * (Real.log (2 * T) / Real.log T)) atTop (𝓝 q) := by
  have he := (Real.tendsto_log_atTop.const_div_atTop (Real.log 2)).add_const (1 : ℝ)
  have he' := he.const_mul q
  simp only [zero_add, mul_one] at he'
  apply he'.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans hT).ne',
    add_div, div_self (Real.log_pos hT).ne']

theorem shift_tendsto_zero (q : ℝ) : Tendsto (fun T => shift T q) atTop (𝓝 0) := by
  exact (Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)).const_div_atTop q

/-- The diagonal sees only the ratio between the two logarithmic scales. -/
theorem diagonal_tendsto {q : ℝ} (hq : 0 < q) {Y : ℝ → ℝ}
    (hY : Tendsto Y atTop atTop)
    (hr : Tendsto (fun T => Real.log (Y T) / Real.log T) atTop (𝓝 1)) :
    Tendsto (fun T : ℝ => primeDiagonal T (shift T q) (primeCutoff (Y T)))
      atTop (𝓝 (lowVariance q)) := by
  let b := fun T : ℝ => q * (Real.log (Y T) / Real.log T)
  have hb : Tendsto b atTop (𝓝 q) := by simpa only [mul_one] using hr.const_mul q
  have ht := hY.eventually (eventually_gt_atTop 1)
  have hp := hb.eventually (lt_mem_nhds hq)
  have hc : Continuous (fun u : ℝ => u * Real.sinc (Real.pi * u) ^ 2) := by fun_prop
  have hl : Tendsto (fun T => lowVariance (b T)) atTop (𝓝 (lowVariance q)) := by
    rw [lowVariance_eq hq]
    have hh := intervalIntegral.continuous_primitive
      (fun a b => hc.intervalIntegrable (μ := volume) a b) 0
    apply ((hh.continuousAt.tendsto.comp hb).const_mul 2).congr'
    filter_upwards [hp] with T h
    exact (lowVariance_eq h).symm
  have hm : Tendsto (fun T => allPowers (Y T) (b T)) atTop (𝓝 (lowVariance q)) := by
    have he := (Real.tendsto_log_atTop.comp hY).const_div_atTop (Real.log 4 + 4)
    have herr :=
      ((he.mul ((hb.const_mul (2 * Real.pi)).const_add 1)).mul hb).const_mul (2 / Real.pi)
    simp only [zero_mul, mul_zero] at herr
    have hd : Tendsto (fun T => allPowers (Y T) (b T) - lowVariance (b T)) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ herr
      filter_upwards [ht, hp] with T h1 h2
      rw [Real.norm_eq_abs]
      exact allPowers_error h1 h2
    simpa using hd.add hl
  have hz := (((shift_tendsto_zero q).pow 2).div_const (Real.pi ^ 2)).mul_const (1537 : ℝ)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul] at hz
  have hd : Tendsto (fun T => allPowers (Y T) (b T) -
      primeDiagonal T (shift T q) (primeCutoff (Y T))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hz
    filter_upwards [ht, eventually_gt_atTop (1 : ℝ)] with T h1 hT
    have hL := Real.log_pos h1
    have hL' := Real.log_pos hT
    have he : shift (Y T) (b T) = shift T q := by
      dsimp [shift, b]
      field_simp [hL.ne', hL'.ne', Real.pi_ne_zero]
    have hs (n : ℕ) (hn : n ∈ primeCutoff (Y T)) := (Finset.mem_filter.mp hn).2
    have hh := higher_power_diagonal_le h1 (b T)
    rw [he, primeDiagonal_eq_cosine _ _ _ (zero_lt_one.trans h1).ne' hs] at hh
    rw [Real.norm_eq_abs, primeDiagonal_eq_cosine _ _ _ (zero_lt_one.trans hT).ne' hs]
    exact hh
  simpa only [sub_sub_cancel, sub_zero] using hm.sub hd

/-- The Selberg diagonal limit at exactly the cutoff 2T and the scale log T. -/
theorem full_diagonal_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => primeDiagonal T (shift T q) (primeCutoff (2 * T)))
      atTop (𝓝 (lowVariance q)) := by
  apply diagonal_tendsto hq (Y := fun T => 2*T) (tendsto_id.const_mul_atTop (by norm_num))
  simpa only [one_mul] using (moving_width (q := 1))

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
