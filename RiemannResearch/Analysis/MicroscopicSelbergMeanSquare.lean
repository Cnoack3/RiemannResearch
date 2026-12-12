import RiemannResearch.Analysis.MicroscopicSelbergDiagonal
import RiemannResearch.Analysis.DirichletMeanSquare
import RiemannResearch.Analysis.SelbergPrimeCubeIncrement
import RiemannResearch.RH.WeilExplicitFormula.Chebyshev

/-! # Mean square of the actual full Selberg prime increment

The signed logarithms are taken together in the weighted Montgomery–Vaughan
inequality. This bounds the contributions from frequencies of either sign
in the full polynomial of `RIEMANN_MICROSCOPIC_SELBERG_TRACE_20261125.md`.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ZeroOrdinate

private def amp (h : ℝ) (n : ℕ) : ℂ :=
  (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (phase (Real.log n) h - 1)

private theorem phase_imag (w t : ℝ) : (phase w t).im = Real.sin (t * w) := by
  simp [phase, Complex.exp_im, mul_comm]

private theorem amp_imag (n : ℕ) (h t : ℝ) :
    (amp h n * phase (Real.log n) t).im = (Real.sqrt n)⁻¹ *
      (Real.sin ((t+h)*Real.log n) - Real.sin (t*Real.log n)) := by
  have he : phase (Real.log n) h * phase (Real.log n) t = phase (Real.log n) (t+h) := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [amp, mul_assoc, sub_mul, he, one_mul]
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
    add_zero, Complex.sub_im, phase_imag]

private theorem amp_norm (h : ℝ) (n : ℕ) :
    ‖amp h n‖ ^ 2 = 2 * (1 - Real.cos (h * Real.log n)) / n := by
  have e (z : ℂ) : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 - 2 * z.re + 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hr : (phase (Real.log n) h).re = Real.cos (h * Real.log n) := by
    simp only [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one,
      sub_zero, zero_add, Real.exp_zero, one_mul, mul_comm]
  rw [amp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), e, phase_norm, hr]
  ring

private def freq (s : Finset ℕ) : (↥s ⊕ ↥s) → ℝ :=
  Sum.elim (fun n => Real.log (n.val : ℝ)) (fun n => -Real.log (n.val : ℝ))

private def sep (s : Finset ℕ) : (↥s ⊕ ↥s) → ℝ :=
  Sum.elim (fun n => 1 / (2 * (n.val : ℝ))) (fun n => 1 / (2 * (n.val : ℝ)))

private def coeff (s : Finset ℕ) (h : ℝ) : (↥s ⊕ ↥s) → ℂ :=
  Sum.elim (fun n => amp h n.val) (fun n => -conj (amp h n.val))

private theorem freq_sep (s : Finset ℕ) (hs : ∀ n ∈ s, 1 < n)
    (i j : ↥s ⊕ ↥s) (hne : i ≠ j) :
    sep s i ≤ |freq s i - freq s j| := by
  have h1 (n : ↥s) := (hs _ n.property).le
  have hl (n : ↥s) := Real.log_pos (show 1 < (n.val : ℝ) by exact_mod_cast hs _ n.property)
  have hd (n : ↥s) : 1 / (2 * (n.val : ℝ)) ≤ Real.log (n.val : ℝ) := by
    have hm := Zeta23.PrimeSide.inv_two_mul_le_abs_log_sub (h1 n) (le_refl 1)
      (hs _ n.property).ne'
    simpa only [Nat.cast_one, Real.log_one, sub_zero, abs_of_pos (hl n)] using hm
  rcases i with i|i <;> rcases j with j|j <;> simp only [freq, sep, Sum.elim_inl, Sum.elim_inr]
  · exact Zeta23.PrimeSide.inv_two_mul_le_abs_log_sub (h1 i) (h1 j)
      (fun he => hne (congrArg Sum.inl (Subtype.ext he)))
  · exact (hd i).trans ((by linarith [hl j] : Real.log (i.val : ℝ) ≤
      Real.log (i.val : ℝ) - -Real.log (j.val : ℝ)).trans (le_abs_self _))
  · exact (hd i).trans ((by linarith [hl j] : Real.log (i.val : ℝ) ≤
      -(-Real.log (i.val : ℝ) - Real.log (j.val : ℝ))).trans (neg_le_abs _))
  · rw [neg_sub_neg, abs_sub_comm]
    exact Zeta23.PrimeSide.inv_two_mul_le_abs_log_sub (h1 i) (h1 j)
      (fun he => hne (congrArg Sum.inr (Subtype.ext he)))

private theorem signed_poly (s : Finset ℕ) (h t : ℝ) :
    ‖DirichletMeanSquare.polynomial (coeff s h) (freq s) t‖ ^ 2 =
      4 * Real.pi ^ 2 * ((polynomial s (t+h) - polynomial s t) *
        (polynomial s (t+h) - polynomial s t)) := by
  let z := ∑ n ∈ s, amp h n * phase (Real.log n) t
  have hz : DirichletMeanSquare.polynomial (coeff s h) (freq s) t = z - conj z := by
    have hp (w : ℝ) : phase (-w) t = conj (phase w t) := by
      rw [phase, phase, ← Complex.exp_conj]
      simp
    rw [DirichletMeanSquare.polynomial, Fintype.sum_sum_type]
    simp only [coeff, freq, Sum.elim_inl, Sum.elim_inr, hp, neg_mul, Finset.sum_neg_distrib,
      z, map_sum, map_mul]
    rw [← Finset.sum_coe_sort s (fun n => amp h n * phase (Real.log n) t),
      ← Finset.sum_coe_sort s (fun n => conj (amp h n) * conj (phase (Real.log n) t))]
    ring
  have hi : z.im = -Real.pi * (polynomial s (t+h) - polynomial s t) := by
    dsimp [z, polynomial]
    rw [Complex.im_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [amp_imag, mul_inv_rev]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hz, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, hi]
  ring

/-- The signed-frequency estimate with the oscillatory weights still present. -/
theorem prime_increment_error_cosine {T : ℝ} (hT : 0 < T) (Y h : ℝ) :
    |incrementCovariance T h (polynomial (primeCutoff Y)) (polynomial (primeCutoff Y)) -
      primeDiagonal T h (primeCutoff Y)| ≤
        26 * (∑ n ∈ primeCutoff Y, 2 * (1 - Real.cos (h * Real.log n))) /
          (Real.pi ^ 2 * T) := by
  let s := primeCutoff Y
  have hp (n : ℕ) (hn : n ∈ s) : n.Prime := (Finset.mem_filter.mp hn).2
  have hs (n : ℕ) (hn : n ∈ s) : 1 < n := (hp n hn).one_lt
  have hd (i : ↥s ⊕ ↥s) : 0 < sep s i := by
    rcases i with i|i <;> have hi := (hp _ i.property).pos <;> simp only [sep, Sum.elim_inl,
      Sum.elim_inr] <;> positivity
  have hinj : Function.Injective (freq s) := by
    intro i j he
    by_contra hn
    have hsep := freq_sep s hs i j hn
    rw [he, sub_self, abs_zero] at hsep
    exact (hd i).not_ge hsep
  have hv := DirichletMeanSquare.abs_integral_norm_sq_sub_le (coeff s h) (freq s)
    (sep s) hinj hd (freq_sep s hs) 0 T
  have he : (∑ i, ‖coeff s h i‖ ^ 2) = 4 * Real.pi ^ 2 * primeDiagonal T h s := by
    rw [primeDiagonal_eq_cosine _ _ _ hT.ne' hp, Fintype.sum_sum_type, Finset.mul_sum]
    simp only [coeff, Sum.elim_inl, Sum.elim_inr, norm_neg, RCLike.norm_conj,
      ← Finset.sum_add_distrib]
    rw [← Finset.sum_coe_sort s (fun n => 4 * Real.pi ^ 2 *
      ((1 - Real.cos (h * Real.log n)) / (Real.pi ^ 2 * (n : ℝ))))]
    apply Finset.sum_congr rfl
    intro n _
    have hpos : 0 < (n.val : ℝ) := by exact_mod_cast (hp n.val n.property).pos
    rw [amp_norm]
    field_simp [Real.pi_ne_zero, hpos.ne']
    ring
  have hb : (∑ i, ‖coeff s h i‖ ^ 2 / sep s i) ≤
      4 * (∑ n ∈ s, 2 * (1 - Real.cos (h * Real.log n))) := by
    rw [Fintype.sum_sum_type, Finset.mul_sum]
    simp only [coeff, sep, Sum.elim_inl, Sum.elim_inr, norm_neg, RCLike.norm_conj,
      ← Finset.sum_add_distrib]
    rw [← Finset.sum_coe_sort s (fun n => 4 * (2 * (1 - Real.cos (h * Real.log n))))]
    apply Finset.sum_le_sum
    intro n _
    have hpos : 0 < (n.val : ℝ) := by exact_mod_cast (hp n.val n.property).pos
    rw [amp_norm]
    apply le_of_eq
    field_simp [hpos.ne']
    <;> ring
  simp_rw [signed_poly] at hv
  rw [intervalIntegral.integral_const_mul, sub_zero, he,
    mul_left_comm T, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi ^ 2)] at hv
  unfold incrementCovariance
  rw [div_sub' hT.ne', abs_div, abs_of_pos hT, ← div_div]
  apply div_le_div_of_nonneg_right _ hT.le
  apply (le_div_iff₀ (by positivity : 0 < Real.pi ^ 2)).2
  linarith only [hv, hb]

/-- Full two-sided mean-square error. The bound keeps the physical shift squared. -/
theorem prime_increment_error {T Y : ℝ} (hT : 0 < T) (hY : 1 ≤ Y) (h : ℝ) :
    |incrementCovariance T h (polynomial (primeCutoff Y)) (polynomial (primeCutoff Y)) -
      primeDiagonal T h (primeCutoff Y)| ≤
        26 * (h ^ 2 * ((Real.log 4 + 4) * Y * Real.log Y)) / (Real.pi ^ 2 * T) := by
  let s := primeCutoff Y
  have hp (n : ℕ) (hn : n ∈ s) : n.Prime := (Finset.mem_filter.mp hn).2
  have hsm : (∑ n ∈ s, (Real.log n) ^ 2) ≤ (Real.log 4 + 4) * Y * Real.log Y := by
    have e : (∑ n ∈ s, (Real.log n) ^ 2) =
        ∑ n ∈ s, (ArithmeticFunction.vonMangoldt n) ^ 2 := by
      exact Finset.sum_congr rfl (fun n hn => by
        rw [ArithmeticFunction.vonMangoldt_apply_prime (hp n hn)])
    rw [e]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)) (Zeta23.Cheb.sum_vonMangoldt_sq_le hY)
  apply (prime_increment_error_cosine hT Y h).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left hsm (sq_nonneg h))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  nlinarith only [Real.one_sub_sq_div_two_le_cos (x := h * Real.log n)]

/-- Saturation of the cosine gives a bound independent of the shift. -/
theorem prime_increment_error_uniform {T Y : ℝ} (hT : 0 < T) (hY : 0 ≤ Y) (h : ℝ) :
    |incrementCovariance T h (polynomial (primeCutoff Y)) (polynomial (primeCutoff Y)) -
      primeDiagonal T h (primeCutoff Y)| ≤ 104 / Real.pi ^ 2 * (Y / T) := by
  have hcard : ((primeCutoff Y).card : ℝ) ≤ Y := by
    have hsub : (primeCutoff Y).card ≤ (Finset.Ioc 0 ⌊Y⌋₊).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simp only [Nat.card_Ioc, Nat.sub_zero] at hsub
    exact (Nat.cast_le.mpr hsub).trans (Nat.floor_le hY)
  apply (prime_increment_error_cosine hT Y h).trans
  have hs : (∑ n ∈ primeCutoff Y, 2 * (1 - Real.cos (h * Real.log n))) ≤ 4 * Y := by
    calc
      _ ≤ ∑ _n ∈ primeCutoff Y, (4 : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        linarith only [Real.neg_one_le_cos (h * Real.log n)]
      _ = 4 * ((primeCutoff Y).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by norm_num)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs
    (by norm_num : (0 : ℝ) ≤ 26)) (by positivity : 0 ≤ Real.pi ^ 2 * T)).trans_eq (by ring)

/-- The off-diagonal error goes to zero for each fixed unfolded width. -/
theorem prime_error_tendsto (q : ℝ) {Y : ℝ → ℝ}
    (hY : ∀ᶠ T : ℝ in atTop, 1 ≤ Y T ∧ Y T ≤ 2*T) :
    Tendsto (fun T : ℝ => incrementCovariance T (shift T q)
        (polynomial (primeCutoff (Y T))) (polynomial (primeCutoff (Y T))) -
      primeDiagonal T (shift T q) (primeCutoff (Y T))) atTop (𝓝 0) := by
  have hL := Real.tendsto_log_atTop
  have hz := ((hL.const_div_atTop (Real.log 2)).add_const 1).mul (hL.const_div_atTop
    (208 * q ^ 2 * (Real.log 4 + 4)))
  simp only [mul_zero] at hz
  apply squeeze_zero_norm' _ hz
  filter_upwards [hY, eventually_gt_atTop (1 : ℝ)] with T hYt hT
  have ht := zero_lt_one.trans hT
  rw [Real.norm_eq_abs]
  apply (prime_increment_error ht hYt.1 (shift T q)).trans
  have hy := Real.log_nonneg hYt.1
  have hyt := Real.log_le_log (zero_lt_one.trans_le hYt.1) hYt.2
  have hh : (Real.log 4 + 4) * Y T * Real.log (Y T) ≤
      (Real.log 4 + 4) * (2*T) * Real.log (2*T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hYt.2 (by positivity)) hyt hy (by positivity)
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sq_nonneg (shift T q)))
      (by norm_num : (0 : ℝ) ≤ 26)) (by positivity : 0 ≤ Real.pi ^ 2 * T)).trans_eq
  rw [shift, Real.log_mul (by norm_num) ht.ne']
  field_simp [Real.pi_ne_zero, ht.ne', (Real.log_pos hT).ne']
  ring

theorem full_prime_error_tendsto (q : ℝ) :
    Tendsto (fun T : ℝ => incrementCovariance T (shift T q)
        (polynomial (primeCutoff (2*T))) (polynomial (primeCutoff (2*T))) -
      primeDiagonal T (shift T q) (primeCutoff (2*T))) atTop (𝓝 0) := by
  apply prime_error_tendsto q (Y := fun T => 2*T)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact ⟨by linarith, le_rfl⟩

/-- The actual prime polynomial, including every prime through 2T, supplies
the whole low-frequency part of the sine variance. -/
theorem full_prime_variance_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => incrementCovariance T (shift T q)
      (polynomial (primeCutoff (2*T))) (polynomial (primeCutoff (2*T))))
        atTop (𝓝 (lowVariance q)) := by
  simpa only [sub_add_cancel, zero_add] using
    (full_prime_error_tendsto q).add (full_diagonal_tendsto hq)

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
