/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SampledRightLandauLine
import RiemannResearch.Analysis.ActualZeroMicroscopicFMZ
import RiemannResearch.Analysis.MontgomeryHeightCutoff
import RiemannResearch.Analysis.ActualPrimeTorusFMZInterpolation
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The first nonzero term of the signed right edge in a microscopic window

On the actual zero occurrences the signed Re(s)=2 edge is of order
1/(log T)^2. Its coefficient is q times an absolutely convergent sum
of squared von Mangoldt values. Boundary clipping is included.
For each n the differentiated one-point FMZ theorem gives the limit.
The global rational-frequency bound allows Tannery's theorem after
multiplication by the prime coefficients. No pair-correlation law enters.

Source: the requested signed prime contour comparison for actual zeros.
For the one-point arithmetic context see Ford, Meng and Zaharescu,
https://arxiv.org/abs/1511.06814. The microscopic FMZ and logarithmic
weight estimates are the existing project inputs.
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators ArithmeticFunction

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate MontgomeryPositiveGap ZeroOrdinate MontgomeryPrimeCrossIntegral

private def rowKernel (T h u : ℝ) : ℂ :=
  ∑ i : Copies T, finitePhaseKernel (copyOrdinate T i) (min T (copyOrdinate T i + h)) u

private theorem rowKernel_eq_increment (T h u : ℝ) (hu : u ≠ 0) :
    rowKernel T h u = clippedPhaseIncrement T u h / ((u : ℂ) * Complex.I) := by
  have he (v : ℝ) : Complex.exp (((u : ℂ) * Complex.I) * (v : ℂ)) = ZeroOrdinate.phase u v := by
    unfold ZeroOrdinate.phase
    congr 1
    push_cast
    ring
  unfold rowKernel clippedPhaseIncrement
  simp only [finitePhaseKernel, if_neg hu, he, Finset.sum_div]

/-- Clipping only affects copies in the terminal strip. -/
private theorem norm_rowKernel_le (T h u : ℝ) (hu : u ≠ 0) (hh : 0 ≤ h) :
    ‖rowKernel T h u‖ ≤ h * (‖ordinateSum T u‖ + (Ncount (T-h) T : ℝ)) := by
  have he := clippedPhaseIncrement_error T u h hh
  have hphase : ‖ZeroOrdinate.phase u h - 1‖ ≤ |u| * h := by
    simpa [OrdinateLagPhase.phase, ZeroOrdinate.phase, mul_comm Complex.I, abs_of_nonneg hh]
      using OrdinateLagPhase.phase_norm_sub_le u h 0
  let z := clippedPhaseIncrement T u h
  let w := (ZeroOrdinate.phase u h - 1) * ordinateSum T u
  have hw : ‖w‖ ≤ (|u| * h) * ‖ordinateSum T u‖ := by
    dsimp only [w]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hphase (norm_nonneg _)
  have ha := norm_add_le (z-w) w
  rw [sub_add_cancel] at ha
  rw [rowKernel_eq_increment T h u hu, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_I, mul_one]
  apply (div_le_iff₀ (abs_pos.mpr hu)).mpr
  exact (ha.trans (add_le_add he hw)).trans_eq (by ring)

private def scaledMode (T b : ℝ) (n : ℕ) : ℂ :=
  (Real.log T : ℂ) / (T : ℂ) * rowKernel T (b / Real.log T) (-Real.log n)

private theorem scaledMode_tendsto {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun T => scaledMode T b n) atTop (𝓝 ((b : ℂ) * rationalFMZMain 1 n)) := by
  let u := -Real.log (n : ℝ)
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hu : u ≠ 0 := neg_ne_zero.mpr (Real.log_pos hn₁).ne'
  have h := tendsto_clippedPhaseIncrement_rational (n := 1) (m := n) (by omega) (by omega) hb
  simp only [Nat.cast_one, one_div, Real.log_inv] at h
  have hq := h.div_const ((u : ℂ) * Complex.I)
  have hform (T : ℝ) :
      ((Real.log T : ℂ) / (T : ℂ) * clippedPhaseIncrement T u (b / Real.log T)) /
        ((u : ℂ) * Complex.I) = scaledMode T b n := by
    change _ = _ * rowKernel T _ u
    rw [rowKernel_eq_increment _ _ _ hu, mul_div_assoc]
  have hquot :
      (((u * b : ℝ) : ℂ) * Complex.I * rationalFMZMain 1 n) / ((u : ℂ) * Complex.I) =
        (b : ℂ) * rationalFMZMain 1 n := by
    apply (div_eq_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero)).mpr
    push_cast
    ring
  change Tendsto (fun T : ℝ => ((Real.log T : ℂ) / (T : ℂ) *
    clippedPhaseIncrement T u (b / Real.log T)) / ((u : ℂ) * Complex.I)) atTop
    (𝓝 ((((u * b : ℝ) : ℂ) * Complex.I * rationalFMZMain 1 n) / ((u : ℂ) * Complex.I))) at hq
  simpa only [hform, hquot] using hq

private theorem eventually_terminal_le_height :
    ∀ᶠ T : ℝ in atTop, ∀ b : ℝ, 0 ≤ b → b ≤ Real.log T ^ 2 →
      (Ncount (T - b / Real.log T) T : ℝ) ≤ T := by
  obtain ⟨C, hC, hband⟩ := ActualZeroBandCount.exists_band_count_bound
  have hsmall := MontgomeryHeightCutoff.log_sq_div_height_tendsto_zero.const_mul (2 * C)
  rw [mul_zero] at hsmall
  filter_upwards [eventually_ge_atTop (9 : ℝ), hsmall.eventually_lt_const zero_lt_one,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hs hL
  intro b hb hwidth
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hw : b / Real.log T ≤ Real.log T := (div_le_iff₀ hl).mpr (by simpa [pow_two] using hwidth)
  have hlog : Real.log T ≤ T := by linarith only [Real.log_le_sub_one_of_pos ht]
  have hh := hband T (b / Real.log T) hT (div_nonneg hb hl.le) (hw.trans hlog)
  have he : C * (b / Real.log T + 1) * Real.log T ≤ 2 * C * Real.log T ^ 2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hw hL) hC.le) hl.le).trans_eq (by ring)
  rw [← mul_div_assoc] at hs
  exact (hh.trans he).trans ((div_le_one ht).mp hs.le)

private theorem mangoldtSquareCoeff_rationalModeWeight_sq_le (n : ℕ) :
    mangoldtSquareCoeff n * rationalModeWeight 1 n ^ 2 ≤ 16 * mangoldtThreeHalves n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mangoldtThreeHalves, mangoldtSquareCoeff]
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hs := Real.sqrt_pos.mpr hn₀
  have hss := Real.sqrt_pos.mpr hs
  have hw : rationalModeWeight 1 n = 1 + Real.log n := by
    simp only [rationalModeWeight, Nat.cast_one, Real.log_one, zero_add,
      abs_of_nonneg (Real.log_nonneg hn₁)]
  have hlog := Real.log_le_sub_one_of_pos hss
  rw [Real.log_sqrt hs.le, Real.log_sqrt hn₀.le] at hlog
  have hw₀ : 0 ≤ rationalModeWeight 1 n := by rw [hw]; linarith only [Real.log_nonneg hn₁]
  have hw1 : rationalModeWeight 1 n ≤ 4 * Real.sqrt (Real.sqrt n) := by
    rw [hw]
    linarith only [hlog]
  have hw2 : rationalModeWeight 1 n ^ 2 ≤ 16 * Real.sqrt n := by
    calc
      _ ≤ (4 * Real.sqrt (Real.sqrt n)) ^ 2 := pow_le_pow_left₀ hw₀ hw1 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hs.le]; norm_num
  have hp : (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt n * n := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hn₀,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hr : Real.sqrt n / (n : ℝ) ^ 2 = 1 / (Real.sqrt n * n) := by
    apply (div_eq_div_iff (pow_ne_zero _ hn₀.ne') (mul_ne_zero hs.ne' hn₀.ne')).2
    calc
      _ = (Real.sqrt n) ^ 2 * n := by ring
      _ = _ := by rw [Real.sq_sqrt hn₀.le]; ring
  calc
    _ ≤ mangoldtSquareCoeff n * (16 * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hw2 (mangoldtSquareCoeff_nonneg n)
    _ = 16 * (Λ n : ℝ) * (Real.sqrt n / (n : ℝ) ^ 2) := by unfold mangoldtSquareCoeff; ring
    _ = _ := by rw [hr, mangoldtThreeHalves, hp]; ring

/-- The absolute right-edge series remains summable after weighting by
the quadratic cost of each rational Fourier mode. -/
theorem summable_mangoldtSquareCoeff_rationalModeWeight_sq :
    Summable (fun n : ℕ => mangoldtSquareCoeff n * rationalModeWeight 1 n ^ 2) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (mangoldtSquareCoeff_nonneg n) (sq_nonneg _))
    mangoldtSquareCoeff_rationalModeWeight_sq_le (summable_mangoldtThreeHalves.mul_left 16)

/-- Uniform quadratic logarithmic weight bound for the normalized signed
ordinate phases in the right Euler series. -/
theorem eventually_ordinate_log_nat_sq_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 2 ≤ n →
      ‖ordinateSum T (-Real.log n) / (T : ℂ)‖ ≤ K * rationalModeWeight 1 n ^ 2 := by
  obtain ⟨C, hC, h⟩ := eventually_centeredRationalOrdinate_logWeight
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [h] with T hT
  intro n hn
  have hn₁ : 1 ≤ n := by omega
  have he : centeredRationalOrdinate T 1 n = ordinateSum T (-Real.log n) := by
    simp only [centeredRationalOrdinate, Nat.cast_one, one_div, Real.log_inv,
      if_neg (by omega : ¬1 = n), sub_zero]
  let w := rationalModeWeight 1 n
  have hw : 1 ≤ w := by dsimp only [w, rationalModeWeight]; exact le_add_of_nonneg_right (abs_nonneg _)
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hW : fmzLogWeight w ≤ w ^ 2 := by
    unfold fmzLogWeight
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.log_le_sub_one_of_pos hw₀]) hw₀.le
  have hd := hT 1 n le_rfl hn₁
  rw [he] at hd
  let z := ordinateSum T (-Real.log n) / (T : ℂ)
  let a := rationalFMZMain 1 n
  have hm : ‖a‖ ≤ w := rationalFMZMain_norm_le_weight 1 n le_rfl hn₁
  change ‖z‖ ≤ (C + 1) * w ^ 2
  calc
    _ = ‖(z - a) + a‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
    _ ≤ C * w ^ 2 + w := add_le_add (hd.trans (mul_le_mul_of_nonneg_left hW hC.le)) hm
    _ ≤ _ := by nlinarith only [mul_nonneg hw₀.le (sub_nonneg.mpr hw)]

private theorem eventually_scaledMode_small :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ b : ℝ, 0 ≤ b → b ≤ Real.log T ^ 2 →
      ∀ n : ℕ, 2 ≤ n → ‖scaledMode T b n‖ ≤ (b * C) * rationalModeWeight 1 n ^ 2 := by
  obtain ⟨K, hK, hbound⟩ := eventually_ordinate_log_nat_sq_bound
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (1 : ℝ), eventually_terminal_le_height]
    with T hbd ht he
  intro b hb hwidth n hn
  let u := -Real.log (n : ℝ)
  let W := rationalModeWeight 1 n
  have hw : 1 ≤ W := by dsimp only [W, rationalModeWeight]; exact le_add_of_nonneg_right (abs_nonneg _)
  have ht0 := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hu : u ≠ 0 := neg_ne_zero.mpr (Real.log_pos hn₁).ne'
  let h := b / Real.log T
  have hh : 0 ≤ h := div_nonneg hb hL.le
  have hF := hbd n hn
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at hF
  have hrow := norm_rowKernel_le T h u hu hh
  have hS : ‖ordinateSum T u‖ + (Ncount (T-h) T : ℝ) ≤ ((K+1) * W ^ 2) * T := by
    have h₁ : ‖ordinateSum T u‖ ≤ K * W ^ 2 * T := (div_le_iff₀ ht0).mp hF
    have h₂ : (Ncount (T-h) T : ℝ) ≤ W ^ 2 * T :=
      (he b hb hwidth).trans (le_mul_of_one_le_left ht0.le (one_le_pow₀ hw))
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hbnd := hrow.trans (mul_le_mul_of_nonneg_left hS hh)
  unfold scaledMode
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL, abs_of_pos ht0]
  calc
    _ ≤ Real.log T / T * (h * (((K + 1) * W ^ 2) * T)) :=
      mul_le_mul_of_nonneg_left hbnd (div_nonneg hL.le ht0.le)
    _ = _ := by dsimp [h, W]; field_simp

/-- Past physical width log T, use the uniform oscillatory bound per row. -/
private theorem eventually_scaledMode_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ b : ℝ, 0 ≤ b →
      ∀ n : ℕ, 2 ≤ n → ‖scaledMode T b n‖ ≤ (b * C) * rationalModeWeight 1 n ^ 2 := by
  obtain ⟨K, hK, hsmall⟩ := eventually_scaledMode_small
  obtain ⟨B, hB, hcount⟩ := exists_count_le_height_log
  let C := max K (4 * B)
  refine ⟨C, hK.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hsmall, eventually_ge_atTop (9 : ℝ)] with T hs hT
  intro b hb n hn
  by_cases hwidth : b ≤ Real.log T ^ 2
  · exact (hs b hb hwidth n hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb) (sq_nonneg _))
  have hT0 : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hrow (a z : ℝ) : ‖finitePhaseKernel a z (-Real.log n)‖ ≤ 4 := by
    simpa using (norm_finitePhaseKernel_rational_le (n := 1) (m := 1) (k := n)
      le_rfl le_rfl (by omega) (by omega) a z)
  have hr : ‖rowKernel T (b / Real.log T) (-Real.log n)‖ ≤ (Ncount 0 T : ℝ) * 4 := by
    unfold rowKernel
    refine (_root_.norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Copies T, (4 : ℝ) := Finset.sum_le_sum (fun _ _ => hrow _ _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul]
  have hw : 1 ≤ rationalModeWeight 1 n := le_add_of_nonneg_right (abs_nonneg _)
  unfold scaledMode
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl, abs_of_pos hT0]
  calc
    _ ≤ Real.log T / T * ((B * T * Real.log T) * 4) :=
      mul_le_mul_of_nonneg_left (hr.trans
        (mul_le_mul_of_nonneg_right (hcount T hT) (by norm_num))) (div_nonneg hl.le hT0.le)
    _ = Real.log T ^ 2 * (4 * B) := by field_simp
    _ ≤ b * (4 * B) := mul_le_mul_of_nonneg_right (le_of_not_ge hwidth) (by positivity)
    _ ≤ (b * (4 * B)) * rationalModeWeight 1 n ^ 2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hb) (sq_nonneg _)

/-- Coefficient of the signed right-edge trace at scale 1/(log T)^2. -/
def rightLandauSquareTerm (n : ℕ) : ℝ := (Λ n : ℝ)^2 / ((n : ℝ)^2 * Real.sqrt n)

theorem summable_rightLandauSquareTerm : Summable rightLandauSquareTerm := by
  apply Summable.of_nonneg_of_le (fun n => by unfold rightLandauSquareTerm; positivity)
    _ summable_mangoldtSquareCoeff_mul_log
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [rightLandauSquareTerm]
  have hnat : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs : 1 ≤ Real.sqrt (n : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hnat
  calc
    rightLandauSquareTerm n = mangoldtSquareCoeff n * ((Λ n : ℝ) / Real.sqrt n) := by
      unfold rightLandauSquareTerm mangoldtSquareCoeff
      simp only [div_mul_div_comm, pow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_self ArithmeticFunction.vonMangoldt_nonneg hs).trans ArithmeticFunction.vonMangoldt_le_log)
      (mangoldtSquareCoeff_nonneg n)

theorem rightLandauSquare_tsum_pos : 0 < ∑' n, rightLandauSquareTerm n := by
  apply summable_rightLandauSquareTerm.tsum_pos (fun _ => by unfold rightLandauSquareTerm; positivity) 2
  rw [rightLandauSquareTerm, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  norm_num only [Nat.cast_ofNat]
  positivity

private def signedMode (T q : ℝ) (n : ℕ) : ℝ :=
  -mangoldtSquareCoeff n * (scaledMode T (2 * Real.pi * q) n).re

private theorem signedMode_tendsto (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T => signedMode T q n) atTop (𝓝 (q * rightLandauSquareTerm n)) := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [signedMode, rightLandauSquareTerm, ArithmeticFunction.vonMangoldt_apply_one]
  have hb : 0 ≤ 2 * Real.pi * q := mul_nonneg (by positivity) hq
  have hl := ((Complex.continuous_re.tendsto _).comp (scaledMode_tendsto hn hb)).const_mul
    (-mangoldtSquareCoeff n)
  have he : -mangoldtSquareCoeff n * (((2 * Real.pi * q : ℝ) : ℂ) * rationalFMZMain 1 n).re =
      q * rightLandauSquareTerm n := by
    have hn₁ : 1 < n := by omega
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [rationalFMZMain, if_neg (not_lt.mpr hn₁.le), if_pos hn₁,
      rationalLandauMain_eq_vonMangoldt_div_sqrt (by omega : 1 ≤ 1) hn₁]
    simp only [one_dvd, if_true, Nat.div_one, Nat.cast_one, div_one,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re, mangoldtSquareCoeff,
      rightLandauSquareTerm]
    field_simp [Real.pi_ne_zero, hn₀.ne', (Real.sqrt_pos.mpr hn₀).ne'] <;> ring
  rwa [he] at hl

private theorem eventually_signedMode_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 ≤ q →
      ∀ n : ℕ, ‖signedMode T q n‖ ≤
        (C * q) * (mangoldtSquareCoeff n * rationalModeWeight 1 n ^ 2) := by
  obtain ⟨K, hK, hbound⟩ := eventually_scaledMode_bound
  refine ⟨2 * Real.pi * K, by positivity, ?_⟩
  filter_upwards [hbound] with T h
  intro q hq n
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [signedMode]
  unfold signedMode
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (mangoldtSquareCoeff_nonneg n)]
  have hm := (Complex.abs_re_le_norm _).trans (h (2 * Real.pi * q) (by positivity) n hn)
  exact (mul_le_mul_of_nonneg_left hm (mangoldtSquareCoeff_nonneg n)).trans_eq (by ring)

private theorem signedMode_tsum_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T => ∑' n, signedMode T q n) atTop (𝓝 (q * ∑' n, rightLandauSquareTerm n)) := by
  obtain ⟨C, _, hbound⟩ := eventually_signedMode_bound
  rw [← tsum_mul_left]
  apply tendsto_tsum_of_dominated_convergence
    (summable_mangoldtSquareCoeff_rationalModeWeight_sq.mul_left (C * q))
    (fun n => signedMode_tendsto n hq)
  exact hbound.mono (fun _ h => h q hq)

private theorem scaled_edge_eq_tsum {T : ℝ} (hT : 1 < T) (q : ℝ) :
    Real.log T ^ 2 * sampledRightLandauLine T q = ∑' n, signedMode T q n := by
  have hT0 := zero_lt_one.trans hT
  have hL := Real.log_pos hT
  let a := copyOrdinate T
  let b (i : Copies T) := min T (a i + 2 * Real.pi * q / Real.log T)
  let f (i : Copies T) (n : ℕ) :=
    (mangoldtSquareCoeff n : ℂ) * finitePhaseKernel (a i) (b i) (-Real.log n)
  have hs (i : Copies T) : Summable (f i) := summable_mangoldtKernel _ _ _
  have hr (i : Copies T) : Summable (fun n => (f i n).re) := (Complex.hasSum_re (hs i).hasSum).summable
  have hw : q / unfoldingScale T = 2 * Real.pi * q / Real.log T := by
    unfold unfoldingScale
    field_simp
  have hline (i : Copies T) :
      (rightLandauLine (a i) (min T (a i + q / unfoldingScale T)) 0).re =
      -(1 / (2 * Real.pi)) * ∑' n, (f i n).re := by
    rw [hw, rightLandauLine_eq_kernel_tsum]
    simp only [mul_zero, zero_div, Real.exp_zero, zero_sub]
    change (-((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑' n, f i n).re = _
    rw [← Complex.ofReal_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_tsum (hs i)]
  have hmode (n : ℕ) : signedMode T q n =
      -(Real.log T / T) * ∑ i : Copies T, (f i n).re := by
    unfold signedMode scaledMode rowKernel
    simp only [← Complex.ofReal_div, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum, f, a, b, ← Finset.mul_sum]
    ring
  have hl : sampledRightLandauLine T q =
      (-(1 / (2 * Real.pi)) * ∑ i : Copies T, ∑' n, (f i n).re) / unfoldedCutoff T := by
    unfold sampledRightLandauLine
    change (∑ i : Copies T, (rightLandauLine (a i) (min T (a i + q / unfoldingScale T)) 0).re) / _ = _
    simp_rw [hline]
    rw [← Finset.mul_sum]
  rw [hl]
  simp_rw [hmode]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun i _ => hr i)]
  unfold unfoldedCutoff
  field_simp

/-- Uniform bound for the complete signed Euler edge at all nonnegative unfolded
widths. The constant and the height threshold are both independent of the width. -/
theorem sampledRightLandauLine_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 ≤ q →
      |sampledRightLandauLine T q| ≤ C * (q / Real.log T ^ 2) := by
  obtain ⟨K, hK, hbound⟩ := eventually_signedMode_bound
  let w := fun n => mangoldtSquareCoeff n * rationalModeWeight 1 n ^ 2
  have hws : Summable w := summable_mangoldtSquareCoeff_rationalModeWeight_sq
  have hsum : 0 ≤ ∑' n, w n := tsum_nonneg (fun n =>
    mul_nonneg (mangoldtSquareCoeff_nonneg n) (sq_nonneg _))
  refine ⟨K * (1 + ∑' n, w n), by positivity, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (1 : ℝ)] with T ht hT
  intro q hq
  have H (n : ℕ) : ‖signedMode T q n‖ ≤ (K * q) * w n := ht q hq n
  have hb := hws.mul_left (K * q)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) H hb
  have he := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum H hb)
  rw [tsum_mul_left, ← scaled_edge_eq_tsum hT q, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg (Real.log T))] at he
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos (Real.log_pos hT))).mpr
  nlinarith only [he, mul_nonneg hK.le hq]

/-- The exact first nonvanishing term for the signed right contour edge on
actual zero occurrences. The squared prime sum is positive and finite. -/
theorem sampledRightLandauLine_log_sq_tendsto (q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun T => Real.log T ^ 2 * sampledRightLandauLine T q)
      atTop (𝓝 (q * ∑' n, rightLandauSquareTerm n)) := by
  apply (signedMode_tsum_tendsto hq).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  exact (scaled_edge_eq_tsum hT q).symm

theorem sampledRightLandauLine_log_tendsto_zero (q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun T => Real.log T * sampledRightLandauLine T q) atTop (𝓝 0) := by
  apply ((sampledRightLandauLine_log_sq_tendsto q hq).div_atTop Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  field_simp [(Real.log_pos hT).ne']

end RiemannResearch.Analysis.MontgomeryPrimeTrace
