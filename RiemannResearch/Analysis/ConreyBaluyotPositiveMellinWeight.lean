/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotEstermannMellin
import RiemannResearch.Analysis.ConreyBaluyotMellinContour
import RiemannResearch.Analysis.ConreyBaluyotPrimitiveTwistAssembly

/-! # A positive series for Baluyot's actual mollifier weight

Specializing the absolute-convergence Estermann–Mellin inversion to the trivial
twist gives the original weight from Baluyot, *On the zeros of Riemann's
zeta-function* (Rochester dissertation), equation (1.2.7), for every positive
scale. Summing a geometric progression on each row gives an explicit Lambert
series. Its terms are positive, which bounds the normalizing denominator and
the true Möbius coefficients uniformly in the abscissa and cutoff. On each
primitive fiber the arithmetic sign is constant, giving an exact identity
for total variation. These estimates concern coefficients independently of the
signed Estermann ray sums.
-/
noncomputable section
open Complex MeasureTheory
open scoped BigOperators

namespace RiemannResearch.Analysis.ConreyBaluyot

private def weightHeight (x : ℝ) : ℂ := I * (((2 * Real.pi * x)⁻¹ : ℝ) : ℂ)

private theorem weightHeight_im_pos {x : ℝ} (hx : 0 < x) : 0 < (weightHeight x).im := by
  simp [weightHeight, Complex.mul_im] <;> positivity

private theorem weightHeight_mul {x : ℝ} (hx : 0 < x) :
    -2 * (Real.pi : ℂ) * I * weightHeight x = ((x : ℂ)⁻¹) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [weightHeight, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [show -2 * (Real.pi : ℂ) * I * (I * (2 * (Real.pi : ℂ) * (x : ℂ))⁻¹) =
      -(2 * (Real.pi : ℂ)) * (I * I) * (2 * (Real.pi : ℂ) * (x : ℂ))⁻¹ by ring,
    Complex.I_mul_I]
  field_simp

private theorem positive_inv_cpow_neg (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (x : ℂ)⁻¹ ^ (-s) = (x : ℂ) ^ s := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hx'), Complex.cpow_def_of_ne_zero hx',
    ← Complex.ofReal_inv, ← Complex.ofReal_log (inv_nonneg.mpr hx.le),
    Real.log_inv, Complex.ofReal_neg, Complex.ofReal_log hx.le]
  congr 1
  ring

/-- Modulus-one inversion expresses the actual weight as an absolutely convergent
heat sum, for arbitrary positive scale and every σ > 1/2. -/
private theorem weight_mul_scale_zeta_eq_damped {σ x : ℝ} (hσ : 1 / 2 < σ) (hx : 0 < x) :
    weight σ x * ((x : ℂ) * riemannZeta ((2 * σ : ℝ) : ℂ)) =
      estermannDampedSeries (0 : ZMod 1) ((2 * σ - 1 : ℝ) : ℂ) 0 (weightHeight x) := by
  have hz : riemannZeta ((2 * σ : ℝ) : ℂ) ≠ 0 := by
    intro h
    have := one_le_norm_riemannZeta_real (q := 2 * σ) (by linarith)
    rw [h, norm_zero] at this
    norm_num at this
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [estermannDampedSeries_eq_mellinIntegral (c := 2) _ _ _ (weightHeight_im_pos hx)
    (by norm_num) (by simp; linarith) (by norm_num), weightHeight_mul hx]
  simp only [weight, weightOnLine, one_div, Complex.ofReal_ofNat]
  rw [mul_assoc, ← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  unfold mellinIntegrand estermannMellinKernel
  dsimp only
  simp only [Complex.ofReal_one]
  rw [estermann_mod_one_eq_zeta_product, positive_inv_cpow_neg x hx]
  have hs : (2 : ℂ) + I * (t : ℂ) = ((1 : ℂ) + I * t) + 1 := by ring
  rw [hs, Complex.cpow_add (1 + I * (t : ℂ)) 1 hx', Complex.cpow_one, add_zero]
  have ha : (1 : ℂ) + I * t + 1 + ((2 * σ - 1 : ℝ) : ℂ) =
      ((2 * σ : ℝ) : ℂ) + (1 + I * t) := by push_cast; ring
  have hb : (1 : ℂ) + I * t + 1 = 1 + (1 + I * t) := by ring
  rw [ha, hb]
  field_simp

/-- The zero row and zero column are omitted, as in Mathlib's L-series convention. -/
def weightHeatTerm (σ x : ℝ) (p : ℕ × ℕ) : ℝ :=
  if p.1 = 0 ∨ p.2 = 0 then 0
  else Real.exp (-((p.1 : ℝ) * (p.2 : ℝ) / x)) / (p.1 : ℝ) ^ (2 * σ - 1)

theorem weightHeatTerm_nonneg (σ x : ℝ) (p : ℕ × ℕ) : 0 ≤ weightHeatTerm σ x p := by
  unfold weightHeatTerm
  split_ifs <;> positivity

private theorem dampedTerm_eq_weightHeatTerm {σ x : ℝ} (hx : 0 < x) (p : ℕ × ℕ) :
    estermannDampedTerm (0 : ZMod 1) ((2 * σ - 1 : ℝ) : ℂ) 0 (weightHeight x) p =
      (weightHeatTerm σ x p : ℂ) := by
  rcases p with ⟨m, n⟩
  by_cases hm : m = 0
  · simp [hm, estermannDampedTerm, estermannTerm, weightHeatTerm, LSeries.term_def]
  by_cases hn : n = 0
  · simp [hn, estermannDampedTerm, estermannTerm, weightHeatTerm, LSeries.term_def]
  have hexp : 2 * (Real.pi : ℂ) * I * (m : ℂ) * (n : ℂ) * weightHeight x =
      ((-((m : ℝ) * n / x) : ℝ) : ℂ) := by
    rw [show 2 * (Real.pi : ℂ) * I * (m : ℂ) * (n : ℂ) * weightHeight x =
      -((-2 * (Real.pi : ℂ) * I * weightHeight x) * (m : ℂ) * (n : ℂ)) by ring,
      weightHeight_mul hx]
    push_cast
    ring
  simp [estermannDampedTerm, estermannTerm, weightHeatTerm, LSeries.term_def, hm, hn, hexp,
    Complex.ofReal_cpow (Nat.cast_nonneg m), Complex.ofReal_exp, div_eq_mul_inv]

theorem summable_weightHeatTerm (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    Summable (weightHeatTerm σ x) := by
  have h := summable_norm_estermannDampedTerm (0 : ZMod 1) ((2 * σ - 1 : ℝ) : ℂ) 0
    (weightHeight_im_pos hx)
  exact h.congr fun p => by
    rw [dampedTerm_eq_weightHeatTerm hx, Complex.norm_of_nonneg (weightHeatTerm_nonneg _ _ _)]

/-- Positive-expansion identity, with a single nonzero denominator independent of scale. -/
theorem weight_mul_scale_zeta_eq_heat {σ x : ℝ} (hσ : 1 / 2 < σ) (hx : 0 < x) :
    weight σ x * ((x : ℂ) * riemannZeta ((2 * σ : ℝ) : ℂ)) =
      ((∑' p : ℕ × ℕ, weightHeatTerm σ x p : ℝ) : ℂ) := by
  rw [weight_mul_scale_zeta_eq_damped hσ hx, estermannDampedSeries, Complex.ofReal_tsum]
  exact tsum_congr (dampedTerm_eq_weightHeatTerm hx)

theorem weight_re_pos_of_pos {σ x : ℝ} (hσ : 1 / 2 < σ) (hx : 0 < x) :
    0 < (weight σ x).re := by
  let Z := ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) ((2 * σ : ℝ) : ℂ) n‖
  have hz : riemannZeta ((2 * σ : ℝ) : ℂ) = (Z : ℂ) :=
    riemannZeta_real_eq_tsum_norm (by linarith)
  have hZ : 1 ≤ Z := by
    have h := one_le_norm_riemannZeta_real (q := 2 * σ) (by linarith)
    rwa [hz, Complex.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)] at h
  have hheat : 0 < ∑' p : ℕ × ℕ, weightHeatTerm σ x p := by
    apply lt_of_lt_of_le (b := weightHeatTerm σ x (1, 1))
    · simp [weightHeatTerm, Real.exp_pos]
    · exact (summable_weightHeatTerm σ hx).le_tsum _ (fun p _ => weightHeatTerm_nonneg _ _ p)
  have h := congrArg Complex.re (weight_mul_scale_zeta_eq_heat hσ hx)
  rw [hz] at h
  simp [Complex.mul_re, Complex.mul_im] at h
  by_contra! hle
  have := mul_nonpos_of_nonpos_of_nonneg hle (mul_nonneg hx.le (by linarith : 0 ≤ Z))
  linarith

theorem weight_ne_zero_of_pos {σ x : ℝ} (hσ : 1 / 2 < σ) (hx : 0 < x) :
    weight σ x ≠ 0 := fun h => by simpa [h] using weight_re_pos_of_pos hσ hx


/-- Row sum of the positive heat expansion. -/
def weightLambertRow (σ x : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else
    ((m : ℝ) ^ (2 * σ - 1))⁻¹ / (Real.exp ((m : ℝ) / x) - 1)

set_option maxHeartbeats 600000 in
-- Reindexing the complex-analytic heat row and evaluating its real reciprocal require extra reduction.
private theorem weightHeatTerm_row_sum (σ : ℝ) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    ∑' n : ℕ, weightHeatTerm σ x (m, n) = weightLambertRow σ x m := by
  by_cases hm : m = 0
  · simp [hm, weightHeatTerm, weightLambertRow]
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  let a := (m : ℝ) / x
  let q := Real.exp (-a)
  let b := (m : ℝ) ^ (2 * σ - 1)
  have ha : 0 < a := div_pos hm0 hx
  have hb : 0 < b := Real.rpow_pos_of_pos hm0 _
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hgeom := (hasSum_geometric_of_lt_one (le_of_lt (Real.exp_pos (-a))) hq).mul_left (q / b)
  have hr (n : ℕ) : weightHeatTerm σ x (m, n + 1) = (q / b) * q ^ n := by
    simp only [weightHeatTerm, hm, Nat.succ_ne_zero, or_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have he : -((m : ℝ) * ((n : ℝ) + 1) / x) = -a + (n : ℝ) * (-a) := by dsimp [a]; ring
    rw [he, Real.exp_add, Real.exp_nat_mul]
    dsimp [q, b]
    ring
  have hs : Summable (fun n : ℕ => weightHeatTerm σ x (m, n + 1)) :=
    hgeom.summable.congr fun n => (hr n).symm
  have hfull : Summable (fun n : ℕ => weightHeatTerm σ x (m, n)) :=
    (summable_nat_add_iff 1).mp hs
  have hsplit := hfull.sum_add_tsum_nat_add 1
  change (∑ j ∈ Finset.range 1, weightHeatTerm σ x (m, j)) + (∑' n : ℕ,
    weightHeatTerm σ x (m, n + 1)) = ∑' n : ℕ, weightHeatTerm σ x (m, n) at hsplit
  rw [Finset.sum_range_one, show weightHeatTerm σ x (m, 0) = 0 by simp [weightHeatTerm], zero_add] at hsplit
  rw [← hsplit, tsum_congr hr, hgeom.tsum_eq]
  simp only [weightLambertRow, hm, ↓reduceIte]
  change (q / b) * (1 - q)⁻¹ = b⁻¹ / (Real.exp a - 1)
  have he : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  dsimp [q]
  rw [Real.exp_neg]
  field_simp [ne_of_gt (Real.exp_pos a), (sub_ne_zero.mpr he.ne'), hb.ne',
    sub_ne_zero.mpr (ne_of_gt (show 1 > (Real.exp a)⁻¹ by
      rw [← Real.exp_neg]; exact hq))] <;> ring

theorem summable_weightLambertRow (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    Summable (weightLambertRow σ x) := by
  have h := (summable_weightHeatTerm σ hx).prod
  exact h.congr fun m => weightHeatTerm_row_sum σ hx m

theorem weight_mul_scale_zeta_eq_lambert {σ x : ℝ} (hσ : 1 / 2 < σ) (hx : 0 < x) :
    weight σ x * ((x : ℂ) * riemannZeta ((2 * σ : ℝ) : ℂ)) =
      ((∑' m : ℕ, weightLambertRow σ x m : ℝ) : ℂ) := by
  rw [weight_mul_scale_zeta_eq_heat hσ hx, (summable_weightHeatTerm σ hx).tsum_prod]
  exact congrArg Complex.ofReal (tsum_congr (weightHeatTerm_row_sum σ hx))

private theorem nat_mul_sinh_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (n : ℝ) * Real.sinh u ≤ Real.sinh ((n : ℝ) * u) := by
  have hc (v : ℝ) : 1 ≤ Real.cosh v := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hv := Real.exp_pos v
    field_simp <;> nlinarith [sq_nonneg (Real.exp v - 1)]
  have hsp (v : ℝ) (hv : 0 ≤ v) : 0 ≤ Real.sinh v := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  induction n with
  | zero => simp
  | succ n ih =>
    have hnu : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
    have hsu : 0 ≤ Real.sinh u := hsp _ hu
    have hsn : 0 ≤ Real.sinh ((n : ℝ) * u) := hsp _ hnu
    simp only [Nat.cast_succ, add_mul, one_mul, Real.sinh_add]
    nlinarith [mul_nonneg hsn (sub_nonneg.mpr (hc u)),
      mul_nonneg hsu (sub_nonneg.mpr (hc ((n : ℝ) * u)))]

private theorem exp_sub_one_eq_sinh (a : ℝ) :
    Real.exp a - 1 = 2 * Real.exp (a / 2) * Real.sinh (a / 2) := by
  rw [Real.sinh_eq, Real.exp_neg]
  have h := Real.exp_pos (a / 2)
  have he : Real.exp a = Real.exp (a / 2) * Real.exp (a / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  field_simp

private theorem lambert_integer_ratio {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    (n : ℝ) / (Real.exp ((n : ℝ) * a) - 1) ≤
      Real.exp (-(((n : ℝ) - 1) * a / 2)) / (Real.exp a - 1) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd₁ := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hd₂ := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hn' ha))
  rw [div_le_div_iff₀ hd₂ hd₁, exp_sub_one_eq_sinh a, exp_sub_one_eq_sinh ((n : ℝ) * a)]
  have he : Real.exp (-(((n : ℝ) - 1) * a / 2)) * Real.exp ((n : ℝ) * a / 2) =
      Real.exp (a / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hs := nat_mul_sinh_le n (show 0 ≤ a / 2 by positivity)
  rw [show (n : ℝ) * (a / 2) = (n : ℝ) * a / 2 by ring] at hs
  calc
    _ = (2 * Real.exp (a / 2)) * ((n : ℝ) * Real.sinh (a / 2)) := by ring
    _ ≤ (2 * Real.exp (a / 2)) * Real.sinh ((n : ℝ) * a / 2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [← he]; ring

theorem weightLambertRow_scaled_le (σ : ℝ) {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    (m : ℕ) :
    (n : ℝ) * weightLambertRow σ (x / n) m ≤
      Real.exp (-(((n : ℝ) - 1) / (2 * x))) * weightLambertRow σ x m := by
  by_cases hm : m = 0
  · simp [hm, weightLambertRow]
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let a := (m : ℝ) / x
  have ha : 0 < a := div_pos (by linarith) hx
  have hs := lambert_integer_ratio hn ha
  have hexp : Real.exp (-(((n : ℝ) - 1) * a / 2)) ≤ Real.exp (-(((n : ℝ) - 1) / (2 * x))) := by
    apply Real.exp_le_exp.mpr
    dsimp [a]
    field_simp [hx] <;> nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (sub_nonneg.mpr hm1)]
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hs' := hs.trans (div_le_div_of_nonneg_right hexp hd.le)
  simp only [weightLambertRow, hm, ↓reduceIte]
  rw [show (m : ℝ) / (x / (n : ℝ)) = (n : ℝ) * a by
    dsimp [a]; simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring]
  let B := ((m : ℝ) ^ (2 * σ - 1))⁻¹
  have hB : 0 ≤ B := inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  calc
    _ = ((n : ℝ) / (Real.exp ((n : ℝ) * a) - 1)) * B := by dsimp [B]; ring
    _ ≤ (Real.exp (-(((n : ℝ) - 1) / (2*x))) / (Real.exp a - 1)) * B :=
      mul_le_mul_of_nonneg_right hs' hB
    _ = _ := by dsimp [B, a]; ring


private theorem weightZeta_eq_ofReal {σ : ℝ} (hσ : 1 / 2 < σ) :
    riemannZeta ((2 * σ : ℝ) : ℂ) = ((riemannZeta ((2 * σ : ℝ) : ℂ)).re : ℂ) := by
  rw [riemannZeta_real_eq_tsum_norm (by linarith)]; simp

private theorem weightZeta_re_pos {σ : ℝ} (hσ : 1 / 2 < σ) :
    0 < (riemannZeta ((2 * σ : ℝ) : ℂ)).re := by
  have hz := one_le_norm_riemannZeta_real (q := 2 * σ) (by linarith)
  rw [riemannZeta_real_eq_tsum_norm (by linarith),
    Complex.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)] at hz
  rw [riemannZeta_real_eq_tsum_norm (by linarith), Complex.ofReal_re]
  linarith

private theorem weight_eq_ofReal_re {σ x : ℝ} (hx : 0 < x) :
    weight σ x = ((weight σ x).re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using (weight_im_eq_zero (σ := σ) hx)

private theorem real_weight_scale_zeta_eq_sum {σ x : ℝ} (hσ : 1 / 2 < σ) (hx : 0 < x) :
    (weight σ x).re * (x * (riemannZeta ((2 * σ : ℝ) : ℂ)).re) =
      ∑' m : ℕ, weightLambertRow σ x m := by
  have h := congrArg Complex.re (weight_mul_scale_zeta_eq_lambert hσ hx)
  rw [weightZeta_eq_ofReal hσ] at h
  simpa only [Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, mul_zero, add_zero, sub_zero] using h

/-- The coefficient damping estimate has no large-height threshold and no
unspecified constant. It retains the exact arithmetic support. -/
theorem norm_mollifierCoefficient_le_moebius_exp {σ y : ℝ} (hσ : 1 / 2 < σ)
    (hy : 0 < y) {n : ℕ} (hn : 0 < n) :
    ‖mollifierCoefficient σ y n‖ ≤
      ‖(ArithmeticFunction.moebius n : ℂ)‖ * Real.exp (-(((n : ℝ) - 1) / (2 * y))) := by
  let E := Real.exp (-(((n : ℝ) - 1) / (2 * y)))
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy' := div_pos hy hn'
  have hl := (summable_weightLambertRow σ hy').mul_left (n : ℝ)
  have hr := (summable_weightLambertRow σ hy).mul_left E
  have hs := hl.tsum_le_tsum (fun m => weightLambertRow_scaled_le σ hy hn m) hr
  rw [tsum_mul_left, tsum_mul_left, ← real_weight_scale_zeta_eq_sum hσ hy',
    ← real_weight_scale_zeta_eq_sum hσ hy] at hs
  let Z := (riemannZeta ((2 * σ : ℝ) : ℂ)).re
  change (n : ℝ) * ((weight σ (y / n)).re * ((y / n) * Z)) ≤
    E * ((weight σ y).re * (y * Z)) at hs
  have hscale : (n : ℝ) * ((weight σ (y / n)).re * ((y / n) * Z)) =
    (weight σ (y / n)).re * (y * Z) := by field_simp
  rw [hscale, ← mul_assoc E _ _] at hs
  have hratio := le_of_mul_le_mul_right hs (mul_pos hy (weightZeta_re_pos hσ))
  rw [mollifierCoefficient, norm_mul, norm_div, weight_eq_ofReal_re hy',
    weight_eq_ofReal_re hy, Complex.norm_of_nonneg (weight_re_pos_of_pos hσ hy').le,
    Complex.norm_of_nonneg (weight_re_pos_of_pos hσ hy).le]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (weight_re_pos_of_pos hσ hy)).mpr hratio)
    (norm_nonneg _)

theorem norm_mollifierCoefficient_le_one_of_pos {σ y : ℝ} (hσ : 1 / 2 < σ)
    (hy : 0 < y) {n : ℕ} (hn : 0 < n) : ‖mollifierCoefficient σ y n‖ ≤ 1 := by
  have he : Real.exp (-(((n : ℝ) - 1) / (2 * y))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    exact neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr hn1) (by positivity))
  have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
  exact (norm_mollifierCoefficient_le_moebius_exp hσ hy hn).trans
    ((mul_le_mul hm he (le_of_lt (Real.exp_pos _)) zero_le_one).trans_eq (one_mul _))





/-- Every finite selection of indices beyond N obeys this absolute tail bound,
independently of the polynomial cutoff and of σ > 1/2. -/
theorem sum_norm_mollifierCoefficient_tail_le {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    (N : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, ‖mollifierCoefficient σ y (N + 1 + j)‖ ≤
      Real.exp (-(N : ℝ) / (2 * y)) / (1 - Real.exp (-1 / (2 * y))) := by
  let q := Real.exp (-1 / (2 * y))
  let A := Real.exp (-(N : ℝ) / (2 * y))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hg := (hasSum_geometric_of_lt_one hq0 hq1).mul_left A
  have he (j : ℕ) : Real.exp (-((((N + 1 + j : ℕ) : ℝ) - 1) / (2 * y))) = A * q ^ j := by
    dsimp [q, A]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ ≤ ∑ j ∈ s, A * q ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      have h := norm_mollifierCoefficient_le_moebius_exp hσ hy (n := N + 1 + j) (by omega)
      rw [he] at h
      have hμ : ‖(ArithmeticFunction.moebius (N + 1 + j) : ℂ)‖ ≤ 1 := by
        rcases ArithmeticFunction.moebius_eq_or (N + 1 + j) with h | h | h <;> simp [h]
      exact h.trans ((mul_le_mul_of_nonneg_right hμ (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq0 j))).trans_eq (one_mul _))
    _ ≤ ∑' j : ℕ, A * q ^ j := hg.summable.sum_le_tsum s fun j _ =>
      mul_nonneg (Real.exp_pos _).le (pow_nonneg hq0 j)
    _ = _ := by
      change (∑' j : ℕ, A * q ^ j) = A / (1 - q)
      rw [div_eq_mul_inv]
      exact hg.tsum_eq

private theorem lambertRow_le_zetaTerm {σ x : ℝ} (hx : 0 < x) (m : ℕ) :
    weightLambertRow σ x m ≤ (Real.exp (1 / x) - 1)⁻¹ *
      ‖LSeries.term (1 : ℕ → ℂ) ((2 * σ : ℝ) : ℂ) m‖ := by
  by_cases hm : m = 0
  · simp [hm, weightLambertRow]
  have hm0 := Nat.pos_of_ne_zero hm
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm0
  have ha : 0 < 1 / x := one_div_pos.mpr hx
  have h := lambert_integer_ratio hm0 ha
  have he : Real.exp (-(((m : ℝ) - 1) * (1 / x) / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hd := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)).le
  have h' := h.trans (div_le_div_of_nonneg_right he hd)
  rw [weightLambertRow, if_neg hm, Real.rpow_sub_one hm'.ne', LSeries.norm_term_eq, if_neg hm]
  simp only [Pi.one_apply, norm_one, Complex.ofReal_re]
  rw [show (m : ℝ) * (1 / x) = (m : ℝ) / x by ring] at h'
  calc
    _ = ((m : ℝ) / (Real.exp ((m : ℝ) / x) - 1)) * ((m : ℝ) ^ (2 * σ))⁻¹ := by
      rw [inv_div]; ring
    _ ≤ (1 / (Real.exp (1 / x) - 1)) * ((m : ℝ) ^ (2 * σ))⁻¹ :=
      mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr (Real.rpow_nonneg hm'.le _))
    _ = _ := by ring

/-- The all-scale normalization is squeezed between two explicit multiples of the
first Lambert row. In particular the weight is strictly between zero and one. -/
theorem weight_re_explicit_bounds {σ x : ℝ} (hσ : 1 / 2 < σ) (hx : 0 < x) :
    (Real.exp (1 / x) - 1)⁻¹ / (x * (riemannZeta ((2 * σ : ℝ) : ℂ)).re) ≤
        (weight σ x).re ∧
      (weight σ x).re ≤ (Real.exp (1 / x) - 1)⁻¹ / x := by
  let c := (Real.exp (1 / x) - 1)⁻¹
  let Z := (riemannZeta ((2 * σ : ℝ) : ℂ)).re
  have hZ : 0 < Z := weightZeta_re_pos hσ
  have hsum := summable_weightLambertRow σ hx
  have hzSum : (∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) ((2 * σ : ℝ) : ℂ) n‖) = Z := by
    dsimp [Z]; rw [riemannZeta_real_eq_tsum_norm (by linarith), Complex.ofReal_re]
  have hDir : Summable (LSeries.term (1 : ℕ → ℂ) ((2 * σ : ℝ) : ℂ)) :=
    LSeriesSummable_one_iff.mpr (by simp; linarith)
  have hr := hsum.tsum_le_tsum (fun m => lambertRow_le_zetaTerm (σ := σ) hx m)
    (hDir.norm.mul_left c)
  rw [tsum_mul_left, hzSum, ← real_weight_scale_zeta_eq_sum hσ hx] at hr
  have hl := hsum.le_tsum 1 (fun m _ => by
    unfold weightLambertRow
    by_cases h : m = 0
    · simp [h]
    · simp only [if_neg h]
      exact div_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (sub_nonneg.mpr (Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) hx.le))))
  rw [← real_weight_scale_zeta_eq_sum hσ hx] at hl
  constructor
  · apply (div_le_iff₀ (mul_pos hx hZ)).mpr
    simpa [weightLambertRow, Z] using hl
  · apply (le_div_iff₀ hx).mpr
    change (weight σ x).re * (x * Z) ≤ c * Z at hr
    rw [← mul_assoc] at hr
    exact le_of_mul_le_mul_right hr hZ

theorem weight_re_lt_one_of_pos {σ x : ℝ} (hσ : 1 / 2 < σ) (hx : 0 < x) :
    (weight σ x).re < 1 := by
  apply lt_of_le_of_lt (weight_re_explicit_bounds hσ hx).2
  have ha := one_div_pos.mpr hx
  have he := Real.add_one_lt_exp ha.ne'
  have hd : 0 < Real.exp (1 / x) - 1 := by linarith
  apply (div_lt_iff₀ hx).mpr
  rw [one_mul, ← one_div, div_lt_iff₀ hd]
  have h := mul_lt_mul_of_pos_left (show 1 / x < Real.exp (1 / x) - 1 by linarith) hx
  simpa [hx.ne'] using h

/-- A common complex phase and nonnegative amplitudes give exact total variation. -/
private theorem norm_sum_common_phase {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (z : ℂ) (h : ∀ p ∈ s, ∃ b : ℝ, 0 ≤ b ∧ f p = z * (b : ℂ)) :
    ‖∑ p ∈ s, f p‖ = ∑ p ∈ s, ‖f p‖ := by
  classical
  have he (p : ι) : ∃ b : ℝ, 0 ≤ b ∧ (p ∈ s → f p = z * (b : ℂ)) := by
    by_cases hp : p ∈ s
    · obtain ⟨b, hb, he⟩ := h p hp; exact ⟨b, hb, fun _ => he⟩
    · exact ⟨0, le_rfl, fun h' => (hp h').elim⟩
  choose b hb he using he
  have he₁ : (∑ p ∈ s, f p) = z * ((∑ p ∈ s, b p : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => he p hp
  rw [he₁, norm_mul, Complex.norm_of_nonneg (Finset.sum_nonneg fun p _ => hb p), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [he p hp, norm_mul, Complex.norm_of_nonneg (hb p)]

/-- Within an actual primitive fiber, every surviving coefficient lies on
the ray with common real sign μ(q₁)μ(q₂). -/
theorem gaussianMollifierTwistWeight_primitive_phase {σ y : ℝ} (hσ : 1 / 2 < σ)
    (hy : 0 < y) (l : ℝ) {p : ℕ × ℕ} (hp : 0 < p.1 ∧ 0 < p.2) :
    ∃ b : ℝ, 0 ≤ b ∧ gaussianMollifierTwistWeight σ y l p =
      ((ArithmeticFunction.moebius (primitiveTwistIndex p).1 *
        ArithmeticFunction.moebius (primitiveTwistIndex p).2 : ℤ) : ℂ) * (b : ℂ) := by
  rcases p with ⟨h, k⟩
  change 0 < h ∧ 0 < k at hp
  let d := h.gcd k
  let H := h / d
  let K := k / d
  have hh : d * H = h := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hk : d * K = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have he := gaussianMollifierTwistWeight_common_multiplier σ y l d H K
  rw [hh, hk] at he
  change ∃ b : ℝ, 0 ≤ b ∧ gaussianMollifierTwistWeight σ y l (h, k) =
    ((ArithmeticFunction.moebius H * ArithmeticFunction.moebius K : ℤ) : ℂ) * (b : ℂ)
  by_cases hd : Squarefree d ∧ d.Coprime H ∧ d.Coprime K
  · simp only [if_pos hd] at he
    have hh' : 0 < (h : ℝ) := Nat.cast_pos.mpr hp.1
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hp.2
    have yh := div_pos hy hh'
    have yk := div_pos hy hk'
    let b := ((weight σ (y / h)).re / (weight σ y).re) *
      ((weight σ (y / k)).re / (weight σ y).re) * (h : ℝ) ^ (1 - 2*l) / (k : ℝ)
    refine ⟨b, ?_, ?_⟩
    · dsimp [b]
      exact div_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg (weight_re_pos_of_pos hσ yh).le (weight_re_pos_of_pos hσ hy).le)
        (div_nonneg (weight_re_pos_of_pos hσ yk).le (weight_re_pos_of_pos hσ hy).le))
        (Real.rpow_nonneg hh'.le _)) hk'.le
    · rw [he]
      dsimp [b]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg h),
        Complex.ofReal_natCast]
      rw [← weight_eq_ofReal_re yh, ← weight_eq_ofReal_re yk, ← weight_eq_ofReal_re hy]
  · exact ⟨0, le_rfl, by simpa [hd] using he⟩

/-- Sharp form of primitive regrouping for the actual Baluyot coefficients:
the triangle inequality is an equality on every positive primitive class. -/
theorem primitiveTwistWeight_actual_norm_eq_fiber_sum {σ y : ℝ} (hσ : 1 / 2 < σ)
    (hy : 0 < y) (l : ℝ) (s : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2) (q : ℕ × ℕ) :
    ‖primitiveTwistWeight s (gaussianMollifierTwistWeight σ y l) q‖ =
      ∑ p ∈ s.filter (fun p => primitiveTwistIndex p = q),
        ‖gaussianMollifierTwistWeight σ y l p‖ := by
  apply norm_sum_common_phase _ _ ((ArithmeticFunction.moebius q.1 * ArithmeticFunction.moebius q.2 : ℤ) : ℂ)
  intro p hp
  obtain ⟨hp, hq⟩ := Finset.mem_filter.mp hp
  simpa only [← hq] using gaussianMollifierTwistWeight_primitive_phase hσ hy l (hs p hp)

/-- Replacing repeated representations by primitive twists leaves the absolute
coefficient mass exactly unchanged for every actual cutoff and real abscissa. -/
theorem primitiveTwistWeight_actual_totalVariation_eq {σ y : ℝ} (hσ : 1 / 2 < σ)
    (hy : 0 < y) (ε l : ℝ) :
    ∑ q ∈ (gaussianMollifierIndexPairs y ε).image primitiveTwistIndex,
      ‖primitiveTwistWeight (gaussianMollifierIndexPairs y ε)
        (gaussianMollifierTwistWeight σ y l) q‖ =
      ∑ p ∈ gaussianMollifierIndexPairs y ε, ‖gaussianMollifierTwistWeight σ y l p‖ := by
  have hs : ∀ p ∈ gaussianMollifierIndexPairs y ε, 0 < p.1 ∧ 0 < p.2 := by
    intro p hp
    obtain ⟨hh, hk⟩ := Finset.mem_product.mp hp
    exact ⟨(Finset.mem_Icc.mp hh).1, (Finset.mem_Icc.mp hk).1⟩
  simp_rw [primitiveTwistWeight_actual_norm_eq_fiber_sum hσ hy l _ hs]
  exact Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _

#print axioms weight_mul_scale_zeta_eq_lambert
#print axioms weight_re_explicit_bounds
#print axioms norm_mollifierCoefficient_le_moebius_exp
#print axioms sum_norm_mollifierCoefficient_tail_le
#print axioms primitiveTwistWeight_actual_totalVariation_eq

end RiemannResearch.Analysis.ConreyBaluyot
