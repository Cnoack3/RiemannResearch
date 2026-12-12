/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.EulerCorrectedZeta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation in Euler summation above the height

Source: the moving energy problem and EulerCorrectedZeta.value_error.
Normalize the variation of x^(-s) across each unit cell by its endpoint
difference. The resulting scalar has uniformly bounded variation for
n ≥ 2 ‖s + 1‖. Summation by parts then avoids the factor of the height
lost in the absolute Euler remainder.
-/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.EulerCellCancellation
open EulerCorrectedZeta

private theorem power_cont (s : ℂ) {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (hp : ∀ x ∈ uIcc a b, 0 < f x) :
    ContinuousOn (fun x => (f x : ℂ) ^ s) (uIcc a b) := by
  have hl : ContinuousOn (fun x => Real.log (f x)) (uIcc a b) :=
    Real.continuousOn_log.comp hf.continuousOn (fun x hx => (hp x hx).ne')
  have he : ContinuousOn (fun x => exp ((Real.log (f x) : ℂ) * s)) (uIcc a b) :=
    continuous_exp.comp_continuousOn ((continuous_ofReal.comp_continuousOn hl).mul
      continuousOn_const)
  apply he.congr
  intro x hx
  change (f x : ℂ) ^ s = exp ((Real.log (f x) : ℂ) * s)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (hp x hx).ne'),
    ← Complex.ofReal_log (hp x hx).le]

theorem power_lipschitz {p : ℂ} (hp : 0 < p.re) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ‖(a : ℂ) ^ (-p) - (b : ℂ) ^ (-p)‖ ≤ ‖p‖ * |b - a| := by
  have hp0 : p ≠ 0 := by intro he; simp [he] at hp
  have hlo (x : ℝ) (hx : x ∈ uIcc a b) : 1 ≤ x := (le_min ha hb).trans hx.1
  have he : p * (∫ x : ℝ in a..b, (x : ℂ) ^ (-p-1)) =
      (a : ℂ) ^ (-p) - (b : ℂ) ^ (-p) := by
    rw [integral_cpow, sub_add_cancel]
    · field_simp
      ring
    · exact Or.inr ⟨fun h => hp0 (by linear_combination -h),
        fun h => (by linarith only [hlo 0 h])⟩
  rw [← he, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa only [one_mul] using (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := 1) (f := fun x : ℝ => (x : ℂ) ^ (-p-1)) (by
      intro x hx
      have hx1 := hlo x (uIoc_subset_uIcc hx)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx1), sub_re, neg_re, one_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)))

def cellKernel (s : ℂ) (z v : ℝ) : ℂ :=
  ((1 + v * z : ℝ) : ℂ) ^ (-(s + 1))

def primitive (s : ℂ) (z v : ℝ) : ℂ := ∫ u in (0 : ℝ)..v, cellKernel s z u

private theorem kernel_int (s : ℂ) {z v : ℝ} (hz : 0 ≤ z) (hv : 0 ≤ v) :
    IntervalIntegrable (cellKernel s z) volume 0 v := by
  apply ContinuousOn.intervalIntegrable
  apply power_cont _ (by fun_prop)
  intro u hu
  rw [uIcc_of_le hv] at hu
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu.1 hz)

theorem primitive_le {s : ℂ} (hs : 0 < s.re) {z v : ℝ} (hz : 0 ≤ z) (hv : v ∈ Icc 0 1) :
    ‖primitive s z v‖ ≤ 1 := by
  have h : ‖primitive s z v‖ ≤ 1 * |v - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hv.1] at hu
    have hx : 1 ≤ 1 + u * z := le_add_of_nonneg_right (mul_nonneg hu.1.le hz)
    rw [cellKernel, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx),
      neg_re, add_re, one_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  rw [sub_zero, abs_of_nonneg hv.1, one_mul] at h
  exact h.trans hv.2

theorem primitive_diff {s : ℂ} (hs : 0 < s.re) {z w v : ℝ}
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : v ∈ Icc 0 1) :
    ‖primitive s z v - primitive s w v‖ ≤ ‖s + 1‖ * |z - w| := by
  rw [primitive, primitive, ← intervalIntegral.integral_sub
    (kernel_int s hz hv.1) (kernel_int s hw hv.1)]
  apply le_trans (b := ‖s + 1‖ * |z - w| * |v - 0|)
  · apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hv.1] at hu
    have hp : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
    refine (power_lipschitz hp (le_add_of_nonneg_right (mul_nonneg hu.1.le hz))
      (le_add_of_nonneg_right (mul_nonneg hu.1.le hw))).trans ?_
    rw [show 1 + u * w - (1 + u * z) = u * (w - z) by ring,
      abs_mul, abs_of_pos hu.1, abs_sub_comm w z]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hu.2.trans hv.2))
      (norm_nonneg _)
  · rw [sub_zero, abs_of_nonneg hv.1]
    exact mul_le_of_le_one_right (by positivity) hv.2

theorem primitive_lower {s : ℂ} (hs : 0 < s.re) {z : ℝ}
    (hz : 0 ≤ z) (h : ‖s + 1‖ * z ≤ 1 / 2) : 1 / 2 ≤ ‖primitive s z 1‖ := by
  have h1 : primitive s 0 1 = 1 := by simp [primitive, cellKernel]
  have he := primitive_diff hs (le_refl 0) hz (right_mem_Icc.mpr zero_le_one)
  have hh := norm_le_norm_sub_add (primitive s 0 1) (primitive s z 1)
  rw [zero_sub, abs_neg, abs_of_nonneg hz] at he
  rw [show ‖primitive s 0 1‖ = 1 by rw [h1, norm_one]] at hh
  linarith only [he, hh, h]

theorem primitive_eq {s : ℂ} (hs : 0 < s.re) {z v : ℝ} (hz : 0 < z) (hv : 0 ≤ v) :
    primitive s z v = (z : ℂ)⁻¹ * ((1 - ((1 + v * z : ℝ) : ℂ) ^ (-s)) / s) := by
  let f := fun u : ℝ => ((u + 1 : ℝ) : ℂ) ^ (-(s+1))
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have he (u : ℝ) : cellKernel s z u = f (u * z) := by
    simp only [cellKernel, f, add_comm (1 : ℝ)]
  unfold primitive
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_right f hz.ne', zero_mul, Complex.real_smul,
    Complex.ofReal_inv]
  unfold f
  rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => (x : ℂ) ^ (-(s+1))) 1,
    zero_add, integral_cpow]
  · rw [show -(s+1) + 1 = -s by ring, add_comm (v * z), Complex.ofReal_one, Complex.one_cpow,
      div_neg, ← neg_div, neg_sub]
  · right
    refine ⟨fun h => hs0 (by linear_combination -h), ?_⟩
    rw [uIcc_of_le (le_add_of_nonneg_left (mul_nonneg hv hz.le))]
    exact fun h => (by norm_num : ¬(1 : ℝ) ≤ 0) h.1

private theorem primitive_int {s : ℂ} (hs : 0 < s.re) {z : ℝ} (hz : 0 < z) :
    IntervalIntegrable (primitive s z) volume 0 1 := by
  have hh : ContinuousOn (fun v : ℝ => ((1 + v * z : ℝ) : ℂ) ^ (-s)) (uIcc 0 1) := by
    apply power_cont _ (by fun_prop)
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv.1 hz.le)
  have hc : ContinuousOn (fun v : ℝ => (z : ℂ)⁻¹ *
      ((1 - ((1 + v * z : ℝ) : ℂ) ^ (-s)) / s)) (uIcc 0 1) :=
    continuousOn_const.mul ((continuousOn_const.sub hh).div_const _)
  apply ContinuousOn.intervalIntegrable
  apply hc.congr
  intro v hv
  rw [uIcc_of_le zero_le_one] at hv
  exact primitive_eq hs hz hv.1

def mean (s : ℂ) (z : ℝ) : ℂ := ∫ v in (0 : ℝ)..1, primitive s z v

def ratio (s : ℂ) (z : ℝ) : ℂ := mean s z / primitive s z 1

theorem mean_le {s : ℂ} (hs : 0 < s.re) {z : ℝ} (hz : 0 ≤ z) :
    ‖mean s z‖ ≤ 1 := by
  have h : ‖mean s z‖ ≤ 1 * |(1:ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    rw [uIoc_of_le zero_le_one] at hv
    exact primitive_le hs hz ⟨hv.1.le,hv.2⟩
  simpa using h

theorem mean_diff {s : ℂ} (hs : 0 < s.re) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    ‖mean s z - mean s w‖ ≤ ‖s + 1‖ * |z - w| := by
  rw [mean, mean, ← intervalIntegral.integral_sub (primitive_int hs hz) (primitive_int hs hw)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun v => primitive s z v - primitive s w v) (C := ‖s + 1‖ * |z - w|) (by
      intro v hv
      rw [uIoc_of_le zero_le_one] at hv
      exact primitive_diff hs hz.le hw.le ⟨hv.1.le,hv.2⟩)
  simpa using h

private theorem norm_div_half {a b : ℂ} (hb : 1 / 2 ≤ ‖b‖) :
    ‖a / b‖ ≤ 2 * ‖a‖ := by
  rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖b‖)]
  linarith only [mul_le_mul_of_nonneg_left hb (norm_nonneg a)]

theorem ratio_le {s : ℂ} (hs : 0 < s.re) {z : ℝ} (hz : 0 < z)
    (h : ‖s + 1‖ * z ≤ 1 / 2) : ‖ratio s z‖ ≤ 2 := by
  have he := norm_div_half (a := mean s z) (primitive_lower hs hz.le h)
  unfold ratio
  linarith only [he, mean_le hs hz.le]

theorem ratio_diff {s : ℂ} (hs : 0 < s.re) {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (h : ‖s + 1‖ * z ≤ 1 / 2) (h' : ‖s + 1‖ * w ≤ 1 / 2) :
    ‖ratio s z - ratio s w‖ ≤ 6 * ‖s + 1‖ * |z - w| := by
  have h₁ := primitive_lower hs hz.le h
  have h₂ := primitive_lower hs hw.le h'
  have hz0 : primitive s z 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw0 : primitive s w 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : ratio s z - ratio s w =
      (mean s z - mean s w - ratio s w * (primitive s z 1 - primitive s w 1)) /
        primitive s z 1 := by
    unfold ratio
    field_simp
    ring
  rw [he]
  apply (norm_div_half h₁).trans
  have ha := norm_sub_le (mean s z - mean s w) (ratio s w * (primitive s z 1 - primitive s w 1))
  rw [norm_mul] at ha
  have hb := mul_le_mul (ratio_le hs hw h')
    (primitive_diff hs hz.le hw.le (right_mem_Icc.mpr zero_le_one)) (norm_nonneg _) (by norm_num)
  linarith only [ha, hb, mean_diff hs hz hw]

def node (s : ℂ) (n : ℕ) : ℂ := (n : ℂ) ^ (-s)

def leftApprox (s : ℂ) (n : ℕ) : ℂ := zetaApprox n s - node s n

private theorem positive_cpow_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    ((x * y : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * (y : ℂ) ^ s := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (mul_pos hx hy).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
    ← Complex.ofReal_log (mul_pos hx hy).le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add,
    add_mul, Complex.exp_add]

private theorem node_increment {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 1 ≤ n)
    {v : ℝ} (hv : 0 ≤ v) :
    node s n - ((v + n : ℝ) : ℂ) ^ (-s) =
      (node s n * s / (n : ℂ)) * primitive s (n : ℝ)⁻¹ v := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have he := positive_cpow_mul hn0
    (show 0 < 1 + v * (n : ℝ)⁻¹ by positivity) (-s)
  rw [show (n : ℝ) * (1 + v * (n : ℝ)⁻¹) = v + n by field_simp; ring,
    Complex.ofReal_natCast] at he
  rw [primitive_eq hs (inv_pos.mpr hn0) hv, he, Complex.ofReal_inv, Complex.ofReal_natCast, inv_inv]
  unfold node
  field_simp

private theorem left_increment {s : ℂ} (hs1 : s ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    leftApprox s (n + 1) - leftApprox s n =
      node s n - ∫ v in (0 : ℝ)..1, ((v + n : ℝ) : ℂ) ^ (-s) := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : (∫ v in (0 : ℝ)..1, ((v + n : ℝ) : ℂ) ^ (-s)) =
      ((↑(n+1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) := by
    rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => (x : ℂ) ^ (-s)) (n : ℝ),
      zero_add, integral_cpow]
    · rw [show -s + 1 = 1 - s by ring, add_comm (1 : ℝ) (n : ℝ)]
      push_cast
      rfl
    · right
      refine ⟨fun h => hs1 (neg_injective h), ?_⟩
      rw [uIcc_of_le (le_add_of_nonneg_left zero_le_one)]
      exact fun h => (not_le.mpr hn0) h.1
  rw [he, leftApprox, leftApprox, zetaApprox, zetaApprox, Finset.sum_range_succ]
  unfold node
  rw [one_div, ← Complex.cpow_neg]
  ring

theorem cell_step {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {n : ℕ}
    (hn : 1 ≤ n) (h : ‖s + 1‖ * (n : ℝ)⁻¹ ≤ 1 / 2) :
    leftApprox s (n + 1) - leftApprox s n =
      (node s n - node s (n+1)) * ratio s (n : ℝ)⁻¹ := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp : primitive s (n : ℝ)⁻¹ 1 ≠ 0 :=
    norm_pos_iff.mp (by linarith only [primitive_lower hs (inv_pos.mpr hn0).le h])
  have h₁ := node_increment hs hn (v := 1) zero_le_one
  rw [add_comm (1 : ℝ), Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast] at h₁
  have hnode : node s n - node s (n+1) =
      (node s n * s / (n : ℂ)) * primitive s (n : ℝ)⁻¹ 1 := by
    simpa only [node, Nat.cast_add, Nat.cast_one] using h₁
  have hc : IntervalIntegrable (fun v : ℝ => ((v + n : ℝ) : ℂ) ^ (-s)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply power_cont _ (by fun_prop)
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    exact add_pos_of_nonneg_of_pos hv.1 hn0
  rw [left_increment hs1 hn, hnode, ratio, mul_assoc, mul_div_cancel₀ _ hp, mean,
    ← intervalIntegral.integral_const_mul]
  have hconst : (∫ _ in (0 : ℝ)..1, node s n) = node s n := by simp
  conv_lhs => lhs; rw [← hconst]
  rw [← intervalIntegral.integral_sub intervalIntegrable_const hc]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le zero_le_one] at hv
  exact node_increment hs hn hv.1

end RiemannResearch.Analysis.EulerCellCancellation
