/-
SPDX-License-Identifier: Apache-2.0
Adapted on 2026-12-21 from the local formula development by Kristian Muri
Knausgård, preserved by Yi Liu and ajp88. See XuWindowSources.md for the
pinned source, its notices and the scope of the port. Extracted source,
relocated imports and namespaces, and adapted proofs to the local Lean version.
-/
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Complex.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Fourier transforms of compact windows of bounded variation -/

open MeasureTheory Filter Complex
open scoped BigOperators Real
noncomputable section

namespace RiemannResearch.Analysis.Xu

def un (T : ℝ) (n : ℕ) : ℝ := Real.log n / Real.log T

structure Window where
  g : ℝ → ℂ
  supp : ∀ z, g z ≠ 0 → |z| ≤ 1 / 2
  bv : BoundedVariationOn g Set.univ
  meas : Measurable g

namespace Window

def check (W : Window) (y : ℂ) : ℂ := ∫ z, W.g z * Complex.exp (2 * π * I * z * y)

def bvNorm (W : Window) : ℝ := max (∫ z, ‖W.g z‖) ((eVariationOn W.g Set.univ).toReal / (2 * π))
end Window
variable {ν : ℕ}

def phiW (W : Fin ν → Window) (ψ : ℝ) (j k : Fin ν) (u : ℝ) : ℂ :=
  (ψ⁻¹ : ℂ) * ∫ z, (W j).g z * star ((W k).g (z - u / ψ))

def Gmat (W : Fin ν → Window) (ψ : ℝ) : Matrix (Fin ν) (Fin ν) ℂ := Matrix.of fun j k => phiW W ψ j k 0

def cvec (W : Fin ν → Window) : Fin ν → ℂ := fun j => ∫ z, (W j).g z

def ccStar (W : Fin ν → Window) : Matrix (Fin ν) (Fin ν) ℂ := Matrix.vecMulVec (cvec W) (star (cvec W))

def Jwin (W : Fin ν → Window) (ψ T : ℝ) (j k : Fin ν) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊T ^ ψ⌋₊,
    ((ArithmeticFunction.vonMangoldt n / Real.log T : ℝ) : ℂ) * phiW W ψ j k (un T n) * (n : ℂ) ^ (-s)

def Mterm (W : Fin ν → Window) (ψ T : ℝ) (ρ : ℂ) (j k : Fin ν) (z : Zeta23.zetaZeroConfig.carrier) : ℂ :=
  (Zeta23.zeroMult z : ℂ) *
    ((W j).check ((ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π) : ℝ) : ℂ) *
      star ((W k).check ((ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π) : ℝ) : ℂ)))

def Mfull (W : Fin ν → Window) (ψ T : ℝ) (ρ : ℂ) : Matrix (Fin ν) (Fin ν) ℂ :=
  Matrix.of fun j k => ∑' z : Zeta23.zetaZeroConfig.carrier, Mterm W ψ T ρ j k z

def lambdaGamma (T γ : ℝ) : ℝ := Real.log (γ / (2 * π)) / Real.log T
end RiemannResearch.Analysis.Xu
end

open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder
noncomputable section

namespace RiemannResearch.Analysis.Xu

namespace LocalFormula

theorem norm_le_var_of {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ) {R : ℝ}
    (hs : ∀ z, f z ≠ 0 → |z| ≤ R) (x : ℝ) : ‖f x‖ ≤ (eVariationOn f Set.univ).toReal := by
  have h0 : f (|R| + 1) = 0 := by
    by_contra h
    have := hs _ h
    rw [abs_of_pos (by positivity)] at this
    linarith [le_abs_self R]
  have := hf.dist_le (Set.mem_univ x) (Set.mem_univ (|R| + 1))
  rwa [h0, dist_zero_right] at this

theorem integrable_of_bv {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ) (hm : Measurable f) {R : ℝ}
    (hs : ∀ z, f z ≠ 0 → |z| ≤ R) : Integrable f := by
  have hsub : Function.support f ⊆ Set.Icc (-R) R := fun z hz => abs_le.mp (hs z hz)
  rw [← integrableOn_iff_integrable_of_support_subset hsub]
  exact Measure.integrableOn_of_bounded (by simp [Real.volume_Icc]) hm.aestronglyMeasurable
    (ae_of_all _ fun x => norm_le_var_of hf hs x)

theorem iint_of_bdd {G : ℝ → ℝ} (hG : Measurable G) {B : ℝ} (hb : ∀ z, |G z| ≤ B) (a b : ℝ) :
    IntervalIntegrable G volume a b :=
  (Measure.integrableOn_of_bounded (μ := volume) (s := Set.uIcc a b) (M := B)
    (by rw [Set.uIcc]; simp [Real.volume_Icc]) hG.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)).intervalIntegrable

theorem sum_norm_sub_le_var {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ) (t h : ℝ) (hh : 0 ≤ h)
    (n : ℕ) : ∑ i ∈ Finset.range n, ‖f (t + (i + 1 : ℕ) * h) - f (t + i * h)‖ ≤
      (eVariationOn f Set.univ).toReal := by
  have hmono : Monotone fun i : ℕ => t + i * h := fun i j hij => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith
  have hle := eVariationOn.sum_le (f := f) (s := Set.univ) (n := n) hmono (fun _ => Set.mem_univ _)
  have hfin : ∑ i ∈ Finset.range n, edist (f (t + ((i + 1 : ℕ) : ℝ) * h)) (f (t + (i : ℝ) * h)) ≠ ⊤ :=
    ne_top_of_le_ne_top hf hle
  rw [← ENNReal.toReal_le_toReal hfin hf, ENNReal.toReal_sum (fun i _ => edist_ne_top _ _)] at hle
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hle
  rw [← dist_eq_norm, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

theorem integral_norm_sub_shift_le_of_nonneg {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ)
    (hm : Measurable f) {R : ℝ} (hs : ∀ z, f z ≠ 0 → |z| ≤ R) {h : ℝ} (hh : 0 ≤ h) :
    ∫ z, ‖f (z + h) - f z‖ ≤ h * (eVariationOn f Set.univ).toReal := by
  set V := (eVariationOn f Set.univ).toReal
  rcases hh.eq_or_lt with h0 | hpos
  · subst h0; simp
  set F : ℝ → ℝ := fun z => ‖f (z + h) - f z‖ with hF
  have hFm : Measurable F := ((hm.comp (measurable_id.add_const h)).sub hm).norm
  have hFb : ∀ z, F z ≤ 2 * V := fun z => by
    have h1 := norm_le_var_of hf hs (z + h)
    have h2 := norm_le_var_of hf hs z
    exact (norm_sub_le _ _).trans (by linarith)
  have hFn : ∀ z, 0 ≤ F z := fun z => norm_nonneg _
  have hFi' : ∀ d a b : ℝ, IntervalIntegrable (fun t => F (t + d)) volume a b := fun d a b =>
    (Measure.integrableOn_of_bounded (μ := volume) (s := Set.uIcc a b) (M := 2 * V)
      (by rw [Set.uIcc]; simp [Real.volume_Icc]) (hFm.comp (measurable_id.add_const d)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        show |F (z + d)| ≤ 2 * V
        rw [abs_of_nonneg (hFn _)]; exact hFb _)).intervalIntegrable
  have hFi : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => by
    simpa using hFi' 0 a b
  obtain ⟨M, hM⟩ := exists_nat_gt ((|R| + h + 1) / h)
  have hMh : |R| + h + 1 < M * h := by rwa [div_lt_iff₀ hpos] at hM
  have hsupp : ∀ z, z ∉ Set.Ioc (-(M * h)) (M * h) → F z = 0 := by
    intro z hz
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hz
    have hR := le_abs_self R
    have hR' := neg_abs_le R
    have h1 : f (z + h) = 0 := by
      by_contra hne
      have := abs_le.mp ((hs _ hne).trans (le_abs_self R))
      rcases hz with hz | hz <;> linarith [this.1, this.2]
    have h2 : f z = 0 := by
      by_contra hne
      have := abs_le.mp ((hs _ hne).trans (le_abs_self R))
      rcases hz with hz | hz <;> linarith [this.1, this.2]
    simp [hF, h1, h2]
  have hfull : ∫ z, F z = ∫ z in (-(M * h))..(M * h), F z := by
    rw [intervalIntegral.integral_of_le (by nlinarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hsupp z hz)]
  set a : ℕ → ℝ := fun i => -(M * h) + i * h with ha
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := F) (a := a)
    (n := 2 * M) (fun k _ => hFi _ _)
  have ha0 : a 0 = -(M * h) := by simp [ha]
  have ha2 : a (2 * M) = M * h := by simp only [ha]; push_cast; ring
  rw [ha0, ha2] at hsplit
  have hshift : ∀ k, ∫ x in a k..a (k + 1), F x = ∫ t in (0 : ℝ)..h, F (t + a k) := by
    intro k
    rw [intervalIntegral.integral_comp_add_right F (a k), zero_add]
    congr 1
    simp only [ha]; push_cast; ring
  simp only [hshift] at hsplit
  rw [← intervalIntegral.integral_finsetSum (fun k _ => hFi' (a k) 0 h)] at hsplit
  rw [hfull, ← hsplit]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) h, ∑ k ∈ Finset.range (2 * M), F (t + a k) ≤ V := by
    intro t _
    have := sum_norm_sub_le_var hf (t - M * h) h hpos.le (2 * M)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
    simp only [hF, ha]
    congr 3 <;> push_cast <;> ring
  calc ∫ t in (0 : ℝ)..h, ∑ k ∈ Finset.range (2 * M), F (t + a k)
      ≤ ∫ t in (0 : ℝ)..h, V :=
        intervalIntegral.integral_mono_on hpos.le
          (iint_of_bdd (Finset.measurable_sum _ fun k _ => hFm.comp (measurable_id.add_const _))
            (B := ∑ k ∈ Finset.range (2 * M), 2 * V) (fun t => by
              show |∑ k ∈ Finset.range (2 * M), F (t + a k)| ≤ _
              rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => hFn _)]
              exact Finset.sum_le_sum fun k _ => hFb _) 0 h)
          intervalIntegrable_const hpt
    _ = h * V := by simp

theorem integral_norm_sub_shift_le_of {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ)
    (hm : Measurable f) {R : ℝ} (hs : ∀ z, f z ≠ 0 → |z| ≤ R) (h : ℝ) :
    ∫ z, ‖f (z + h) - f z‖ ≤ |h| * (eVariationOn f Set.univ).toReal := by
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh]; exact integral_norm_sub_shift_le_of_nonneg hf hm hs hh
  · have := integral_norm_sub_shift_le_of_nonneg hf hm hs (neg_nonneg.mpr hh)
    rw [abs_of_nonpos hh]
    rw [← integral_add_right_eq_self (fun z => ‖f (z + h) - f z‖) (-h)] at *
    refine le_trans (le_of_eq ?_) this
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [norm_sub_rev]; congr 3; ring
end LocalFormula

namespace Window

theorem norm_le_var (W : Window) (x : ℝ) : ‖W.g x‖ ≤ (eVariationOn W.g Set.univ).toReal :=
  LocalFormula.norm_le_var_of W.bv W.supp x

theorem integrable (W : Window) : Integrable W.g := LocalFormula.integrable_of_bv W.bv W.meas W.supp

theorem bvNorm_nonneg (W : Window) : 0 ≤ W.bvNorm :=
  le_max_of_le_left (integral_nonneg fun _ => norm_nonneg _)

theorem var_le_bvNorm (W : Window) : (eVariationOn W.g Set.univ).toReal ≤ 2 * π * W.bvNorm := by
  have h := le_max_right (∫ z, ‖W.g z‖) ((eVariationOn W.g Set.univ).toReal / (2 * π))
  have hπ : 0 < 2 * π := by positivity
  rw [div_le_iff₀' hπ] at h
  exact h

theorem l1_le_bvNorm (W : Window) : ∫ z, ‖W.g z‖ ≤ W.bvNorm := le_max_left _ _

theorem integral_norm_sub_shift_le (W : Window) (h : ℝ) :
    ∫ z, ‖W.g (z + h) - W.g z‖ ≤ |h| * (eVariationOn W.g Set.univ).toReal :=
  LocalFormula.integral_norm_sub_shift_le_of W.bv W.meas W.supp h

theorem norm_cexp_check (z : ℝ) (y : ℂ) :
    ‖Complex.exp (2 * π * I * z * y)‖ = Real.exp (-(2 * π * z * y.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_cexp_check_le {z : ℝ} (hz : |z| ≤ 1 / 2) (y : ℂ) :
    ‖Complex.exp (2 * π * I * z * y)‖ ≤ Real.exp (π * |y.im|) := by
  rw [norm_cexp_check]
  apply Real.exp_le_exp.mpr
  have h1 : -(z * y.im) ≤ |z| * |y.im| := by
    rw [← abs_mul]; exact neg_le_abs _
  have h2 : |z| * |y.im| ≤ 1 / 2 * |y.im| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  nlinarith [Real.pi_pos]

theorem integrable_mul_cexp (W : Window) (y : ℂ) :
    Integrable fun z => W.g z * Complex.exp (2 * π * I * z * y) := by
  refine (W.integrable.norm.mul_const (Real.exp (π * |y.im|))).mono'
    (W.meas.aestronglyMeasurable.mul (by fun_prop : Continuous fun z : ℝ =>
      Complex.exp (2 * π * I * z * y)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  by_cases hz : W.g z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (norm_cexp_check_le (W.supp z hz) y) (norm_nonneg _)

theorem norm_check_le (W : Window) (y : ℂ) : ‖W.check y‖ ≤ W.bvNorm * Real.exp (π * |y.im|) := by
  unfold check
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ z, ‖W.g z * Complex.exp (2 * π * I * z * y)‖ ≤ ∫ z, ‖W.g z‖ * Real.exp (π * |y.im|) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (W.integrable.norm.mul_const _) (ae_of_all _ fun z => ?_)
        dsimp only
        rw [norm_mul]
        by_cases hz : W.g z = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (norm_cexp_check_le (W.supp z hz) y) (norm_nonneg _)
    _ = (∫ z, ‖W.g z‖) * Real.exp (π * |y.im|) := integral_mul_const _ _
    _ ≤ W.bvNorm * Real.exp (π * |y.im|) :=
        mul_le_mul_of_nonneg_right (l1_le_bvNorm W) (Real.exp_pos _).le

theorem integral_shift_mul_cexp (W : Window) (h : ℝ) (y : ℂ) :
    ∫ z, W.g (z + h) * Complex.exp (2 * π * I * z * y) =
      Complex.exp (2 * π * I * (-h) * y) * W.check y := by
  have := integral_add_right_eq_self (μ := volume)
    (fun z => W.g z * Complex.exp (2 * π * I * ((z - h : ℝ) : ℂ) * y)) h
  simp only [add_sub_cancel_right] at this
  rw [this, check, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem norm_check_le_div (W : Window) {y : ℂ} (hy : y.re ≠ 0) :
    ‖W.check y‖ ≤ Real.exp (π * |y.im|) * (eVariationOn W.g Set.univ).toReal / (2 * |y.re|) := by
  set a := y.re
  set b := y.im
  set V := (eVariationOn W.g Set.univ).toReal
  have ha : 0 < |a| := abs_pos.mpr hy
  set h : ℝ := if 0 ≤ b then -(1 / (2 * |a|)) else 1 / (2 * |a|) with hh
  have habs : |h| = 1 / (2 * |a|) := by
    rw [hh]; split_ifs <;> simp [abs_of_pos ha]
  have hhb : h * b ≤ 0 := by
    rw [hh]; split_ifs with hb
    · have : 0 ≤ 1 / (2 * |a|) := by positivity
      nlinarith
    · have : 0 ≤ 1 / (2 * |a|) := by positivity
      nlinarith
  have hha : h * a = 1 / 2 ∨ h * a = -(1 / 2) := by
    rw [hh]
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · rw [abs_of_neg hneg]
      split_ifs
      · left; field_simp
      · right; field_simp
    · rw [abs_of_pos hpos]
      split_ifs
      · right; field_simp
      · left; field_simp
  have he : Complex.exp (2 * π * I * (-h) * y) = -(Real.exp (2 * π * h * b) : ℂ) := by
    have hy' : y = (a : ℂ) + (b : ℂ) * I := (Complex.re_add_im y).symm
    have : 2 * π * I * ((-h : ℝ) : ℂ) * y =
        ((2 * π * h * b : ℝ) : ℂ) + ((-(2 * π * (h * a)) : ℝ) : ℂ) * I := by
      rw [hy']; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [show ((-h : ℝ) : ℂ) = -(h : ℂ) by push_cast; ring] at this
    rw [this, Complex.exp_add, ← Complex.ofReal_exp]
    have hexp : Complex.exp (((-(2 * π * (h * a)) : ℝ) : ℂ) * I) = -1 := by
      rcases hha with h1 | h1
      · rw [h1, show (-(2 * π * (1 / 2)) : ℝ) = -π by ring]
        push_cast
        rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      · rw [h1, show (-(2 * π * -(1 / 2)) : ℝ) = π by ring]
        exact Complex.exp_pi_mul_I
    rw [hexp]; ring
  have hint1 := W.integrable_mul_cexp y
  have hint2 : Integrable fun z => W.g (z + h) * Complex.exp (2 * π * I * z * y) := by
    have := (hint1.const_mul (Complex.exp (2 * π * I * (-h) * y))).comp_add_right h
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hid : ∫ z, (W.g z - W.g (z + h)) * Complex.exp (2 * π * I * z * y) =
      (1 + (Real.exp (2 * π * h * b) : ℂ)) * W.check y := by
    simp only [sub_mul]
    rw [integral_sub hint1 hint2, integral_shift_mul_cexp, he, check]
    ring
  have hbound : ‖∫ z, (W.g z - W.g (z + h)) * Complex.exp (2 * π * I * z * y)‖ ≤
      Real.exp (π * |b|) * (|h| * V) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ z, ‖(W.g z - W.g (z + h)) * Complex.exp (2 * π * I * z * y)‖
        ≤ ∫ z, Real.exp (π * |b|) * ‖W.g (z + h) - W.g z‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((LocalFormula.integrable_of_bv W.bv W.meas W.supp |>.comp_add_right h |>.sub W.integrable).norm.const_mul _)
            (ae_of_all _ fun z => ?_)
          dsimp only
          rw [norm_mul, norm_sub_rev, mul_comm]
          by_cases hz : W.g (z + h) - W.g z = 0
          · simp [hz]
          · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [norm_cexp_check]
            apply Real.exp_le_exp.mpr
            have hzb : -(z * b) ≤ |b| / 2 := by
              have hor : W.g (z + h) ≠ 0 ∨ W.g z ≠ 0 := by
                by_contra hc; push Not at hc; exact hz (by rw [hc.1, hc.2, sub_zero])
              have hh0 : 0 ≤ |h| := abs_nonneg h
              rcases le_or_gt 0 b with hb | hb
              · have hhn : h ≤ 0 := by
                  rw [hh, if_pos hb]
                  have : 0 ≤ 1 / (2 * |a|) := by positivity
                  linarith
                have hz' : -(1 / 2) ≤ z := by
                  rcases hor with h1 | h1
                  · have := abs_le.mp (W.supp _ h1); linarith
                  · have := abs_le.mp (W.supp _ h1); linarith
                rw [abs_of_nonneg hb]; nlinarith
              · have hhp : 0 ≤ h := by rw [hh, if_neg (not_le.mpr hb)]; positivity
                have hz' : z ≤ 1 / 2 := by
                  rcases hor with h1 | h1
                  · have := abs_le.mp (W.supp _ h1); linarith
                  · have := abs_le.mp (W.supp _ h1); linarith
                rw [abs_of_neg hb]; nlinarith
            nlinarith [Real.pi_pos]
      _ = Real.exp (π * |b|) * ∫ z, ‖W.g (z + h) - W.g z‖ := integral_const_mul _ _
      _ ≤ Real.exp (π * |b|) * (|h| * V) :=
          mul_le_mul_of_nonneg_left (W.integral_norm_sub_shift_le h) (Real.exp_pos _).le
  have hfac : ‖W.check y‖ ≤ ‖(1 + (Real.exp (2 * π * h * b) : ℂ)) * W.check y‖ := by
    rw [norm_mul]
    have : (1 : ℝ) ≤ ‖(1 + (Real.exp (2 * π * h * b) : ℂ))‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith [Real.exp_pos (2 * π * h * b)]
    nlinarith [norm_nonneg (W.check y)]
  rw [← hid] at hfac
  refine hfac.trans (hbound.trans (le_of_eq ?_))
  rw [habs]
  ring

theorem check_bound (W : Window) (y : ℂ) :
    ‖W.check y‖ * max 1 |y.re| ≤ π * W.bvNorm * Real.exp (π * |y.im|) := by
  have hBV := W.bvNorm_nonneg
  have hE := Real.exp_pos (π * |y.im|)
  rcases le_or_gt |y.re| 1 with h1 | h1
  · rw [max_eq_left h1, mul_one]
    refine (W.norm_check_le y).trans ?_
    have : W.bvNorm ≤ π * W.bvNorm := le_mul_of_one_le_left hBV (by linarith [Real.pi_gt_three])
    nlinarith
  · rw [max_eq_right h1.le]
    have hre : y.re ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith
    have hd := W.norm_check_le_div hre
    have hV := W.var_le_bvNorm
    have ha : 0 < |y.re| := by linarith
    rw [le_div_iff₀ (by positivity)] at hd
    nlinarith

theorem check_zero (W : Window) : W.check 0 = ∫ z, W.g z := by
  simp [check]
end Window
variable {ν : ℕ}

namespace LocalFormula

theorem integrable_g_mul_star (W W' : Window) (c : ℝ) :
    Integrable fun z => W.g z * star (W'.g (z - c)) := by
  refine (W.integrable.norm.mul_const (eVariationOn W'.g Set.univ).toReal).mono'
    (W.meas.aestronglyMeasurable.mul
      (continuous_star.measurable.comp (W'.meas.comp (measurable_id.sub_const c))).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (W'.norm_le_var _) (norm_nonneg _)

theorem phiW_sub_norm_le (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) (u u' : ℝ) :
    ‖phiW W ψ j k u - phiW W ψ j k u'‖ ≤
      ψ⁻¹ * ((eVariationOn (W j).g Set.univ).toReal * (|u - u'| / ψ * (eVariationOn (W k).g Set.univ).toReal)) := by
  set Vj := (eVariationOn (W j).g Set.univ).toReal
  set Vk := (eVariationOn (W k).g Set.univ).toReal
  unfold phiW
  rw [← mul_sub, ← integral_sub (integrable_g_mul_star _ _ _) (integrable_g_mul_star _ _ _), norm_mul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hψ]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hψ.le)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint : Integrable fun z => ‖(W k).g (z - u / ψ) - (W k).g (z - u' / ψ)‖ := by
    have := (((W k).integrable.comp_sub_right (u / ψ)).sub ((W k).integrable.comp_sub_right (u' / ψ))).norm
    exact this
  calc ∫ z, ‖(W j).g z * star ((W k).g (z - u / ψ)) - (W j).g z * star ((W k).g (z - u' / ψ))‖
      ≤ ∫ z, Vj * ‖(W k).g (z - u / ψ) - (W k).g (z - u' / ψ)‖ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hint.const_mul _)
          (ae_of_all _ fun z => ?_)
        dsimp only
        rw [← mul_sub, norm_mul, ← star_sub, norm_star]
        exact mul_le_mul_of_nonneg_right ((W j).norm_le_var z) (norm_nonneg _)
    _ = Vj * ∫ z, ‖(W k).g (z - u / ψ) - (W k).g (z - u' / ψ)‖ := integral_const_mul _ _
    _ ≤ Vj * (|u - u'| / ψ * Vk) := by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h := (W k).integral_norm_sub_shift_le ((u' - u) / ψ)
        rw [← integral_sub_right_eq_self (fun z => ‖(W k).g (z + (u' - u) / ψ) - (W k).g z‖) (u' / ψ)] at h
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
        · refine integral_congr_ae (ae_of_all _ fun z => ?_)
          dsimp only
          congr 3; ring
        · rw [abs_div, abs_of_pos hψ, abs_sub_comm]
end LocalFormula

theorem phiW_continuous (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) :
    Continuous (phiW W ψ j k) := by
  set Vj := (eVariationOn (W j).g Set.univ).toReal
  set Vk := (eVariationOn (W k).g Set.univ).toReal
  have hK : 0 ≤ ψ⁻¹ * Vj * (Vk / ψ) := by
    have := (inv_nonneg.mpr hψ.le)
    positivity
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (ψ⁻¹ * Vj * (Vk / ψ))) fun u u' => ?_).continuous
  rw [Real.coe_toNNReal _ hK, dist_eq_norm, Real.dist_eq]
  refine (LocalFormula.phiW_sub_norm_le W hψ j k u u').trans (le_of_eq ?_)
  ring

theorem phiW_eq_zero (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) {u : ℝ} (hu : ψ < |u|) :
    phiW W ψ j k u = 0 := by
  unfold phiW
  have h0 : (fun z => (W j).g z * star ((W k).g (z - u / ψ))) = fun _ => 0 := by
    funext z
    by_cases h1 : (W j).g z = 0
    · simp [h1]
    by_cases h2 : (W k).g (z - u / ψ) = 0
    · simp [h2]
    exfalso
    have a1 := abs_le.mp ((W j).supp z h1)
    have a2 := abs_le.mp ((W k).supp _ h2)
    have : |u / ψ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos hψ, div_le_one hψ] at this
    linarith
  rw [h0, integral_zero, mul_zero]

theorem phiW_neg (W : Fin ν → Window) (ψ : ℝ) (j k : Fin ν) (u : ℝ) :
    phiW W ψ j k (-u) = star (phiW W ψ k j u) := by
  unfold phiW
  simp only [star_mul', Complex.star_def]
  rw [← integral_conj, map_inv₀, Complex.conj_ofReal]
  congr 1
  rw [← integral_add_right_eq_self
    (fun z => (starRingEnd ℂ) ((W k).g z * (starRingEnd ℂ) ((W j).g (z - u / ψ)))) (u / ψ)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [map_mul, add_sub_cancel_right, Complex.conj_conj]
  rw [mul_comm, neg_div, sub_neg_eq_add]

theorem phiW_norm_le (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) (u : ℝ) :
    ‖phiW W ψ j k u‖ ≤ 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm := by
  unfold phiW
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hψ]
  have h1 : ‖∫ z, (W j).g z * star ((W k).g (z - u / ψ))‖ ≤
      (∫ z, ‖(W j).g z‖) * (eVariationOn (W k).g Set.univ).toReal := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((W j).integrable.norm.mul_const _) (ae_of_all _ fun z => ?_)
    dsimp only
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left ((W k).norm_le_var _) (norm_nonneg _)
  have h2 := (W j).l1_le_bvNorm
  have h3 := (W k).var_le_bvNorm
  have h4 : 0 ≤ ∫ z, ‖(W j).g z‖ := integral_nonneg fun _ => norm_nonneg _
  have h5 : 0 ≤ (eVariationOn (W k).g Set.univ).toReal := ENNReal.toReal_nonneg
  have h6 := (W j).bvNorm_nonneg
  have hψi : 0 < ψ⁻¹ := inv_pos.mpr hψ
  calc ψ⁻¹ * ‖∫ z, (W j).g z * star ((W k).g (z - u / ψ))‖
      ≤ ψ⁻¹ * ((∫ z, ‖(W j).g z‖) * (eVariationOn (W k).g Set.univ).toReal) :=
        mul_le_mul_of_nonneg_left h1 hψi.le
    _ ≤ ψ⁻¹ * ((W j).bvNorm * (2 * π * (W k).bvNorm)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 h5 h6) hψi.le
    _ = 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm := by ring

theorem phiW_fourier (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) (w : ℂ) :
    ∫ u, phiW W ψ j k u * Complex.exp (2 * π * I * u * w) =
      (W j).check (ψ * w) * star ((W k).check (ψ * star w)) := by
  set gj := (W j).g
  set gk := (W k).g
  set Vk := (eVariationOn gk Set.univ).toReal
  set F : ℝ → ℝ → ℂ := fun u z => gj z * star (gk (z - u / ψ)) * Complex.exp (2 * π * I * u * w) with hF
  set B := Real.exp (2 * π * ψ * |w.im|)
  have hbnd : ∀ u z, ‖F u z‖ ≤ (B * Set.indicator (Set.Icc (-ψ) ψ) (fun _ => (1 : ℝ)) u) * (Vk * ‖gj z‖) := by
    intro u z
    by_cases h1 : gj z = 0
    · simp [hF, h1]
    by_cases h2 : gk (z - u / ψ) = 0
    · simp only [hF, h2, star_zero, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
        (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
    have a1 := abs_le.mp ((W j).supp z h1)
    have a2 := abs_le.mp ((W k).supp _ h2)
    have hu : u ∈ Set.Icc (-ψ) ψ := by
      have : |u / ψ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_div, abs_of_pos hψ, div_le_one hψ] at this
      exact abs_le.mp this
    rw [Set.indicator_of_mem hu, mul_one]
    simp only [hF, norm_mul, norm_star]
    have he : ‖Complex.exp (2 * π * I * u * w)‖ ≤ B := by
      rw [Window.norm_cexp_check]
      apply Real.exp_le_exp.mpr
      have : -(u * w.im) ≤ ψ * |w.im| := by
        have := abs_le.mpr ⟨hu.1, hu.2⟩
        calc -(u * w.im) ≤ |u * w.im| := neg_le_abs _
          _ = |u| * |w.im| := abs_mul _ _
          _ ≤ ψ * |w.im| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
      nlinarith [Real.pi_pos]
    have hk := (W k).norm_le_var (z - u / ψ)
    calc ‖gj z‖ * ‖gk (z - u / ψ)‖ * ‖Complex.exp (2 * π * I * u * w)‖ ≤ ‖gj z‖ * Vk * B := by
          gcongr
      _ = B * (Vk * ‖gj z‖) := by ring
  have hmeasF : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun p : ℝ × ℝ => gj p.2 := (W j).meas.comp measurable_snd
    have h2 : Measurable fun p : ℝ × ℝ => star (gk (p.2 - p.1 / ψ)) :=
      continuous_star.measurable.comp ((W k).meas.comp (measurable_snd.sub (measurable_fst.div_const ψ)))
    have h3 : Measurable fun p : ℝ × ℝ => Complex.exp (2 * π * I * p.1 * w) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (2 * π * I * p.1 * w)).measurable
    exact (h1.mul h2).mul h3
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hI1 : Integrable (fun u : ℝ => B * Set.indicator (Set.Icc (-ψ) ψ) (fun _ => (1 : ℝ)) u) :=
      ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))).const_mul B
    have hI2 : Integrable (fun z : ℝ => Vk * ‖gj z‖) := (W j).integrable.norm.const_mul Vk
    refine (hI1.mul_prod hI2).mono' hmeasF.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    exact hbnd p.1 p.2
  have hL : ∫ u, phiW W ψ j k u * Complex.exp (2 * π * I * u * w) = (ψ⁻¹ : ℂ) * ∫ u, ∫ z, F u z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [phiW, hF]
    rw [mul_assoc, ← integral_mul_const]
  rw [hL, integral_integral_swap hFint]
  set C : ℂ := ∫ t, star (gk t) * Complex.exp (2 * π * I * t * (-(ψ * w))) with hC
  have hinner : ∀ z, ∫ u, F u z = gj z * ((ψ : ℂ) * (Complex.exp (2 * π * I * z * (ψ * w)) * C)) := by
    intro z
    simp only [hF, mul_assoc (gj z)]
    rw [integral_const_mul]
    congr 1
    have h1 := Measure.integral_comp_mul_left
      (fun u : ℝ => star (gk (z - u / ψ)) * Complex.exp (2 * π * I * u * w)) ψ
    rw [abs_inv, abs_of_pos hψ] at h1
    have h1' : ∫ u, star (gk (z - u / ψ)) * Complex.exp (2 * π * I * u * w) =
        (ψ : ℂ) * ∫ v, star (gk (z - ψ * v / ψ)) * Complex.exp (2 * π * I * ((ψ * v : ℝ) : ℂ) * w) := by
      rw [h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hψ.ne',
        Complex.ofReal_one, one_mul]
    rw [h1']
    congr 1
    have h2 := integral_sub_left_eq_self
      (fun t : ℝ => star (gk t) * Complex.exp (2 * π * I * ((ψ * (z - t) : ℝ) : ℂ) * w)) volume z
    simp only [sub_sub_cancel] at h2
    have e1 : ∀ v : ℝ, star (gk (z - ψ * v / ψ)) * Complex.exp (2 * π * I * ((ψ * v : ℝ) : ℂ) * w) =
        star (gk (z - v)) * Complex.exp (2 * π * I * ((ψ * v : ℝ) : ℂ) * w) := by
      intro v; rw [mul_div_cancel_left₀ v hψ.ne']
    simp_rw [e1]
    rw [h2, hC, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [hinner]
  have e2 : ∀ z : ℝ, gj z * ((ψ : ℂ) * (Complex.exp (2 * π * I * z * (ψ * w)) * C)) =
      (ψ : ℂ) * C * (gj z * Complex.exp (2 * π * I * z * (ψ * w))) := fun z => by ring
  simp_rw [e2]
  rw [integral_const_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hψ.ne'), one_mul,
    mul_comm, Window.check]
  congr 1
  rw [hC, Window.check, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [map_mul, Complex.star_def, ← Complex.exp_conj, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_conj]
  congr 2
  ring
end RiemannResearch.Analysis.Xu
end
