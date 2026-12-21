/-
SPDX-License-Identifier: Apache-2.0
Adapted on 2026-12-21 from the local formula development by Kristian Muri
Knausgård, preserved by Yi Liu and ajp88. See XuWindowSources.md for the
pinned source, its notices and the scope of the port. Extracted source,
relocated imports and namespaces, and adapted proofs to the local Lean version.
-/
import RiemannResearch.Analysis.XuWindowFourier
import RiemannResearch.Analysis.XuContinuousFormula
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.Main
import RiemannResearch.RH.WeilExplicitFormula.Poisson.PaperFT
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic

/-! # Prime sum identity at a zero with both pole terms -/

open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder FourierTransform
noncomputable section

namespace RiemannResearch.Analysis.Xu

namespace LocalFormula

open Matrix in
theorem dotProduct_vecMulVec_mulVec {ι : Type*} [Fintype ι] (x v : ι → ℂ) :
    star v ⬝ᵥ (Matrix.vecMulVec x (star x) *ᵥ v) = ((‖star x ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.vecMulVec_mulVec]
  have h1 : star v ⬝ᵥ (MulOpposite.op (star x ⬝ᵥ v) • x) = (star v ⬝ᵥ x) * (star x ⬝ᵥ v) := by
    simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      Finset.sum_mul, mul_assoc]
  have h2 : star v ⬝ᵥ x = star (star x ⬝ᵥ v) := by
    rw [Matrix.star_dotProduct]
  rw [h1, h2, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem summable_mult_div_shift (γ₀ : ℝ) :
    Summable fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) / (1 + ((z : ℂ).im - γ₀) ^ 2) := by
  have hs : Summable fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) / (1 + Complex.normSq (Zeta23.gammaOf (z : ℂ))) :=
    Zeta23.WeilEF.zero_sum_inv_sq Zeta23.zetaSeam
  refine (hs.mul_left ((5 / 2) * (1 + γ₀ ^ 2))).of_nonneg_of_le (fun z => by positivity) fun z => ?_
  have hz : Zeta23.IsNontrivialZero (z : ℂ) := z.2
  obtain ⟨-, hre0, hre1⟩ := hz
  set γ := (z : ℂ).im
  have hn : Complex.normSq (Zeta23.gammaOf (z : ℂ)) ≤ γ ^ 2 + 1 / 4 := by
    rw [Complex.normSq_apply, Zeta23.WeilEF.gammaOf_re, Zeta23.WeilEF.gammaOf_im]
    nlinarith
  have hpeetre : 1 + γ ^ 2 ≤ 2 * (1 + γ₀ ^ 2) * (1 + (γ - γ₀) ^ 2) := by
    nlinarith [sq_nonneg (γ₀ * (γ - γ₀) - 1), sq_nonneg (γ - 2 * γ₀), sq_nonneg γ₀, sq_nonneg (γ - γ₀)]
  have hm : (0 : ℝ) ≤ Zeta23.zeroMult (z : ℂ) := Nat.cast_nonneg _
  have h1 : 0 < 1 + (γ - γ₀) ^ 2 := by positivity
  have h2 : 0 < 1 + Complex.normSq (Zeta23.gammaOf (z : ℂ)) := by
    have := Complex.normSq_nonneg (Zeta23.gammaOf (z : ℂ)); linarith
  rw [mul_div_assoc', div_le_div_iff₀ h1 h2]
  have : 1 + Complex.normSq (Zeta23.gammaOf (z : ℂ)) ≤ 5 / 2 * (1 + γ₀ ^ 2) * (1 + (γ - γ₀) ^ 2) := by
    nlinarith
  nlinarith

theorem inv_max_sq_le {c : ℝ} (hc : 0 < c) (d : ℝ) :
    1 / max 1 |c * d| ^ 2 ≤ 2 * max 1 (1 / c ^ 2) / (1 + d ^ 2) := by
  have hM : 1 ≤ max 1 |c * d| := le_max_left _ _
  have hM2 : 0 < max 1 |c * d| ^ 2 := by positivity
  rw [div_le_div_iff₀ hM2 (by positivity), one_mul]
  rcases le_total (d ^ 2) 1 with hd | hd
  · have : 1 + d ^ 2 ≤ 2 := by linarith
    have h1 : 1 ≤ max 1 |c * d| ^ 2 := one_le_pow₀ hM
    have h2 : 1 ≤ max 1 (1 / c ^ 2) := le_max_left _ _
    nlinarith
  · have hcd : |c * d| ^ 2 ≤ max 1 |c * d| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    rw [sq_abs, mul_pow] at hcd
    have h2 : 1 / c ^ 2 ≤ max 1 (1 / c ^ 2) := le_max_right _ _
    have hc2 : 0 < c ^ 2 := by positivity
    have : 1 + d ^ 2 ≤ 2 * d ^ 2 := by linarith
    calc 1 + d ^ 2 ≤ 2 * d ^ 2 := this
      _ = 2 * (1 / c ^ 2) * (c ^ 2 * d ^ 2) := by field_simp
      _ ≤ 2 * max 1 (1 / c ^ 2) * max 1 |c * d| ^ 2 := by gcongr

theorem check_real_bound (W : Window) (y : ℝ) : ‖W.check y‖ * max 1 |y| ≤ π * W.bvNorm := by
  have := W.check_bound y
  simpa using this
variable {ν : ℕ}

theorem norm_Mterm_le (W : Fin ν → Window) (ψ T : ℝ) (ρ : ℂ) (j k : Fin ν)
    (z : Zeta23.zetaZeroConfig.carrier) :
    ‖Mterm W ψ T ρ j k z‖ ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (π * (W j).bvNorm) * (π * (W k).bvNorm) /
      max 1 |ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π)| ^ 2 := by
  set y := ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π)
  have hM : 0 < max 1 |y| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hj := check_real_bound (W j) y
  have hk := check_real_bound (W k) y
  unfold Mterm
  rw [norm_mul, norm_mul, norm_star, Complex.norm_natCast]
  rw [← le_div_iff₀ hM] at hj hk
  have h0j : 0 ≤ π * (W j).bvNorm / max 1 |y| := by have := (W j).bvNorm_nonneg; positivity
  calc (Zeta23.zeroMult (z : ℂ) : ℝ) * (‖(W j).check (y : ℂ)‖ * ‖(W k).check (y : ℂ)‖)
      ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * ((π * (W j).bvNorm / max 1 |y|) * (π * (W k).bvNorm / max 1 |y|)) := by
        gcongr
    _ = _ := by field_simp

theorem summable_norm_Mterm (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) {T : ℝ} (hT : 1 < T) (ρ : ℂ)
    (j k : Fin ν) : Summable fun z => ‖Mterm W ψ T ρ j k z‖ := by
  set c := ψ * Real.log T / (2 * π)
  have hc : 0 < c := div_pos (mul_pos hψ (Real.log_pos hT)) (by positivity)
  have hs := (summable_mult_div_shift ρ.im).mul_left
    ((π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / c ^ 2)))
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => (norm_Mterm_le W ψ T ρ j k z).trans ?_
  have hy : ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π) = c * ((z : ℂ).im - ρ.im) := by
    simp only [c]; ring
  rw [hy]
  have h := inv_max_sq_le hc ((z : ℂ).im - ρ.im)
  have hA : 0 ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  have hm : (0 : ℝ) ≤ Zeta23.zeroMult (z : ℂ) := Nat.cast_nonneg _
  calc (Zeta23.zeroMult (z : ℂ) : ℝ) * (π * (W j).bvNorm) * (π * (W k).bvNorm) /
        max 1 |c * ((z : ℂ).im - ρ.im)| ^ 2
      = (Zeta23.zeroMult (z : ℂ) : ℝ) * ((π * (W j).bvNorm) * (π * (W k).bvNorm)) *
          (1 / max 1 |c * ((z : ℂ).im - ρ.im)| ^ 2) := by ring
    _ ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * ((π * (W j).bvNorm) * (π * (W k).bvNorm)) *
          (2 * max 1 (1 / c ^ 2) / (1 + ((z : ℂ).im - ρ.im) ^ 2)) := by gcongr
    _ = _ := by ring

open Matrix in
theorem matrix_ineq_i_aux (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) {T : ℝ} (hT : 1 < T)
    (ρ : Zeta23.zetaZeroConfig.carrier) :
    (∀ j k, Summable fun z => ‖Mterm W ψ T ρ j k z‖) ∧
      (Mfull W ψ T ρ - ((Zeta23.zeroMult ρ : ℕ) : ℂ) • ccStar W).PosSemidef := by
  refine ⟨fun j k => summable_norm_Mterm W hψ hT ρ j k, ?_⟩
  set a : Zeta23.zetaZeroConfig.carrier → Fin ν → ℂ := fun z j =>
    (W j).check ((ψ * ((z : ℂ).im - (ρ : ℂ).im) * Real.log T / (2 * π) : ℝ) : ℂ) with ha
  have hterm : ∀ z j k, Mterm W ψ T ρ j k z = (Zeta23.zeroMult (z : ℂ) : ℂ) * (a z j * star (a z k)) :=
    fun z j k => rfl
  have hsum : ∀ j k, Summable fun z => Mterm W ψ T ρ j k z := fun j k =>
    (summable_norm_Mterm W hψ hT ρ j k).of_norm
  have haρ : a ρ = cvec W := by
    funext j
    simp only [ha, sub_self, mul_zero, zero_mul, zero_div, Complex.ofReal_zero, Window.check_zero, cvec]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.sub ?_ ?_
    · ext j k
      simp only [Matrix.conjTranspose_apply, Mfull, Matrix.of_apply]
      rw [tsum_star]
      refine tsum_congr fun z => ?_
      rw [hterm, hterm, star_mul', star_mul', star_star, star_natCast]
      ring
    · exact (Matrix.posSemidef_vecMulVec_self_star (cvec W)).isHermitian.smul (by simp [IsSelfAdjoint])
  ·
    set S : Zeta23.zetaZeroConfig.carrier → ℂ := fun z => ∑ j, star (x j) * a z j
    set f : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖S z‖ ^ 2
    have hfz : ∀ z, ∑ j, ∑ k, star (x j) * x k * Mterm W ψ T ρ j k z = (f z : ℂ) := by
      intro z
      have e : (f z : ℂ) = (Zeta23.zeroMult (z : ℂ) : ℂ) * (S z * star (S z)) := by
        simp only [f]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      rw [e]
      simp only [hterm, S, star_sum, star_mul', star_star]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hf0 : ∀ z, 0 ≤ f z := fun z => by positivity
    have hfs : Summable f := by
      have : Summable fun z => ∑ j, ∑ k, star (x j) * x k * Mterm W ψ T ρ j k z :=
        summable_sum fun j _ => summable_sum fun k _ => (hsum j k).mul_left _
      exact (Complex.summable_ofReal.mp (this.congr hfz))
    have hq : star x ⬝ᵥ (Mfull W ψ T ρ *ᵥ x) = ((∑' z, f z : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum, ← tsum_congr hfz,
        Summable.tsum_finsetSum fun j _ => summable_sum fun k _ => (hsum j k).mul_left _]
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Summable.tsum_finsetSum fun k _ => (hsum j k).mul_left _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tsum_mul_left]
      simp only [Mfull, Matrix.of_apply]
      ring
    have hρ : star x ⬝ᵥ ((((Zeta23.zeroMult ρ : ℕ) : ℂ) • ccStar W) *ᵥ x) = ((f ρ : ℝ) : ℂ) := by
      rw [smul_mulVec, dotProduct_smul, ccStar, LocalFormula.dotProduct_vecMulVec_mulVec]
      simp only [f, S, haρ, smul_eq_mul]
      have : ‖star (cvec W) ⬝ᵥ x‖ = ‖∑ j, star (x j) * cvec W j‖ := by
        rw [← norm_star, Matrix.star_dotProduct, star_star, dotProduct]
        rfl
      rw [this]
      push_cast; ring
    rw [sub_mulVec, dotProduct_sub, hq, hρ, ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg]
    exact hfs.le_tsum ρ fun z _ => hf0 z

def kwin (W : Fin ν → Window) (ψ T : ℝ) (j k : Fin ν) (γ : ℝ) (x : ℝ) : ℂ :=
  ((Real.log T)⁻¹ : ℂ) * Complex.exp (-(I * γ * x)) * phiW W ψ j k (x / Real.log T)
variable (W : Fin ν → Window) {ψ T : ℝ} (j k : Fin ν) (γ : ℝ)

theorem kwin_continuous (hψ : 0 < ψ) : Continuous (kwin W ψ T j k γ) := by
  unfold kwin
  exact (by fun_prop : Continuous fun x : ℝ => ((Real.log T)⁻¹ : ℂ) * Complex.exp (-(I * γ * x))).mul
    ((phiW_continuous W hψ j k).comp (continuous_id.div_const _))

theorem kwin_eq_zero (hψ : 0 < ψ) (hT : 1 < T) {x : ℝ} (hx : ψ * Real.log T < |x|) :
    kwin W ψ T j k γ x = 0 := by
  have hL := Real.log_pos hT
  unfold kwin
  rw [phiW_eq_zero W hψ j k, mul_zero]
  rw [abs_div, abs_of_pos hL, lt_div_iff₀ hL]
  exact hx

theorem kwin_hasCompactSupport (hψ : 0 < ψ) (hT : 1 < T) : HasCompactSupport (kwin W ψ T j k γ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(ψ * Real.log T)) (b := ψ * Real.log T)) fun x hx => ?_
  apply kwin_eq_zero W j k γ hψ hT
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · rw [abs_of_neg (by have := mul_pos hψ (Real.log_pos hT); linarith)]; linarith
  · rw [abs_of_pos (by have := mul_pos hψ (Real.log_pos hT); linarith)]; exact h

theorem paperFT_kwin (hψ : 0 < ψ) (hT : 1 < T) (z : ℂ) :
    Zeta23.paperFT (kwin W ψ T j k γ) z =
      (W j).check (ψ * ((z - γ) * Real.log T / (2 * π))) *
        star ((W k).check (ψ * star ((z - γ) * Real.log T / (2 * π)))) := by
  have hL := Real.log_pos hT
  rw [← phiW_fourier W hψ j k]
  unfold Zeta23.paperFT kwin
  have h := Measure.integral_comp_mul_left (fun x : ℝ => ((Real.log T)⁻¹ : ℂ) *
    Complex.exp (-(I * γ * x)) * phiW W ψ j k (x / Real.log T) * Complex.exp (I * z * x)) (Real.log T)
  rw [abs_inv, abs_of_pos hL] at h
  have h' : ∫ x : ℝ, ((Real.log T)⁻¹ : ℂ) * Complex.exp (-(I * γ * x)) * phiW W ψ j k (x / Real.log T) *
      Complex.exp (I * z * x) = (Real.log T : ℂ) * ∫ u : ℝ, ((Real.log T)⁻¹ : ℂ) *
        Complex.exp (-(I * γ * ((Real.log T * u : ℝ) : ℂ))) * phiW W ψ j k (Real.log T * u / Real.log T) *
          Complex.exp (I * z * ((Real.log T * u : ℝ) : ℂ)) := by
    rw [h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hL.ne',
      Complex.ofReal_one, one_mul]
  rw [h', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [mul_div_cancel_left₀ u hL.ne']
  have hLc : (Real.log T : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hinv : (Real.log T : ℂ) * ((Real.log T : ℂ))⁻¹ = 1 := mul_inv_cancel₀ hLc
  calc (Real.log T : ℂ) * (((Real.log T : ℂ))⁻¹ * Complex.exp (-(I * γ * ((Real.log T * u : ℝ) : ℂ))) *
        phiW W ψ j k u * Complex.exp (I * z * ((Real.log T * u : ℝ) : ℂ)))
      = ((Real.log T : ℂ) * ((Real.log T : ℂ))⁻¹) * (phiW W ψ j k u *
          (Complex.exp (-(I * γ * ((Real.log T * u : ℝ) : ℂ))) * Complex.exp (I * z * ((Real.log T * u : ℝ) : ℂ)))) := by
        ring
    _ = phiW W ψ j k u * Complex.exp (2 * π * I * u * ((z - γ) * Real.log T / (2 * π))) := by
        rw [hinv, one_mul, ← Complex.exp_add]
        congr 2
        push_cast
        field_simp
        ring

theorem paperFT_kwin_real (hψ : 0 < ψ) (hT : 1 < T) (r : ℝ) :
    Zeta23.paperFT (kwin W ψ T j k γ) r =
      (W j).check ((ψ * (r - γ) * Real.log T / (2 * π) : ℝ) : ℂ) *
        star ((W k).check ((ψ * (r - γ) * Real.log T / (2 * π) : ℝ) : ℂ)) := by
  rw [paperFT_kwin W j k γ hψ hT]
  have e : (ψ : ℂ) * (((r : ℂ) - γ) * Real.log T / (2 * π)) = ((ψ * (r - γ) * Real.log T / (2 * π) : ℝ) : ℂ) := by
    push_cast; ring
  have e' : (ψ : ℂ) * star (((r : ℂ) - γ) * Real.log T / (2 * π)) =
      ((ψ * (r - γ) * Real.log T / (2 * π) : ℝ) : ℂ) := by
    have h0 : ((r : ℂ) - γ) * (Real.log T : ℂ) / (2 * π) = (((r - γ) * Real.log T / (2 * π) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h0, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [e, e']

theorem norm_paperFT_kwin_real_le (hψ : 0 < ψ) (hT : 1 < T) (r : ℝ) :
    ‖Zeta23.paperFT (kwin W ψ T j k γ) r‖ ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) /
      max 1 |ψ * (r - γ) * Real.log T / (2 * π)| ^ 2 := by
  set y := ψ * (r - γ) * Real.log T / (2 * π)
  rw [paperFT_kwin_real W j k γ hψ hT, norm_mul, norm_star]
  have hM : 0 < max 1 |y| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hj := check_real_bound (W j) y
  have hk := check_real_bound (W k) y
  rw [← le_div_iff₀ hM] at hj hk
  have h0j : 0 ≤ π * (W j).bvNorm / max 1 |y| := by have := (W j).bvNorm_nonneg; positivity
  calc ‖(W j).check (y : ℂ)‖ * ‖(W k).check (y : ℂ)‖ ≤ (π * (W j).bvNorm / max 1 |y|) *
        (π * (W k).bvNorm / max 1 |y|) := mul_le_mul hj hk (norm_nonneg _) h0j
    _ = _ := by field_simp

theorem norm_paperFT_kwin_real_le' (hψ : 0 < ψ) (hT : 1 < T) (r : ℝ) :
    ‖Zeta23.paperFT (kwin W ψ T j k γ) r‖ ≤
      (π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / (ψ * Real.log T / (2 * π)) ^ 2)) /
        (1 + (r - γ) ^ 2) := by
  set c := ψ * Real.log T / (2 * π)
  have hc : 0 < c := div_pos (mul_pos hψ (Real.log_pos hT)) (by positivity)
  refine (norm_paperFT_kwin_real_le W j k γ hψ hT r).trans ?_
  have hy : ψ * (r - γ) * Real.log T / (2 * π) = c * (r - γ) := by simp only [c]; ring
  rw [hy]
  have h := inv_max_sq_le hc (r - γ)
  have hA : 0 ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  calc (π * (W j).bvNorm) * (π * (W k).bvNorm) / max 1 |c * (r - γ)| ^ 2
      = (π * (W j).bvNorm) * (π * (W k).bvNorm) * (1 / max 1 |c * (r - γ)| ^ 2) := by ring
    _ ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / c ^ 2) / (1 + (r - γ) ^ 2)) := by gcongr
    _ = _ := by ring

theorem Mterm_eq_paperFT (hψ : 0 < ψ) (hT : 1 < T) (ρ : ℂ) (z : Zeta23.zetaZeroConfig.carrier) :
    Mterm W ψ T ρ j k z = (Zeta23.zeroMult (z : ℂ) : ℂ) * Zeta23.paperFT (kwin W ψ T j k ρ.im) ((z : ℂ).im : ℝ) := by
  rw [paperFT_kwin_real W j k ρ.im hψ hT]
  rfl

theorem Mfull_eq_literatureRHS (hRH : RiemannHypothesis) (hψ : 0 < ψ) (hT : 1 < T) (ρ : ℂ) :
    Mfull W ψ T ρ j k = Zeta23.EF.literatureRHS (kwin W ψ T j k ρ.im) := by
  have h := EF_cont hRH (kwin_continuous W j k ρ.im hψ) (kwin_hasCompactSupport W j k ρ.im hψ hT)
    (norm_paperFT_kwin_real_le' W j k ρ.im hψ hT)
  rw [← h.tsum_eq]
  simp only [Mfull, Matrix.of_apply]
  exact tsum_congr fun z => Mterm_eq_paperFT W j k hψ hT ρ z

theorem on_line_power {ρ : ℂ} (hr : ρ.re = 1/2) {n : ℕ} (hn : 0 < n) :
    (n : ℂ)^(-ρ) = ((Real.sqrt n)⁻¹ : ℝ) * Complex.exp (-I*ρ.im*(Real.log n : ℝ)) := by
  have hnℝ : (0 : ℝ) < n := by exact_mod_cast hn
  have hnℂ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : -ρ = ((-(1/2 : ℝ) : ℝ) : ℂ) + (-I*(ρ.im : ℂ)) := by
    rw [← ρ.re_add_im, hr]
    simp
    ring
  rw [h, Complex.cpow_add _ _ hnℂ]
  have hpow : (n : ℂ)^((-(1/2 : ℝ) : ℝ) : ℂ) = ((Real.sqrt n)⁻¹ : ℝ) := by
    change ((n : ℝ) : ℂ)^_ = _
    rw [← Complex.ofReal_cpow hnℝ.le, Real.rpow_neg hnℝ.le, ← Real.sqrt_eq_rpow]
  rw [hpow, Complex.cpow_def_of_ne_zero hnℂ, ← Complex.natCast_log]
  congr 2
  ring

theorem lt_un_of_not_mem {T x : ℝ} (hT : 1 < T) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ∉ Finset.Icc 1 ⌊T ^ x⌋₊) :
    x < un T n := by
  have hT0 : 0 < T := by linarith
  have h2 : ⌊T ^ x⌋₊ < n := by
    by_contra h
    exact hn (Finset.mem_Icc.mpr ⟨hn1, not_lt.mp h⟩)
  have hlt : T ^ x < n := (Nat.floor_lt (Real.rpow_nonneg hT0.le x)).mp h2
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hT0 x) hlt
  rw [Real.log_rpow hT0] at hlog
  unfold un
  rw [lt_div_iff₀ (Real.log_pos hT)]
  exact hlog

theorem prime_sum_kwin (hψ : 0 < ψ) (hT : 1 < T) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (kwin W ψ T j k ρ.im (Real.log n) + kwin W ψ T j k ρ.im (-Real.log n)) =
      Jwin W ψ T j k ρ + star (Jwin W ψ T k j ρ) := by
  have hL := Real.log_pos hT
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊T ^ ψ⌋₊)]
  · unfold Jwin
    rw [star_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
    have hpow := on_line_power hρ hn1
    have hφ := phiW_neg W ψ j k (Real.log n / Real.log T)
    rw [mul_add]
    congr 1
    · simp only [kwin, un]
      rw [hpow]
      push_cast
      ring
    · simp only [kwin, un]
      rw [neg_div, hφ, hpow]
      simp only [star_mul', Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_neg,
        Complex.conj_I]
      push_cast
      have e : ∀ a x : ℂ, -(I * a * -x) = - -I * a * x := fun a x => by ring
      simp only [e]
      ring
  · intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have hlt := lt_un_of_not_mem hT hpos hn
      unfold un at hlt
      rw [lt_div_iff₀ hL] at hlt
      have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hpos)
      rw [kwin_eq_zero W j k ρ.im hψ hT (by rw [abs_of_nonneg hlog]; linarith),
        kwin_eq_zero W j k ρ.im hψ hT (by rw [abs_neg, abs_of_nonneg hlog]; linarith)]
      simp

theorem integrable_paperFT_kwin (hψ : 0 < ψ) (hT : 1 < T) :
    Integrable fun r : ℝ => Zeta23.paperFT (kwin W ψ T j k γ) r := by
  refine ((integrable_inv_one_add_sq.comp_sub_right γ).const_mul
    ((π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / (ψ * Real.log T / (2 * π)) ^ 2)))).mono'
    ((continuous_paperFT (kwin_continuous W j k γ hψ) (kwin_hasCompactSupport W j k γ hψ hT)).comp
      Complex.continuous_ofReal).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  refine (norm_paperFT_kwin_real_le' W j k γ hψ hT r).trans (le_of_eq ?_)
  simp only [Function.comp, div_eq_mul_inv]

theorem integral_paperFT_kwin (hψ : 0 < ψ) (hT : 1 < T) :
    ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r = 2 * π * (((Real.log T)⁻¹ : ℝ) : ℂ) * Gmat W ψ j k := by
  have hc := kwin_continuous W j k γ (T := T) hψ
  have hcs := kwin_hasCompactSupport W j k γ hψ hT
  have hP := integrable_paperFT_kwin W j k γ hψ hT
  have hF : Integrable (𝓕 (kwin W ψ T j k γ)) := by
    have := hP.comp_mul_left' (show (-(2 * π) : ℝ) ≠ 0 by have := Real.pi_pos; linarith)
    refine this.congr (ae_of_all _ fun ξ => ?_)
    simp only [Function.comp]
    rw [Zeta23.EF.paperFT_ofReal_eq_fourier]
    congr 1
    field_simp
  have hinv := Zeta23.EF.paper_inversion hc (hc.integrable_of_hasCompactSupport hcs) hF 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hinv
  have h0 : kwin W ψ T j k γ 0 = (((Real.log T)⁻¹ : ℝ) : ℂ) * Gmat W ψ j k := by
    simp [kwin, Gmat]
  rw [h0] at hinv
  have h2π : (2 * π : ℂ) ≠ 0 := by have := Real.pi_pos; exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  calc ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r
      = 2 * π * (1 / (2 * π) * ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r) := by field_simp
    _ = 2 * π * ((((Real.log T)⁻¹ : ℝ) : ℂ) * Gmat W ψ j k) := by rw [← hinv]
    _ = _ := by ring

theorem gamma_kwin (hψ : 0 < ψ) (hT : 1 < T) :
    (1 / (2 * π) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r * (Zeta23.EF.gammaBracket r : ℂ) =
      ((lambdaGamma T γ : ℝ) : ℂ) * Gmat W ψ j k +
        ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r *
          ((Zeta23.mu r - 1 / (2 * π) * Real.log (|γ| / (2 * π)) : ℝ) : ℂ) := by
  have hL := Real.log_pos hT
  rw [Zeta23.EF.gamma_term]
  have hP := integrable_paperFT_kwin W j k γ hψ hT
  set c₀ := 1 / (2 * π) * Real.log (|γ| / (2 * π))
  obtain ⟨C, hC, hμ⟩ := abs_mu_le
  set M := (π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / (ψ * Real.log T / (2 * π)) ^ 2))
  have hM : 0 ≤ M := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  have hcP : Continuous fun r : ℝ => Zeta23.paperFT (kwin W ψ T j k γ) r :=
    (continuous_paperFT (kwin_continuous W j k γ hψ) (kwin_hasCompactSupport W j k γ hψ hT)).comp
      Complex.continuous_ofReal
  have hint1 : Integrable fun r : ℝ => Zeta23.paperFT (kwin W ψ T j k γ) r *
      ((Zeta23.mu r - c₀ : ℝ) : ℂ) := by
    have hb := (integrable_decay_log (M := M) (c := γ) (C := C) hM hC).add
      ((integrable_inv_one_add_sq.comp_sub_right γ).const_mul (M * |c₀|))
    refine hb.mono' (hcP.mul (Complex.continuous_ofReal.comp
      (mu_continuous.sub continuous_const))).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := norm_paperFT_kwin_real_le' W j k γ hψ hT r
    have h2 : |Zeta23.mu r - c₀| ≤ C * (1 + Real.log (1 + |r|)) + |c₀| := (abs_sub _ _).trans (by linarith [hμ r])
    have hd : 0 < 1 + (r - γ) ^ 2 := by positivity
    calc ‖Zeta23.paperFT (kwin W ψ T j k γ) r‖ * |Zeta23.mu r - c₀|
        ≤ M / (1 + (r - γ) ^ 2) * (C * (1 + Real.log (1 + |r|)) + |c₀|) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = M / (1 + (r - γ) ^ 2) * (C * (1 + Real.log (1 + |r|))) + M * |c₀| * (1 + (r - γ) ^ 2)⁻¹ := by
          field_simp
  have hsplit : ∫ τ : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) τ * (Zeta23.mu τ : ℂ) =
      (∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r * ((Zeta23.mu r - c₀ : ℝ) : ℂ)) +
        (c₀ : ℂ) * ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r := by
    rw [← integral_const_mul, ← integral_add hint1 (hP.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only
    push_cast; ring
  rw [hsplit, integral_paperFT_kwin W j k γ hψ hT, add_comm]
  congr 1
  have hlam : lambdaGamma T γ = Real.log (|γ| / (2 * π)) / Real.log T := by
    rw [lambdaGamma, ← Real.log_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [hlam]
  simp only [c₀]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  field_simp

theorem Mfull_sub_eq (hRH : RiemannHypothesis) (hψ : 0 < ψ) (hT : 1 < T) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    Mfull W ψ T ρ j k - (((lambdaGamma T ρ.im : ℝ) : ℂ) * Gmat W ψ j k - Jwin W ψ T j k ρ -
        star (Jwin W ψ T k j ρ)) =
      Zeta23.paperFT (kwin W ψ T j k ρ.im) (I / 2) + Zeta23.paperFT (kwin W ψ T j k ρ.im) (-I / 2) +
        ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k ρ.im) r *
          ((Zeta23.mu r - 1 / (2 * π) * Real.log (|ρ.im| / (2 * π)) : ℝ) : ℂ) := by
  rw [Mfull_eq_literatureRHS W j k hRH hψ hT ρ, Zeta23.EF.literatureRHS, prime_sum_kwin W j k hψ hT hρ,
    gamma_kwin W j k ρ.im hψ hT]
  ring
end LocalFormula
end RiemannResearch.Analysis.Xu
end
