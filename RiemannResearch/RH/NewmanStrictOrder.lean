/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.RH.DeBruijnNewmanObstructions
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict order of the heat profiles

The Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/heat.html
§order and §tentbend. The contour expansion for ξ gives strict growth directly
on the open right half-plane under RH, including comparison to the boundary.
The zero-time normalization of the Fourier integral (Rodgers–Tao,
https://arxiv.org/abs/1801.05914) remains an explicit input for Newman heat.
The common-kernel conclusion uses any nonzero positive measure for which
both profiles are integrable. No stochastic kernel is constructed here.
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.RH.ClassicalObstruction

open Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

/-- The full sum is strictly positive even inside the critical strip on
the right of the line. The multiplicities enter the existing contour sum. -/
theorem xi_strict_log_slope_RH (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    0 < (logDeriv xi s).re := by
  have hz : xi s ≠ 0 := fun h => hs.ne' (RH_implies_on_line rh ((xi_eq_zero_iff s).mp h))
  rw [re_logDeriv_xi_eq_tsum hz]
  have hpos (ρ : zetaZeroConfig.carrier) :
      0 < (zeroMult ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ)) := by
    have hρ : IsNontrivialZero (ρ : ℂ) := ρ.2
    have hm : (1 : ℝ) ≤ zeroMult (ρ : ℂ) := by exact_mod_cast zetaSeam.one_le_mult ρ hρ
    have hlt : (ρ : ℂ).re < s.re := by rw [RH_implies_on_line rh hρ]; exact hs
    have hn : s ≠ (ρ : ℂ) := fun h => hlt.ne' (congrArg Complex.re h)
    exact mul_pos (lt_of_lt_of_le zero_lt_one hm) (div_pos (sub_pos.mpr hlt)
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr hn)))
  obtain ⟨ρ, hρ⟩ := exists_isNontrivialZero
  exact (summable_re_one_div hz).tsum_pos (fun r => (hpos r).le) ⟨ρ, hρ⟩ (hpos _)

/-- Horizontal differentiation is unscaled. This identity retains the
factor that vanishes at a root on the boundary. -/
theorem xi_slice_derivative (a : ℂ) (t : ℝ) (hz : xi (↑t + a) ≠ 0) :
    deriv (fun u : ℝ => ‖xi (↑u + a)‖ ^ 2) t =
      2 * ((logDeriv xi (↑t + a)).re * Complex.normSq (xi (↑t + a))) := by
  have hd : HasDerivAt (fun z : ℂ => xi (z + a)) (deriv xi (↑t + a)) (↑t : ℂ) := by
    simpa only [mul_one, Function.comp_def] using
      ((xi_differentiable (↑t + a)).hasDerivAt.comp (↑t : ℂ)
        ((hasDerivAt_id' (↑t : ℂ)).add_const a))
  rw [hd.comp_ofReal.norm_sq.deriv, Complex.inner, logDeriv_apply, Complex.div_re, ← add_div,
    div_mul_cancel₀ _ (Complex.normSq_pos.mpr hz).ne']
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]

/-- Strict growth includes a possibly vanishing value on the line. -/
theorem xi_slice_strict_RH (rh : RiemannHypothesis) {a : ℂ} (ha : a.re = 0) :
    StrictMonoOn (fun t : ℝ => ‖xi (↑t + a)‖ ^ 2) (Set.Ici (1/2 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact ((xi_differentiable.continuous.comp
      (Complex.continuous_ofReal.add continuous_const)).norm.pow 2).continuousOn
  · rw [interior_Ici]
    intro t ht
    have hs : 1/2 < ((↑t : ℂ) + a).re := by
      rw [Complex.add_re, Complex.ofReal_re, ha, add_zero]
      exact ht
    have hz : xi (↑t + a) ≠ 0 := fun h =>
      hs.ne' (RH_implies_on_line rh ((xi_eq_zero_iff _).mp h))
    rw [xi_slice_derivative a t hz]
    exact mul_pos two_pos (mul_pos (xi_strict_log_slope_RH rh hs) (Complex.normSq_pos.mpr hz))

/-- Normalization (not merely correspondence of zero sets) is needed
to pass from the regularized ξ to the specified Fourier integral. -/
def NewmanNormalization : Prop :=
  ∀ z : ℂ, newmanHeat 0 z = xi (1/2 + Complex.I * z / 2) / 8

def newmanProfile (y x : ℝ) : ℝ := 1 + ‖newmanHeat 0 (↑x + ↑y * Complex.I)‖ ^ 2

theorem newmanProfile_strict_RH (rh : RiemannHypothesis) (hid : NewmanNormalization)
    {v y : ℝ} (hv : 0 ≤ v) (hy : v < y) (x : ℝ) :
    newmanProfile v x < newmanProfile y x := by
  let a := -(↑x : ℂ) * Complex.I / 2
  have ha : a.re = 0 := by norm_num [a, Complex.div_re, ← add_div, Complex.mul_re]
  have he (u : ℝ) :
      newmanHeat 0 (↑x + ↑u * Complex.I) = xi (↑((1+u)/2 : ℝ) + a) / 8 := by
    rw [hid, ← xi_one_sub (1/2 + Complex.I * (↑x + ↑u * Complex.I) / 2)]
    congr 2
    dsimp [a]
    push_cast
    rw [mul_add, mul_left_comm Complex.I (↑u : ℂ) Complex.I, Complex.I_mul_I]
    ring
  have h := xi_slice_strict_RH rh ha
    (show (1+v)/2 ∈ Set.Ici (1/2 : ℝ) from (show 1/2 ≤ (1+v)/2 by linarith))
    (show (1+y)/2 ∈ Set.Ici (1/2 : ℝ) from (show 1/2 ≤ (1+y)/2 by linarith))
    (by linarith : (1+v)/2 < (1+y)/2)
  rw [newmanProfile, newmanProfile, he, he, norm_div, norm_div, div_pow, div_pow]
  rw [add_lt_add_iff_left]
  exact div_lt_div_of_pos_right h (by norm_num)

/-- At a common observation any nonzero kernel measure suffices, even
one supported on a single spatial point. -/
theorem newman_common_kernel_strict_RH (rh : RiemannHypothesis)
    (hid : NewmanNormalization) {v y : ℝ} (hv : 0 ≤ v) (hy : v < y)
    (μ : Measure ℝ) (hk : 0 < μ Set.univ) (hi : Integrable (newmanProfile v) μ)
    (hj : Integrable (newmanProfile y) μ) :
    (∫ x, newmanProfile v x ∂μ) < ∫ x, newmanProfile y x ∂μ := by
  have hp (x : ℝ) : 0 < newmanProfile y x - newmanProfile v x :=
    sub_pos.mpr (newmanProfile_strict_RH rh hid hv hy x)
  have he : Function.support (fun x => newmanProfile y x - newmanProfile v x) = Set.univ :=
    Set.eq_univ_of_forall fun x => (hp x).ne'
  rw [← sub_pos, ← integral_sub hj hi]
  apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) (hj.sub hi)).mpr
  rw [he]
  exact hk

#print axioms xi_slice_strict_RH
#print axioms newman_common_kernel_strict_RH

end RiemannResearch.RH.ClassicalObstruction
