/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SuzukiTerminalRay
import RiemannResearch.Analysis.SuzukiCommonProduct
import RiemannResearch.Analysis.SuzukiInitialValues
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The normalized imaginary-axis canonical ray

Source: Suzuki, https://arxiv.org/html/2612.17242v1, equations (1.1),
(1.10), (1.12), (1.14), (1.15), Theorems 2.1 and 4.4.
These support the analytic inputs in ExternalSuzukiData.

This module proves the real projection, normalization, product-limit
identification, and assembly into TerminalRay. It does not construct
Suzuki's functions from RH. A provider for ExternalSuzukiData remains
an external analytic input. In particular, no simplicity assumption
and no positivity assumption on the two components is used.

The parameter is Suzuki's determinant-normalized a, shared by every
spectral value. Initial identification with normalizedXi is restricted
to s > 1; the terminal-ray construction itself works at every real T.
-/

set_option autoImplicit false
noncomputable section
namespace RiemannResearch.Analysis.SuzukiTailMass

open Real Filter MeasureTheory Set
open scoped Topology

def canonicalLeft (b : ℝ) (C : ℝ → ℂ → ℂ) (T a : ℝ) : ℝ :=
  (C a (Complex.I * (Real.exp T : ℂ))).re / b

def canonicalRight (b : ℝ) (D : ℝ → ℂ → ℂ) (T a : ℝ) : ℝ :=
  (D a (Complex.I * (Real.exp T : ℂ))).im / b

/-- The same finite products have a unique complex limit. The supplied
limit is Suzuki's product after matching its zeros and multiplicities. -/
theorem imaginary_product_eq {Y : ℝ} {P : ℂ}
    (hP : Tendsto (fun H : ℝ => (repeatedProduct H Y : ℂ)) atTop (𝓝 P)) :
    P = (commonProduct Y : ℂ) :=
  tendsto_nhds_unique hP
    ((Complex.continuous_ofReal.tendsto _).comp (repeated_tendsto Y))

theorem commonProduct_pos (Y : ℝ) : 0 < commonProduct Y := by
  exact exp_pos _

/-- Project the complex equations before using reality and parity. -/
theorem imaginary_equations {C D : ℝ → ℂ} {a Y g b : ℝ}
    (hg : g ≠ 0)
    (hC : HasDerivAt C (Complex.I * (Y : ℂ) * (g : ℂ) * D a) a)
    (hD : HasDerivAt D (-Complex.I * (Y : ℂ) / (g : ℂ) * C a) a) :
    HasDerivAt (fun t => (C t).re / b) (-Y * g * ((D a).im / b)) a ∧
    HasDerivAt (fun t => (D t).im / b) (-Y / g * ((C a).re / b)) a := by
  constructor
  · have h : HasDerivAt (fun t => (C t).re / b)
        ((Complex.I * (Y : ℂ) * (g : ℂ) * D a).re / b) a := by
      simpa only [Function.comp_def, Complex.reCLM_apply] using
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hC).div_const b
    apply h.congr_deriv
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · have h : HasDerivAt (fun t => (D t).im / b)
        ((-Complex.I * (Y : ℂ) / (g : ℂ) * C a).im / b) a := by
      simpa only [Function.comp_def, Complex.imCLM_apply] using
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hD).div_const b
    apply h.congr_deriv
    simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
    field_simp [hg]


/-- Projection preserves local absolute continuity by a Lipschitz bound. -/
private theorem ac_comp_lipschitz {f : ℂ → ℝ} {g : ℝ → ℂ}
    {K : NNReal} {a b : ℝ} (hf : LipschitzWith K f)
    (h : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (f ∘ g) a b := by
  apply squeeze_zero' ?_ ?_ (by simpa using Tendsto.const_mul (K : ℝ) h)
  · exact .of_forall fun _ => by positivity
  · apply Filter.Eventually.of_forall
    rintro ⟨n, I⟩
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hf.dist_le_mul _ _)

/-- The external real xi formula on its nonsingular positive half-line. -/
def XiRealFormula (xi : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 1 < s →
    xi s = s * (s - 1) / 2 * π ^ (-(s / 2)) * Gamma (s / 2) * probeZeta s

theorem normalizedXi_of_real_formula {xi : ℝ → ℝ} {b s : ℝ}
    (hxi : XiRealFormula xi) (hs : 1 < s) :
    xi s / b = normalizedXi b s := by
  rw [normalizedXi_formula hs b, hxi s hs]

/-- Equality on an open half-line, rather than equality at one point,
is what identifies the initial derivative. -/
theorem normalizedXi_deriv_of_real_formula {xi : ℝ → ℝ} {b s : ℝ}
    (hxi : XiRealFormula xi) (hb : b ≠ 0) (hs : 1 < s) :
    deriv xi s / b = deriv (normalizedXi b) s := by
  have he : xi =ᶠ[𝓝 s] (fun t => b * normalizedXi b t) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    have ht' := (div_eq_iff hb).mp (normalizedXi_of_real_formula hxi ht)
    simpa only [mul_comm] using ht'
  have hn := (normalizedXi_derivative hs b).differentiableAt.hasDerivAt.const_mul b
  have hd := he.deriv_eq
  rw [hn.deriv] at hd
  rw [hd]
  field_simp

/--
Explicit external analytic interface.

Suzuki's results under RH supply these properties at the paper level.
The product-limit field includes the identification of actual positive
zeta zeros and multiplicities with the distinct positive zeros of A.
The initial-right field uses differentiation in the real xi argument s.
No theorem in this module proves existence of this interface from RH.
-/
structure ExternalSuzukiData (b : ℝ) (xi : ℝ → ℝ) (γ : ℝ → ℝ)
    (C D : ℝ → ℂ → ℂ) (p : ℂ → ℂ) : Prop where
  normalizer_eq : b = xi (1 / 2)
  normalizer_pos : 0 < b
  xi_formula : XiRealFormula xi
  leftAC : ∀ T U : ℝ, 0 ≤ U →
    AbsolutelyContinuousOnInterval (fun a => C a (Complex.I * (Real.exp T : ℂ))) 0 U
  rightAC : ∀ T U : ℝ, 0 ≤ U →
    AbsolutelyContinuousOnInterval (fun a => D a (Complex.I * (Real.exp T : ℂ))) 0 U
  equations : ∀ T : ℝ, ∀ᵐ a ∂volume.restrict (Ioi 0), 0 < γ a ∧
    HasDerivAt (fun t => C t (Complex.I * (Real.exp T : ℂ)))
      (Complex.I * (Real.exp T : ℂ) * (γ a : ℂ) * D a (Complex.I * (Real.exp T : ℂ))) a ∧
    HasDerivAt (fun t => D t (Complex.I * (Real.exp T : ℂ)))
      (-Complex.I * (Real.exp T : ℂ) / (γ a : ℂ) * C a (Complex.I * (Real.exp T : ℂ))) a
  left_real : ∀ T a : ℝ, 0 ≤ a → (C a (Complex.I * (Real.exp T : ℂ))).im = 0
  right_imaginary : ∀ T a : ℝ, 0 ≤ a → (D a (Complex.I * (Real.exp T : ℂ))).re = 0
  initial_left : ∀ T : ℝ,
    C 0 (Complex.I * (Real.exp T : ℂ)) = (xi (Real.exp T + 1 / 2) : ℂ)
  initial_right : ∀ T : ℝ,
    D 0 (Complex.I * (Real.exp T : ℂ)) = Complex.I * ((deriv xi (Real.exp T + 1 / 2) : ℝ) : ℂ)
  product_limit : ∀ Y : ℝ,
    Tendsto (fun H : ℝ => (repeatedProduct H Y : ℂ)) atTop
      (𝓝 (p (Complex.I * (Y : ℂ))))
  left_limit : ∀ T : ℝ,
    Tendsto (fun a => C a (Complex.I * (Real.exp T : ℂ))) atTop
      (𝓝 ((b : ℂ) * p (Complex.I * (Real.exp T : ℂ))))
  right_limit : ∀ T : ℝ,
    Tendsto (fun a => D a (Complex.I * (Real.exp T : ℂ))) atTop (𝓝 0)

variable {b : ℝ} {xi γ : ℝ → ℝ} {C D : ℝ → ℂ → ℂ} {p : ℂ → ℂ}

theorem ExternalSuzukiData.product_identification
    (h : ExternalSuzukiData b xi γ C D p) (Y : ℝ) :
    p (Complex.I * (Y : ℂ)) = (commonProduct Y : ℂ) :=
  imaginary_product_eq (h.product_limit Y)

/-- The projection is the literal quotient requested on the imaginary axis. -/
theorem ExternalSuzukiData.left_quotient
    (h : ExternalSuzukiData b xi γ C D p) (T a : ℝ) (ha : 0 ≤ a) :
    (canonicalLeft b C T a : ℂ) = C a (Complex.I * (Real.exp T : ℂ)) / (b : ℂ) := by
  have he : ((C a (Complex.I * (Real.exp T : ℂ))).re : ℂ) =
      C a (Complex.I * (Real.exp T : ℂ)) := by
    apply Complex.ext
    · rfl
    · change 0 = (C a (Complex.I * (Real.exp T : ℂ))).im
      exact (h.left_real T a ha).symm
  rw [canonicalLeft, Complex.ofReal_div, he]

theorem ExternalSuzukiData.right_quotient
    (h : ExternalSuzukiData b xi γ C D p) (T a : ℝ) (ha : 0 ≤ a) :
    (canonicalRight b D T a : ℂ) =
      D a (Complex.I * (Real.exp T : ℂ)) / (Complex.I * (b : ℂ)) := by
  have he : D a (Complex.I * (Real.exp T : ℂ)) =
      Complex.I * ((D a (Complex.I * (Real.exp T : ℂ))).im : ℂ) := by
    apply Complex.ext
    · change (D a (Complex.I * (Real.exp T : ℂ))).re = 0 * _ - 1 * 0
      simpa only [zero_mul, mul_zero, sub_zero] using h.right_imaginary T a ha
    · change (D a (Complex.I * (Real.exp T : ℂ))).im = 0 * 0 + 1 * _
      simp only [zero_mul, one_mul, zero_add, Complex.ofReal_re]
  rw [canonicalRight, Complex.ofReal_div]
  conv_rhs => rw [he]
  field_simp

/-- Conditional, fully explicit assembly; the analytic provider is an input. -/
theorem ExternalSuzukiData.terminalRay
    (h : ExternalSuzukiData b xi γ C D p) (T : ℝ) :
    TerminalRay T (commonProduct (Real.exp T))
      (canonicalLeft b C T) (canonicalRight b D T) γ := by
  refine ⟨?_, ?_, ?_, commonProduct_pos _, ?_, ?_⟩
  · intro U hU
    change AbsolutelyContinuousOnInterval
      (fun a => (C a (Complex.I * (Real.exp T : ℂ))).re / b) 0 U
    have hp := ac_comp_lipschitz Complex.reCLM.lipschitz (h.leftAC T U hU)
    simpa only [canonicalLeft, Function.comp_def, Complex.reCLM_apply,
      div_eq_mul_inv, mul_comm] using hp.const_mul b⁻¹
  · intro U hU
    change AbsolutelyContinuousOnInterval
      (fun a => (D a (Complex.I * (Real.exp T : ℂ))).im / b) 0 U
    have hp := ac_comp_lipschitz Complex.imCLM.lipschitz (h.rightAC T U hU)
    simpa only [canonicalRight, Function.comp_def, Complex.imCLM_apply,
      div_eq_mul_inv, mul_comm] using hp.const_mul b⁻¹
  · filter_upwards [h.equations T] with a ha
    refine ⟨ha.1, ?_⟩
    change HasDerivAt (fun t => (C t (Complex.I * (Real.exp T : ℂ))).re / b)
      (-Real.exp T * γ a * ((D a (Complex.I * (Real.exp T : ℂ))).im / b)) a ∧
      HasDerivAt (fun t => (D t (Complex.I * (Real.exp T : ℂ))).im / b)
      (-Real.exp T / γ a * ((C a (Complex.I * (Real.exp T : ℂ))).re / b)) a
    exact imaginary_equations (C := fun t => C t (Complex.I * (Real.exp T : ℂ)))
      (D := fun t => D t (Complex.I * (Real.exp T : ℂ)))
      (Y := Real.exp T) (g := γ a) (b := b) ha.1.ne' ha.2.1 ha.2.2
  · change Tendsto (fun a => (C a (Complex.I * (Real.exp T : ℂ))).re / b) atTop
      (𝓝 (commonProduct (Real.exp T)))
    have hl := ((Complex.continuous_re.tendsto _).comp (h.left_limit T)).div_const b
    have hb := h.normalizer_pos.ne'
    have hp := h.product_identification (Real.exp T)
    have hc : b * commonProduct (Real.exp T) / b = commonProduct (Real.exp T) := by field_simp
    simpa only [Function.comp_apply, hp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, hc] using hl
  · change Tendsto (fun a => (D a (Complex.I * (Real.exp T : ℂ))).im / b) atTop (𝓝 0)
    simpa only [Function.comp_apply, Complex.zero_im, zero_div] using
      ((Complex.continuous_im.tendsto _).comp (h.right_limit T)).div_const b

theorem ExternalSuzukiData.initial_normalization
    (h : ExternalSuzukiData b xi γ C D p) {T : ℝ} (hT : 8 * π ≤ T) :
    canonicalLeft b C T 0 = normalizedXi b (Real.exp T + 1 / 2) ∧
    canonicalRight b D T 0 = deriv (normalizedXi b) (Real.exp T + 1 / 2) := by
  have hs : 1 < Real.exp T + 1 / 2 := by
    linarith [Real.add_one_le_exp T, Real.pi_gt_three]
  constructor
  · simp only [canonicalLeft, h.initial_left, Complex.ofReal_re]
    exact normalizedXi_of_real_formula h.xi_formula hs
  · simp only [canonicalRight, h.initial_right, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact normalizedXi_deriv_of_real_formula h.xi_formula h.normalizer_pos.ne' hs


/-- A common coefficient and normalization for every required spectral probe. -/
def CanonicalRayFamily (b : ℝ) (γ : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 8 * π ≤ T →
    ∃ c d : ℝ → ℝ,
      TerminalRay T (commonProduct (Real.exp T)) c d γ ∧
      c 0 = normalizedXi b (Real.exp T + 1 / 2) ∧
      d 0 = deriv (normalizedXi b) (Real.exp T + 1 / 2)

theorem ExternalSuzukiData.rayFamily
    (h : ExternalSuzukiData b xi γ C D p) : CanonicalRayFamily b γ := by
  intro T hT
  exact ⟨canonicalLeft b C T, canonicalRight b D T, h.terminalRay T,
    h.initial_normalization hT⟩

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.imaginary_product_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms imaginary_product_eq
/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.imaginary_equations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms imaginary_equations
/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.normalizedXi_deriv_of_real_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalizedXi_deriv_of_real_formula
/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.ExternalSuzukiData.terminalRay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExternalSuzukiData.terminalRay
/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.ExternalSuzukiData.initial_normalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExternalSuzukiData.initial_normalization

end RiemannResearch.Analysis.SuzukiTailMass
