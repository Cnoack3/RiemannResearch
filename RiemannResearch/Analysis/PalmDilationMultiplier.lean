import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The dilation multiplier has no zeros on the open strip

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §2. This is the nonvanishing of the proposed multiplier,
separate from the complex integral evaluation.
-/
noncomputable section
namespace RiemannResearch.Analysis.PalmDilation

def multiplier (z : ℂ) : ℂ :=
  Real.pi * ((2 * Real.pi : ℝ) : ℂ) ^ z /
    (Complex.Gamma (3+z) * Complex.sin (Real.pi*z/2))

theorem multiplier_ne_zero {z : ℂ} (hl : 0 < z.re) (hr : z.re < 2) :
    multiplier z ≠ 0 := by
  have hs : Complex.sin (Real.pi*z/2) ≠ 0 := by
    intro h
    obtain ⟨n,hn⟩ := Complex.sin_eq_zero_iff.mp h
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have he : z = 2*(n:ℂ) := by
      apply mul_left_cancel₀ hπ
      linear_combination 2 * hn
    rw [he] at hl hr
    norm_num [Complex.mul_re] at hl hr
    have h1 : (0:ℤ) < n := by exact_mod_cast hl
    have h2 : n < 1 := by exact_mod_cast hr
    omega
  have hg := Complex.Gamma_ne_zero_of_re_pos
    (show 0 < (3+z).re by norm_num; linarith)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact div_ne_zero (mul_ne_zero hπ (Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity))))) (mul_ne_zero hg hs)
end RiemannResearch.Analysis.PalmDilation
