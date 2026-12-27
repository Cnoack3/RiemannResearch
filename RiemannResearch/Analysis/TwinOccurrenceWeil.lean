import RiemannResearch.RH.WeilExplicitFormula
import RiemannResearch.Analysis.TwinLogIntegral
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distinct occurrences in the signed Mellin filter

Actual zeros are weighted by their analytic orders. The autocorrelation
removes one copy per row and has no prime term below log 2.
-/

noncomputable section
open Zeta23 MeasureTheory Filter
open scoped ComplexConjugate Convolution FourierTransform
open RiemannResearch.RH.WeilExplicitFormula
namespace RiemannResearch.Analysis.TwinLogFilter

abbrev ZeroLabel := ↥zetaZeroConfig.carrier

def reflectTest (f : ℝ → ℂ) (t : ℝ) := conj (f (-t))

def autoTest (f : ℝ → ℂ) := f ⋆[ContinuousLinearMap.mul ℂ ℂ] reflectTest f

def Narrow (f : ℝ → ℂ) : Prop :=
  ∀ x y, f x ≠ 0 → f y ≠ 0 → |x-y| < Real.log 2

private theorem reflect_cont {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (reflectTest f) := by
  unfold reflectTest
  fun_prop

private theorem reflect_compact {f : ℝ → ℂ} (hc : HasCompactSupport f) :
    HasCompactSupport (reflectTest f) := by
  have h : HasCompactSupport (fun t : ℝ => f (-t)) := hc.comp_homeomorph (Homeomorph.neg ℝ)
  exact h.comp_left (show conj (0 : ℂ) = 0 by simp)

theorem auto_regular {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ContDiff ℝ 2 (autoTest f) ∧ HasCompactSupport (autoTest f) := by
  refine ⟨?_, hc.convolution (ContinuousLinearMap.mul ℂ ℂ) (reflect_compact hc)⟩
  exact hc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) hf
    (reflect_cont hf.continuous).locallyIntegrable

theorem reflect_transform (f : ℝ → ℂ) (s : ℝ) :
    paperFT (reflectTest f) s = conj (paperFT f s) := by
  rw [paperFT_def, paperFT_def, ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [reflectTest, map_mul, ← Complex.exp_conj]

theorem auto_transform {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (s : ℝ) :
    paperFT (autoTest f) s = paperFT f s * conj (paperFT f s) := by
  rw [← reflect_transform, autoTest, paperFT_ofReal_eq_fourier,
    Real.fourier_mul_convolution_eq (hf.integrable_of_hasCompactSupport hc)
      ((reflect_cont hf).integrable_of_hasCompactSupport (reflect_compact hc)),
    paperFT_ofReal_eq_fourier, paperFT_ofReal_eq_fourier]

theorem auto_vanish {f : ℝ → ℂ} (hn : Narrow f) {x : ℝ} (hx : Real.log 2 ≤ |x|) :
    autoTest f x = 0 := by
  rw [autoTest, convolution_mul]
  have he : (fun t => f t * reflectTest f (x-t)) = (fun _ : ℝ => (0:ℂ)) := by
    funext t
    by_cases ht : f t = 0
    · simp [ht]
    have hz : f (-(x-t)) = 0 := by
      by_contra h
      have hu := hn t (-(x-t)) ht h
      rw [show t - -(x-t) = x by ring] at hu
      exact hx.not_gt hu
    rw [reflectTest, hz, map_zero, mul_zero]
  rw [he, integral_zero]

def primeTerm (f : ℝ → ℂ) := ∑' n : ℕ,
  ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
    (f (Real.log n) + f (-Real.log n))

def archTerm (f : ℝ → ℂ) := paperFT f (Complex.I / 2) + paperFT f (-Complex.I / 2) +
  (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT f r *
    (((Complex.digamma (1 / 4 + Complex.I * r / 2)).re - Real.log Real.pi : ℝ) : ℂ)

theorem auto_no_primes {f : ℝ → ℂ} (hn : Narrow f) : primeTerm (autoTest f) = 0 := by
  unfold primeTerm
  have hz : (∑' _ : ℕ, (0:ℂ)) = 0 := by simp
  rw [← hz]
  refine tsum_congr fun n => ?_
  by_cases h : 2 ≤ n
  · have he : Real.log 2 ≤ |Real.log n| :=
      (Real.log_le_log (by norm_num) (by exact_mod_cast h)).trans (le_abs_self _)
    rw [auto_vanish hn he, auto_vanish hn (show Real.log 2 ≤ |-Real.log n| by rwa [abs_neg])]
    simp
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals simp

def value (f : ℝ → ℂ) (ρ : ZeroLabel) := paperFT f ρ.val.im
def waveSum (f : ℝ → ℂ) (ρ : ZeroLabel) := (zeroMult ρ : ℂ) * value f ρ
def totalWave (f : ℝ → ℂ) := ∑' ρ, waveSum f ρ

theorem actual_gamma (rh : RiemannHypothesis) (ρ : ZeroLabel) :
    gammaOf ρ = (ρ.val.im : ℂ) := by
  have ht : 0 < ρ.val.re := ρ.property.2.1
  have hr : ρ.val.re = 1/2 := by
    apply rh _ ρ.property.1
    · rintro ⟨n,e⟩
      rw [e] at ht
      norm_num at ht
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · intro e
      have hh : ρ.val.re < 1 := ρ.property.2.2
      rw [e] at hh
      simp at hh
  apply Complex.ext <;> simp [gammaOf, Complex.div_I, hr]

theorem total_actual (rh : RiemannHypothesis) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    Summable (waveSum f) ∧ totalWave f = archTerm f - primeTerm f := by
  have h := compact_explicit_formula f hf hc
  simp_rw [actual_gamma rh] at h
  refine ⟨h.1, ?_⟩
  unfold totalWave waveSum value archTerm primeTerm
  rw [h.2]
  ring

theorem diagonal_actual (rh : RiemannHypothesis) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hn : Narrow f) :
    Summable (fun ρ => waveSum f ρ * conj (value f ρ)) ∧
    (∑' ρ, waveSum f ρ * conj (value f ρ)) = archTerm (autoTest f) := by
  obtain ⟨h₁,h₂⟩ := auto_regular hf hc
  have h := total_actual rh h₁ h₂
  rw [auto_no_primes hn, sub_zero] at h
  have he : waveSum (autoTest f) = fun ρ => waveSum f ρ * conj (value f ρ) := by
    funext ρ
    rw [waveSum, value, auto_transform hf.continuous hc, ← mul_assoc]
    rfl
  unfold totalWave at h
  rwa [he] at h

/-- Each occurrence omits itself, retaining the other copies at the same ordinate. -/
def offAt (f : ℝ → ℂ) := ∑' ρ, waveSum f ρ * conj (totalWave f - value f ρ)

theorem off_actual (rh : RiemannHypothesis) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hn : Narrow f) :
    Summable (fun ρ => waveSum f ρ * conj (totalWave f - value f ρ)) ∧
    offAt f = (archTerm f - primeTerm f) * conj (archTerm f - primeTerm f) -
      archTerm (autoTest f) := by
  obtain ⟨ha,he⟩ := total_actual rh hf hc
  obtain ⟨hd,hd'⟩ := diagonal_actual rh hf hc hn
  rw [← he]
  unfold offAt
  simp_rw [map_sub, mul_sub]
  refine ⟨(ha.mul_right _).sub hd, ?_⟩
  rw [(ha.mul_right _).tsum_sub hd, tsum_mul_right, hd']
  rfl

end RiemannResearch.Analysis.TwinLogFilter
