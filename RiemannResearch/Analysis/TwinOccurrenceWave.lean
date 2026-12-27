import RiemannResearch.Analysis.TwinOccurrenceWeil
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Modulated actual zero waves and the signed off-diagonal integral -/
noncomputable section
open Zeta23 MeasureTheory Filter
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.TwinLogFilter

def modulated (a : ℝ → ℂ) (v t : ℝ) := a t * Complex.exp (Complex.I * v * t)

theorem modulated_value (a : ℝ → ℂ) (v : ℝ) (ρ : ZeroLabel) :
    value (modulated a v) ρ = ∫ t : ℝ,
      a t * Complex.exp (Complex.I * ((ρ.val.im + v : ℝ) : ℂ) * t) := by
  rw [value, paperFT_def]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [modulated, mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
  congr 2
  ring

theorem modulated_regular {a : ℝ → ℂ} (ha : ContDiff ℝ 2 a)
    (hc : HasCompactSupport a) (hn : Narrow a) (v : ℝ) :
    ContDiff ℝ 2 (modulated a v) ∧ HasCompactSupport (modulated a v) ∧
      Narrow (modulated a v) := by
  refine ⟨?_, hc.mul_right, fun x y hx hy => hn x y ?_ ?_⟩
  · exact ha.mul (ContDiff.cexp (contDiff_const.mul Complex.ofRealCLM.contDiff))
  · exact fun h => hx (by simp [modulated, h])
  · exact fun h => hy (by simp [modulated, h])

def signedWeight (X u : ℝ) := weight (degree X) u * Real.cos (3*u/2)

def Qoff (a : ℝ → ℂ) (X : ℝ) :=
  (∫ u, signedWeight X u * (offAt (modulated a (X*u))).re) / (2*Real.pi)

def weilOff (a : ℝ → ℂ) (X : ℝ) :=
  (∫ u, signedWeight X u *
    (let f := modulated a (X*u)
     ((archTerm f - primeTerm f) * conj (archTerm f - primeTerm f) -
       archTerm (autoTest f)).re)) / (2*Real.pi)

/-- Pointwise substitution inside one integral. No interchange of an
infinite sum with the outer integral is used. -/
theorem Qoff_eq_weil (rh : RiemannHypothesis) {a : ℝ → ℂ}
    (ha : ContDiff ℝ 2 a) (hc : HasCompactSupport a) (hn : Narrow a) (X : ℝ) :
    Qoff a X = weilOff a X := by
  unfold Qoff weilOff
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  obtain ⟨h₁,h₂,h₃⟩ := modulated_regular ha hc hn (X*u)
  dsimp only
  rw [(off_actual rh h₁ h₂ h₃).2]

end RiemannResearch.Analysis.TwinLogFilter
