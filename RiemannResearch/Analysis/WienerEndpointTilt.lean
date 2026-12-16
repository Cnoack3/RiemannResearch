import RiemannResearch.Analysis.FiniteWienerStack
import RiemannResearch.Analysis.FinitePassageConcatenation
import RiemannResearch.Analysis.BrownianPassageBridgeTail
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Endpoint tilting for a Wiener row

After removing the regression on the endpoint at time T one can shift only
that one Gaussian variable. On all coordinates after T the shift is constant.
This is the elementary one-dimensional case of the Cameron–Martin formula.
Here we prove the independence step. Quantitative drift costs remain separate.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.FiniteStack

def drift (T : ℝ≥0) (v : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :=
  w t + v * (min T t : ℝ≥0)

def residual (T : ℝ≥0) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :=
  w t - ((min T t : ℝ≥0) : ℝ) / T * w T

theorem endpoint_indep {T : ℝ≥0} (hT : 0 < T) (j : ℕ) :
    IndepFun (fun ω : Stack => ω j T) (fun ω => residual T (ω j)) law := by
  classical
  let B := fun t (ω : Stack) => ω j t
  let X := fun (_ : Unit) => B T
  let Y := fun t (ω : Stack) => residual T (ω j) t
  have hb : IsBrownianReal B law := brownian_row j
  have hG : IsGaussianProcess (Sum.elim X Y) law := by
    apply hb.isGaussianProcess.of_isGaussianProcess
    rintro (u|t)
    · exact ⟨{T},ContinuousLinearMap.proj (⟨T, by simp⟩ : ↥({T} : Finset ℝ≥0)),fun _ => rfl⟩
    · let I : Finset ℝ≥0 := {t,T}
      let a : I := ⟨t, by simp [I]⟩
      let b : I := ⟨T, by simp [I]⟩
      exact ⟨I,ContinuousLinearMap.proj a - (((min T t : ℝ≥0) : ℝ) / T) •
        ContinuousLinearMap.proj b,fun _ => rfl⟩
  have hi : IndepFun (fun ω s => X s ω) (fun ω t => Y t ω) law := by
    apply hG.indepFun_of_covariance_eq_zero (fun s => hG.aemeasurable (.inl s))
      (fun t => hG.aemeasurable (.inr t))
    intro _ t
    let a := ((min T t : ℝ≥0) : ℝ) / T
    have hm (s : ℝ≥0) : MemLp (B s) 2 law :=
      (hb.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    change covariance (B T) (fun ω => B t ω - a * B T ω) law = 0
    rw [covariance_fun_sub_right (hm T) (hm t) ((hm T).const_mul a),
      covariance_const_mul_right, hb.covariance_eval, hb.covariance_eval,min_self]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (by positivity : (T:ℝ) ≠ 0)).symm
  exact hi.comp (measurable_pi_apply ()) measurable_id

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.endpoint_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_indep

end RiemannResearch.Analysis.PrimePhasePassage.FiniteStack
