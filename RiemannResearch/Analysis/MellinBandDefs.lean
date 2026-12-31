import RiemannResearch.Analysis.MellinSampleRodgers
import RiemannResearch.Analysis.PrimeDirichletHighMoment
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import RiemannResearch.Analysis.XiPoissonJoint

/-!
# A common family for crowd and hole estimates at dyadic heights

The statistic uses the ordinates of every nontrivial zero, counted with
analytic multiplicity. The auxiliary frequencies are physical frequencies.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight

def loadAt (L t : ℝ) :=
  ∑' ρ : NontrivialZero, (zeroMult ρ.val : ℝ) * (1 / (1 + (L * (ρ.val.im - t))^2))

def pulse (u x : ℝ) := 2 * Real.cos (u*x) / (1+x^2)
def traceAt (u t : ℝ) :=
  ∑' ρ : NontrivialZero, (zeroMult ρ.val : ℝ) * pulse u (ρ.val.im - t)

def ray (u x : ℝ) := Real.exp (-|x-u|) + Real.exp (-|x+u|)
def primeAt (u t : ℝ) (m : ℕ) :=
  (Λ m / Real.sqrt m) * ray u (Real.log m) * Real.cos (t * Real.log m)

def BandFormula : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u t : ℝ, 0 ≤ u → 1 ≤ t → Real.exp u ≤ t →
    Summable (primeAt u t) ∧
    |traceAt u t - (Real.exp (-u) * Real.log t - ∑' m, primeAt u t m)| ≤ C

def cutoff (L : ℝ) := ⌊Real.exp (3*L)⌋₊

def vmWeight (m : ℕ) := Λ m / Real.sqrt m

def ShortFormula : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L u t : ℝ, 1 ≤ L → 0 ≤ u → u ≤ L → Real.exp L ≤ t →
    |traceAt u t - (Real.exp (-u) * Real.log t -
      ∑ m ∈ Finset.range (cutoff L + 1), primeAt u t m)| ≤ C

def admissibleHat (h : ℝ → ℝ) : Prop :=
  Continuous h ∧ h 0 = 1 ∧ ∃ A : ℝ, 1 ≤ A ∧
    ∀ b ∈ Icc (0:ℝ) 1, |h b - 1| ≤ A*b

def spectrum (h : ℝ → ℝ) (z : ℝ) :=
  ∫ b in (0:ℝ)..1, h b * Real.cos (b*z)

def statisticAt (F : ℝ → ℝ) (L t : ℝ) :=
  ∑' ρ : NontrivialZero, (zeroMult ρ.val : ℝ) * F (L * (ρ.val.im - t))

open PrimeMoment

def phaseSum {N : ℕ} (p : Fin N → ℕ) (a : Fin N → ℂ) (t : ℝ) :=
  ∑ j, a j * dirichletPhase t (p j)

def TraceEstimate (F : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ L : ℝ, 1 ≤ L →
    ∃ (N : ℕ) (p : Fin N → ℕ) (a : Fin N → ℂ),
      (∀ j, Nat.Prime (p j)) ∧ Function.Injective p ∧ (∀ j, p j ≤ cutoff L) ∧
      (∑ j, ‖a j‖^2) ≤ B ∧ ∀ t : ℝ, Real.exp L ≤ t →
        |2 * statisticAt F L t - Real.log t / L + (phaseSum p a t).re| ≤
          B * (1 + Real.log t / L^2)

def UniformMajorant : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ, 2 ≤ T →
    4*n + 4*Real.log 52 ≤ Real.log T →
    ∃ (N X : ℕ) (p : Fin N → ℕ) (a : Fin N → ℂ),
      (∀ j, Nat.Prime (p j)) ∧ Function.Injective p ∧ (∀ j, p j ≤ X) ∧
      52 * (X:ℝ)^n ≤ T ∧ (∑ j, ‖a j‖^2) ≤ C ∧
      ∀ᵐ t ∂heightMeasure T,
        rodgersLoad T t ≤ C*n + ‖∑ j, a j * dirichletPhase t (p j)‖

end RiemannResearch.Analysis.UnitProbe.MellinSampling
