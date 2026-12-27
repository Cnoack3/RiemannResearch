import RiemannResearch.Analysis.PrimeShiftPoissonMarks
import RiemannResearch.Analysis.PrimeOnlySineKernel
import RiemannResearch.Analysis.PrimeOrdinatePhaseGram
import RiemannResearch.RH.PrimeSquarePartialSummation
import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Lean.Elab.Tactic.Omega

/-!
# Prime Poisson marks as the weights of a sine Gram

Source: user-provided prime-power vector spaces, sections 2 and 4, and
PrimeOrdinatePhaseGram. The fixed-prime torus limit and the moving
ordinate-column determinant are different limits. No law of a random
point configuration is asserted by the determinant limit.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.PoissonMarks
open RiemannResearch.RH MontgomeryPrimeTrace PrimeOrdinatePhaseGram ZeroOrdinate

def firstWeight (n : ℕ) : ℝ := mass n * mark n / n

theorem firstWeight_eq (n : ℕ) : firstWeight n = primeSquareWeight n := by
  by_cases hn : 1 < n
  · rw [firstWeight, mass_eq, mark_prime hn, primeSquareWeight]
    by_cases hp : n.Prime
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp]
  · have h : ¬ n.Prime := fun hp => hn hp.one_lt
    simp [firstWeight, mass, hn, primeSquareWeight, h]

def circleKernel (T g : ℝ) : ℂ :=
  ∑ n ∈ range (⌊T⌋₊ + 1), ((firstWeight n / Real.log T : ℝ) : ℂ) * centeredLogPhase T g n

theorem circleKernel_eq (T g : ℝ) : circleKernel T g = primeOnlyKernel T g := by
  simp only [circleKernel, firstWeight_eq, primeOnlyKernel]

theorem circle_sine :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 < T → ∀ g : ℝ,
      ‖circleKernel T g - (Real.sinc (Real.pi*g) : ℂ)‖ ≤
        C * (1 + |g|) / Real.log T := by
  simp_rw [circleKernel_eq]
  exact exists_primeOnlyKernel_sine_bound

theorem circle_minors {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    Tendsto (fun T => Matrix.det (fun i j => circleKernel T (x i - x j))) atTop
      (𝓝 (Matrix.det (fun i j => (Real.sinc (Real.pi*(x i-x j)) : ℂ)))) := by
  simp_rw [circleKernel_eq]
  exact primeOnlyKernel_det_tendsto x

theorem column_ratio (n : ℕ) (t : ℝ) :
    star (PrimeOrdinatePhaseGram.column n t) * PrimeOrdinatePhaseGram.column (n+2) t =
      phase (gap n) t := by
  rw [gap, phase_sub, mul_comm]
  unfold PrimeOrdinatePhaseGram.column phase
  rw [Nat.cast_add, Nat.cast_ofNat, mul_comm t (Real.log n), mul_comm t (Real.log ((n:ℝ)+2))]

end RiemannResearch.Analysis.PrimeShift.PoissonMarks
