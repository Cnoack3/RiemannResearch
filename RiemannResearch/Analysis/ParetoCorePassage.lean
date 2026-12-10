import RiemannResearch.RH.ParetoCorePrimeRecovery
import RiemannResearch.Analysis.PrimePassageCellSensitivity
import RiemannResearch.Analysis.PrimePhaseDirectedPassage
import RiemannResearch.Analysis.ConsecutiveRatioGapDecoder
import Mathlib.Probability.Distributions.Uniform

/-!
# Native passage rows recovered from the Pareto cores

Source: user-provided integration of the Pareto core with the Brownian/Airy
program. The reconstruction preserves the same ordinate in every cell,
the original prime allocation, physical clock, row order, switching times,
centering and empirical sampling law. Every equality is at finite rank.
The Airy identification requires the separate Brownian coupling inputs.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
open RiemannResearch.RH.Pareto.CorePrimeRecovery
open ActualInfinitePrimeTorus

/-- Original row-major prime cells, expressed in complete weighted core coordinates. -/
def coreStep (θ : ℕ → ℝ) (m j r : ℕ) (γ : ℝ) : ℝ :=
  recoveredReward θ (orderedPrime (j * (3 * m) + r)) γ

theorem coreStep_eq (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (m j r : ℕ) (γ : ℝ) : coreStep θ m j r γ = primeStep m j r γ := by
  exact recoveredReward_eq θ hθ (orderedPrime (j * (3 * m) + r)).property γ

/-- All rows use one common sampled ordinate and the existing interpolation clock. -/
def coreRows (θ : ℕ → ℝ) (n m : ℕ) (γ : ℝ) (order : RowOrder) :
    Fin n → ℝ → ℝ :=
  Cells.row m (fun j : Fin n => fun r => coreStep θ m (order.index j) r γ)

theorem coreRows_eq (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (n m : ℕ) (γ : ℝ) (order : RowOrder) :
    coreRows θ n m γ order = fun j : Fin n => primeRow m γ (order.index j) := by
  funext j x
  change (∑ r ∈ Finset.range (3 * m),
      coreStep θ m (order.index j) r γ * Cells.overlap m r x) / Real.sqrt m =
    (∑ r ∈ Finset.range (3 * m),
      primeStep m (order.index j) r γ * Cells.overlap m r x) / Real.sqrt m
  simp_rw [coreStep_eq θ hθ]

/-- Every individual switched path has exactly the original native score. -/
theorem coreScore_eq (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (n m : ℕ) (γ : ℝ) (order : RowOrder) (a b : ℝ)
    (s : Fin (n + 1) → unitInterval) :
    score (coreRows θ n m γ order) a b s =
      score (fun j : Fin n => primeRow m γ (order.index j)) a b s := by
  rw [coreRows_eq θ hθ]

/-- Maximization over the same switching simplex preserves the exact identity. -/
theorem corePassage_eq (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (n m : ℕ) (γ : ℝ) (order : RowOrder) (a b : ℝ) :
    passage (coreRows θ n m γ order) a b =
      passage (fun j : Fin n => primeRow m γ (order.index j)) a b := by
  rw [coreRows_eq θ hθ]

/-- The original centered endpoint field, built from the recovered cells. -/
def coreField (K : Set (ℝ × ℝ)) (θ : ℕ → ℝ) (n m : ℕ) (γ : ℝ)
    (order : RowOrder) : C(K, ℝ) :=
  Cells.endpointField K m (fun j : Fin n => fun r => coreStep θ m (order.index j) r γ)

theorem coreField_eq (K : Set (ℝ × ℝ)) (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (n m : ℕ) (γ : ℝ) (order : RowOrder) :
    coreField K θ n m γ order = restrictedField K n m γ order := by
  have he : (fun j : Fin n => fun r => coreStep θ m (order.index j) r γ) =
      (fun j : Fin n => fun r => primeStep m (order.index j) r γ) := by
    funext j r
    exact coreStep_eq θ hθ m (order.index j) r γ
  exact (congrArg (Cells.endpointField K m) he).trans
    (Cells.endpointField_actual K n m γ order)

/-- The native scalar average retained jointly with the endpoint field. -/
def coreScalar (θ : ℕ → ℝ) (n m : ℕ) (γ : ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, ∑ r ∈ Finset.range (3 * m), coreStep θ m j r γ) /
    Real.sqrt (3 * n * m)

theorem coreScalar_eq (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (n m : ℕ) (γ : ℝ) : coreScalar θ n m γ = primeScalar n m γ := by
  simp only [coreScalar, primeScalar, coreStep_eq θ hθ]

/-- One equal-weight atom per actual zero occurrence; the empty-sample
convention agrees with the original joint law. -/
def coreJointLaw (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
    (θ : ℕ → ℝ) (n m : ℕ) (T : ℝ) (order : RowOrder) :
    ProbabilityMeasure (ℝ × C(K, ℝ)) := by
  classical
  let obs := fun γ => (coreScalar θ n m γ, coreField K θ n m γ order)
  by_cases h : Nonempty (ActualZeroOrdinate.Copies T)
  · letI := h
    let p := (PMF.uniformOfFintype (ActualZeroOrdinate.Copies T)).map
      (fun c => obs (ActualZeroOrdinate.copyOrdinate T c))
    exact ⟨p.toMeasure, inferInstance⟩
  · exact ⟨Measure.dirac (obs 0), inferInstance⟩

theorem coreJointLaw_eq (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
    (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j) (n m : ℕ) (T : ℝ) (order : RowOrder) :
    coreJointLaw K θ n m T order = jointLaw K n m T order := by
  unfold coreJointLaw jointLaw
  simp only [coreScalar_eq θ hθ, coreField_eq K θ hθ]

end RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
