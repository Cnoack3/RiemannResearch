import RiemannResearch.Analysis.ParetoCorePassage
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import RiemannResearch.Analysis.SharedPrimeArrayPassage

/-!
# Exact preservation of the horizontal marks in Pareto core passage

Source: the user's three-track prime passage construction. The finite core
reconstruction preserves the reflected `cosh` amplitude and the signed
exponential amplitude, as well as the orbit reward. All three fields retain
the same complex zero label, prime allocation, clock and endpoint pairs.
No first-moment conclusion is inferred from a weak Airy limit.
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
open SharedArray

/-- Only the phase coordinate is reconstructed; the actual horizontal mark
is retained in its original signed or reflected amplitude. -/
def coreMarkedStep (θ : ℕ → ℝ) (v : View) (m j r : ℕ) (d γ : ℝ) : ℝ :=
  v.amplitude (d * logCell m j r) * coreStep θ m j r γ

theorem coreMarkedStep_eq (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (v : View) (m j r : ℕ) (d γ : ℝ) :
    coreMarkedStep θ v m j r d γ = SharedArray.step v m j r d γ := by
  simp only [coreMarkedStep, SharedArray.step, coreStep_eq θ hθ]

def coreMarkedRows (θ : ℕ → ℝ) (v : View) (n m : ℕ) (d γ : ℝ)
    (order : RowOrder) : Fin n → ℝ → ℝ :=
  Cells.row m (fun j : Fin n => fun r =>
    coreMarkedStep θ v m (order.index j) r d γ)

theorem coreMarkedRows_eq (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (v : View) (n m : ℕ) (d γ : ℝ) (order : RowOrder) :
    coreMarkedRows θ v n m d γ order =
      fun j : Fin n => SharedArray.row v m d γ (order.index j) := by
  funext j x
  change (∑ r ∈ Finset.range (3 * m),
      coreMarkedStep θ v m (order.index j) r d γ * Cells.overlap m r x) / Real.sqrt m =
    (∑ r ∈ Finset.range (3 * m),
      SharedArray.step v m (order.index j) r d γ * Cells.overlap m r x) / Real.sqrt m
  simp_rw [coreMarkedStep_eq θ hθ]

/-- Every marked path score, before maximization, remains exact. -/
theorem coreMarkedScore_eq (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (v : View) (n m : ℕ) (d γ : ℝ) (order : RowOrder) (a b : ℝ)
    (s : Fin (n + 1) → unitInterval) :
    score (coreMarkedRows θ v n m d γ order) a b s =
      score (fun j : Fin n => SharedArray.row v m d γ (order.index j)) a b s := by
  rw [coreMarkedRows_eq θ hθ]

/-- Original cubic observation at the same complex occurrence label. -/
def coreMarkedObservation (K : Set (ℝ × ℝ)) (θ : ℕ → ℝ)
    (v : View) (order : RowOrder) (T : ℝ) (ρ : ℂ) : C(K, ℝ) :=
  Cells.endpointField K (mesh T) (fun j : Fin (rows T) => fun r =>
    coreMarkedStep θ v (mesh T) (order.index j) r (ρ.re - 1 / 2) ρ.im)

theorem coreMarkedObservation_eq (K : Set (ℝ × ℝ)) (θ : ℕ → ℝ)
    (hθ : ∀ j, 0 < θ j) (v : View) (order : RowOrder) (T : ℝ) (ρ : ℂ) :
    coreMarkedObservation K θ v order T ρ = observation K v order T ρ := by
  have he : (fun j : Fin (rows T) => fun r =>
      coreMarkedStep θ v (mesh T) (order.index j) r (ρ.re - 1 / 2) ρ.im) =
      (fun j : Fin (rows T) => fun r =>
        SharedArray.step v (mesh T) (order.index j) r (ρ.re - 1 / 2) ρ.im) := by
    funext j r
    exact coreMarkedStep_eq θ hθ v (mesh T) (order.index j) r _ _
  refine (congrArg (Cells.endpointField K (mesh T)) he).trans ?_
  ext z
  rfl

/-- The complete signed field difference is preserved, with no error discarded. -/
theorem coreMarkedObservation_difference (K : Set (ℝ × ℝ)) (θ : ℕ → ℝ)
    (hθ : ∀ j, 0 < θ j) (v w : View) (order : RowOrder) (T : ℝ) (ρ : ℂ) :
    coreMarkedObservation K θ v order T ρ - coreMarkedObservation K θ w order T ρ =
      observation K v order T ρ - observation K w order T ρ := by
  rw [coreMarkedObservation_eq K θ hθ, coreMarkedObservation_eq K θ hθ]

def coreThree (K : Set (ℝ × ℝ)) (θ : ℕ → ℝ) (order : RowOrder)
    (T : ℝ) (ρ : ℂ) : Triple K :=
  (coreMarkedObservation K θ .pareto order T ρ,
    coreMarkedObservation K θ .orbit order T ρ,
    coreMarkedObservation K θ .ingham order T ρ)

theorem coreThree_eq (K : Set (ℝ × ℝ)) (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (order : RowOrder) (T : ℝ) (ρ : ℂ) :
    coreThree K θ order T ρ = three K order T ρ := by
  simp only [coreThree, three, coreMarkedObservation_eq K θ hθ]

theorem coreThreeLaw_eq (K : Set (ℝ × ℝ)) [MeasurableSpace C(K, ℝ)]
    (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j) (order : RowOrder) (T : ℝ) :
    sampleLaw T (coreThree K θ order T) = sampleLaw T (three K order T) := by
  congr 1
  funext ρ
  exact coreThree_eq K θ hθ order T ρ

end RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
