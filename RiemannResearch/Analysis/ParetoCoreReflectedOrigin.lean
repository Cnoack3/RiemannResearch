import RiemannResearch.Analysis.ParetoCoreMarkedPassage
import RiemannResearch.Analysis.ReflectedPassagePrimeRows

/-!
# The same fixed-zero criterion in positive Pareto core coordinates

The recovered reflected rows preserve the original signed raw passage at
the origin. Hence they preserve its critical-line cap, the growth signal
of each fixed off-line label, and the existing RH-equivalent cofinal bound.
The prime-row visibility theorem is already proved from the prime number
theorem in `ReflectedPassagePrimeRows`.

The final theorem transports an upper-bound obligation; it does not prove
that bound. Weak Airy convergence alone supplies no such upper estimate.
Occupation weights may change with the cutoff, provided every coordinate
used for recovery has positive weight.
-/

noncomputable section
open Set Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
open SharedArray

/-- The signed raw reflected passage from 0 to 1 in recovered coordinates,
with the original normalization by the square root of the mesh count. -/
def coreReflectedOrigin (θ : ℕ → ℝ) (order : RowOrder) (n m : ℕ)
    (d γ : ℝ) : ℝ :=
  passage (coreMarkedRows θ .pareto n m d γ order) 0 1 / Real.sqrt m

theorem coreReflectedOrigin_eq (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (order : RowOrder) (n m : ℕ) (d γ : ℝ) :
    coreReflectedOrigin θ order n m d γ = reflectedOrigin order n m d γ := by
  rw [coreReflectedOrigin, coreMarkedRows_eq θ hθ]
  rfl

/-- This detector is the origin of the same recovered centered field,
with its edge centering and mesh normalization recorded exactly. -/
theorem coreMarkedObservation_origin (K : Set (ℝ × ℝ)) (h0 : (0, 0) ∈ K)
    (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j) (order : RowOrder)
    (T : ℝ) (ρ : ℂ) (hm : 0 < mesh T) :
    coreMarkedObservation K θ .pareto order T ρ ⟨(0, 0), h0⟩ =
      (rows T : ℝ)^(1/6 : ℝ) *
        (coreReflectedOrigin θ order (rows T) (mesh T) (ρ.re-1/2) ρ.im *
          Real.sqrt (mesh T) - 2 * Real.sqrt (rows T)) := by
  rw [coreMarkedObservation_eq K θ hθ, coreReflectedOrigin_eq θ hθ]
  exact field_origin_reflected order (rows T) (mesh T) hm (ρ.re-1/2) ρ.im

/-- Critical-line labels satisfy the same deterministic cap, at every
positive finite size and with no probabilistic hypothesis. -/
theorem coreReflectedOrigin_critical (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (order : RowOrder) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (γ : ℝ) :
    |coreReflectedOrigin θ order n m 0 γ| ≤ Real.sqrt 2 := by
  rw [coreReflectedOrigin_eq θ hθ]
  exact reflectedOrigin_critical order hn hm γ

/-- Positive occupation schedules preserve the signal of each fixed
off-line ordinate even when the weights change with the row count. -/
theorem coreReflectedOrigin_diverges (θ : ℕ → ℕ → ℝ)
    (hθ : ∀ n j, 0 < θ n j) (order : RowOrder)
    {d γ : ℝ} (hd : d ≠ 0) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => coreReflectedOrigin (θ n) order n (n^3) d γ)
      atTop atTop := by
  have he : (fun n : ℕ => coreReflectedOrigin (θ n) order n (n^3) d γ) =
      (fun n : ℕ => reflectedOrigin order n (n^3) d γ) := by
    funext n
    exact coreReflectedOrigin_eq (θ n) (hθ n) order n (n^3) d γ
  rw [he]
  exact reflectedOrigin_diverges reflectedRowVisibility order hd hγ

/-- Arbitrary finite label weights and positive-part thresholds are
preserved exactly. No averaging or absolute-value relaxation is used. -/
theorem coreReflectedOrigin_weighted_excess_eq (θ : ℕ → ℝ)
    (hθ : ∀ j, 0 < θ j) (order : RowOrder) (n m : ℕ)
    (labels : Finset ℂ) (w : ℂ → ℝ) (a : ℝ) :
    (∑ ρ ∈ labels, w ρ * max 0
      (coreReflectedOrigin θ order n m (ρ.re - 1/2) ρ.im - a)) =
    ∑ ρ ∈ labels, w ρ * max 0
      (reflectedOrigin order n m (ρ.re - 1/2) ρ.im - a) := by
  apply Finset.sum_congr rfl
  intro ρ _
  rw [coreReflectedOrigin_eq θ hθ]

/-- The original cumulative criterion, expressed entirely through the
recovered reflected rows at the same zero labels and the same cubic clock. -/
def CoreCofinalReflectedOriginBound (θ : ℝ → ℕ → ℝ) (order : RowOrder) : Prop :=
  ∃ B : ℝ, ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ ∀ ρ ∈ ActualZeroOrdinate.cutoff T,
    coreReflectedOrigin (θ T) order (rows T) (mesh T) (ρ.re-1/2) ρ.im ≤ B

theorem coreCofinalReflectedOriginBound_iff_native (θ : ℝ → ℕ → ℝ)
    (hθ : ∀ T j, 0 < θ T j) (order : RowOrder) :
    CoreCofinalReflectedOriginBound θ order ↔ CofinalReflectedOriginBound order := by
  have he (T : ℝ) (ρ : ℂ) :
      coreReflectedOrigin (θ T) order (rows T) (mesh T) (ρ.re-1/2) ρ.im =
      reflectedOrigin order (rows T) (mesh T) (ρ.re-1/2) ρ.im :=
    coreReflectedOrigin_eq (θ T) (hθ T) order (rows T) (mesh T) _ _
  simp only [CoreCofinalReflectedOriginBound, CofinalReflectedOriginBound, he]

/-- Exact transport of the existing RH equivalence. Establishing the
cofinal upper bound remains the substantive quantitative obligation. -/
theorem coreCofinalReflectedOriginBound_iff_RH (θ : ℝ → ℕ → ℝ)
    (hθ : ∀ T j, 0 < θ T j) (order : RowOrder) :
    CoreCofinalReflectedOriginBound θ order ↔ RiemannHypothesis :=
  (coreCofinalReflectedOriginBound_iff_native θ hθ order).trans
    (cofinalReflectedOriginBound_iff_RH order)

end RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
