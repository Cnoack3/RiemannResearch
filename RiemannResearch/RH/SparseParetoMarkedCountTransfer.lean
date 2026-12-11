import RiemannResearch.RH.SparseParetoMarkedTotalVariation
import RiemannResearch.RH.SparseParetoSelectedCountLaw

/-!
# Transferring the global selected-count limit to horizontal marking

Cardinality is an observable on the finite space of labelled zero subsets.
The discrepancy of each count atom is bounded by the event total variation
on that space. The limit is a probability law on the naturals, so discrete
Scheffé convergence gives convergence of the full count distribution.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
open OccupationLaw
open RiemannResearch.Analysis.ActualZeroOrdinate (Copies)

def markedCountLaw (N : ℕ) (T u : ℝ) : PMF ℕ :=
  (markedSubsetLaw N T u).map Finset.card

open scoped Classical in
def cardinalityEvent (T : ℝ) (k : ℕ) : Finset (Finset (Copies T)) :=
  Finset.univ.filter fun s => k = s.card

private theorem cardinality_mass {T : ℝ} (p : PMF (Finset (Copies T))) (k : ℕ) :
    (p.map Finset.card k).toReal = ∑ s ∈ cardinalityEvent T k, (p s).toReal := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum, cardinalityEvent, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro s _
    split <;> simp_all
  · intro s _
    split <;> simp [PMF.apply_ne_top]

theorem countAtomGap_eq_eventGap (N : ℕ) (T u : ℝ) (k : ℕ) :
    (selectedCountLaw N T k).toReal - (markedCountLaw N T u k).toReal =
      labelEventGap N T u (cardinalityEvent T k) := by
  rw [selectedCountLaw, markedCountLaw, cardinality_mass, cardinality_mass, labelEventGap]

theorem countAtomGap_le_labelTV (N : ℕ) (T u : ℝ) (k : ℕ) :
    |(selectedCountLaw N T k).toReal - (markedCountLaw N T u k).toReal| ≤
      markedLabelTV N T u := by
  rw [countAtomGap_eq_eventGap]
  exact labelEventGap_le_TV _ _ _ _

variable {L : Measure (Measure ℝ)} (hL : GlobalLaw sparseOccupation sparseOccupation_bounds L)

theorem markedCountLaw_atom_tendsto {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop)
    (u : ℝ) (k : ℕ) :
    Tendsto (fun T => (markedCountLaw (rank T) T u k).toReal) atTop
      (𝓝 ((globalSelectionCount hL k).toReal)) := by
  have h := (selectedCountLaw_atom_tendsto hL hr k).sub
    (labelEventGap_tendsto_zero rank u (fun T => cardinalityEvent T k))
  simpa only [← countAtomGap_eq_eventGap, sub_sub_cancel, sub_zero] using h

theorem markedCountLaw_totalVariation_tendsto {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop)
    (u : ℝ) :
    Tendsto (fun T => (1 / 2 : ℝ) * ∑' k,
      |(markedCountLaw (rank T) T u k).toReal - (globalSelectionCount hL k).toReal|)
      atTop (𝓝 0) :=
  pmf_totalVariation_tendsto_of_atoms (fun T => markedCountLaw (rank T) T u)
    (globalSelectionCount hL) (markedCountLaw_atom_tendsto hL hr u)

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
