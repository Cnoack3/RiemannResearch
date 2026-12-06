import RiemannResearch.RH.QFullDivisorProjection
import RiemannResearch.RH.QCRTScreenedCoordinates
import RiemannResearch.RH.ParetoPrimePalmMovingCenter
import RiemannResearch.NumberTheory.DivisorRankPairBudget
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Exact legal dimension and Palm obstructions on a composite LCM tower

The stage is the full physical Pareto span. The moving-center trace is for the
auxiliary reduced kernel. The occurrence-pair budget is for the rank of the
actual legal stage. Neither measure is identified with zeta's gap measure.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.RH.QFullDivisorProjection
open QSquarefreeLatticePackets QParetoEquivalence ZetaTwoHilbert

/-- Exact rank in the complete Pareto metric for every positive period. -/
theorem paretoStage_finrank_eq_divisors (L : ℕ+) :
    Module.finrank ℝ (paretoStage L) = (L : ℕ).divisors.card - 1 := by
  classical
  have hstage : divisorStage (L : ℕ) = QCRTFiniteCollocation.trialSpace (L : ℕ) := by
    unfold divisorStage QCRTFiniteCollocation.trialSpace
    congr 1
    ext x
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d, Nat.mem_divisors.mpr ⟨hd, L.ne_zero⟩, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d, Nat.dvd_of_mem_divisors hd, rfl⟩
  have hdim := finrank_span_eq_card (QCRTScreenedCoordinates.old_independent (L : ℕ))
  rw [QCRTScreenedCoordinates.old_span] at hdim
  have h1 : 1 ∈ (L : ℕ).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, L.ne_zero⟩
  calc
    Module.finrank ℝ (paretoStage L) = Module.finrank ℝ (divisorStage (L : ℕ)) :=
      LinearEquiv.finrank_map_eq _ _
    _ = Fintype.card (QCRTScreenedCoordinates.Old (L : ℕ)) := hstage ▸ hdim
    _ = (L : ℕ).divisors.card - 1 := by
      change Fintype.card ↥((L : ℕ).divisors.erase 1) = _
      rw [Fintype.card_coe, Finset.card_erase_of_mem h1]

/-- Starting at four keeps every period composite. -/
def compositePeriod (j : ℕ) : ℕ+ := lcmPeriod (j + 4)

theorem compositePeriod_dvd_of_le {j d : ℕ} (hd : 0 < d) (hj : d ≤ j + 4) :
    d ∣ (compositePeriod j : ℕ) := by
  change d ∣ (Finset.Icc 1 (j+4)).lcm id
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hd, hj⟩)

theorem compositePeriod_not_prime (j : ℕ) : ¬ (compositePeriod j : ℕ).Prime := by
  intro hp
  have h4 := compositePeriod_dvd_of_le (j := j) (d := 4) (by decide) (by omega)
  rcases (Nat.dvd_prime hp).mp h4 with h | h
  · omega
  · rw [← h] at hp
    exact (by decide : ¬ Nat.Prime 4) hp

theorem compositePeriod_nested {i j : ℕ} (h : i ≤ j) :
    (compositePeriod i : ℕ) ∣ (compositePeriod j : ℕ) :=
  lcmPeriod_nested (Nat.add_le_add_right h 4)

theorem compositePeriod_exhausts (d : ℕ) (hd : 0 < d) :
    ∀ᶠ j in atTop, d ∣ (compositePeriod j : ℕ) := by
  filter_upwards [eventually_ge_atTop d] with j hj
  exact compositePeriod_dvd_of_le hd (by omega)

/-- The j+3 nontrivial divisors 2 through j+4 all occur. -/
theorem compositePeriod_rank_lower (j : ℕ) :
    j + 3 ≤ Module.finrank ℝ (paretoStage (compositePeriod j)) := by
  rw [paretoStage_finrank_eq_divisors]
  have hsub : Finset.Icc 1 (j+4) ⊆ (compositePeriod j : ℕ).divisors := by
    intro d hd
    have h := Finset.mem_Icc.mp hd
    exact Nat.mem_divisors.mpr ⟨compositePeriod_dvd_of_le h.1 h.2, (compositePeriod j).ne_zero⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

theorem compositePeriod_rank_tendsto :
    Tendsto (fun j => Module.finrank ℝ (paretoStage (compositePeriod j))) atTop atTop :=
  tendsto_atTop_mono (fun j => (Nat.le_add_right j 3).trans (compositePeriod_rank_lower j))
    tendsto_id

def compositeIndex (j : ℕ) := (compositePeriod j : ℕ) - 1

theorem compositePeriod_ge (j : ℕ) : j+4 ≤ (compositePeriod j : ℕ) :=
  Nat.le_of_dvd (compositePeriod j).pos (compositePeriod_dvd_of_le (by omega) le_rfl)

theorem compositeIndex_tendsto : Tendsto compositeIndex atTop atTop :=
  tendsto_atTop_mono (fun j => by dsimp [compositeIndex]; have := compositePeriod_ge j; omega)
    tendsto_id

open Pareto.ResidueMellin

/-- On the very same composite tower the fixed-center auxiliary trace has the
reduced sine limit, while every comparable-center auxiliary trace vanishes. -/
theorem compositePeriod_auxiliary_traces (c : ℝ) (t : ℕ → ℝ)
    (ht : ∀ᶠ j in atTop, (compositeIndex j : ℝ) ≤ t j ∧ t j ≤ 2 * (compositeIndex j : ℝ))
    (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun j => ∫ x in Set.Ioc a b,
      (palmAtOrigin (unfoldedResidueKernel (compositeIndex j) c) x x).re)
      atTop (𝓝 (∫ x in Set.Ioc a b, 1 - Real.sinc (Real.pi * x) ^ 2)) ∧
    Tendsto (fun j => ∫ x in a..b,
      (palmAtOrigin (unfoldedResidueKernel (compositeIndex j) (t j)) x x).re) atTop (𝓝 0) := by
  refine ⟨unfoldedPalm_set_trace_tendsto _ compositeIndex_tendsto ?_ c _ measurableSet_Ioc
    Set.Ioc_subset_Icc_self,
    unfoldedPalm_trace_comparableCenter_tendsto_zero _ compositeIndex_tendsto t ht a b hab⟩
  intro j
  dsimp [compositeIndex]
  have := compositePeriod_ge j
  omega

/-- No unweighted selection of pairs of legal particles on this tower can
have positive limiting pair mass at the physical height equal to its period. -/
theorem compositePeriod_selected_pairs_tendsto_zero
    (S : ∀ j, Finset (Fin (Module.finrank ℝ (paretoStage (compositePeriod j))) ×
      Fin (Module.finrank ℝ (paretoStage (compositePeriod j))))) :
    Tendsto (fun j => ((S j).card : ℝ) /
      ((compositePeriod j : ℝ) * Real.log (compositePeriod j : ℝ) / (2 * Real.pi)))
      atTop (𝓝 0) := by
  apply RiemannResearch.NumberTheory.DivisorRankPairBudget.selected_pairs_tendsto_zero
    (L := fun j => (compositePeriod j : ℕ)) (k := 1) S
  · intro j
    rw [paretoStage_finrank_eq_divisors]
    omega
  · exact tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun j => (Nat.le_add_right j 4).trans (compositePeriod_ge j)) tendsto_id)
  · decide
  · exact Eventually.of_forall fun j => ⟨(compositePeriod j).ne_zero, by simp⟩

end RiemannResearch.RH.QFullDivisorProjection
