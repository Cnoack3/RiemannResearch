import RiemannResearch.Analysis.PrimeShiftOrdinateSpacing
import RiemannResearch.Analysis.PrimeShiftPoissonMarks
import RiemannResearch.Analysis.PrimeShiftRigidity
import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.Analysis.PrimorialProjectionGRH
import RiemannResearch.Analysis.PrimorialProjection
import Lean.Elab.Tactic.Omega

/-! Simultaneous ordinate and prime Poisson readout, following the user’s modular map. -/
noncomputable section
open Finset Zeta23 RiemannResearch.NumberTheory.GRHProgressions
namespace RiemannResearch.Analysis.PrimeShift

open Filter
open OrdinateSpacing PoissonMarks

theorem joint_encoding (rh : RiemannHypothesis) (grh : Goldbach.GRH) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      (∀ (X q : ℕ) [NeZero q], 2 ≤ X → ∀ h : ℕ, h ≤ X →
        PrimorialProjection.AP X q (fun n => mass (n+h)) (h : ZMod q)
          (PrimorialProjection.progressionBudget c X q)) ∧
      ∀ᶠ X : ℕ in atTop,
        (∀ n : ℕ, 1 < n → n+2 ≤ X →
          (3 / 4 < pairCode (A * X * Real.log X) n ↔ mark n * mark (n+2) = 1)) ∧
        (∑ n ∈ pairs (A * X * Real.log X) X, atom X n) = probe X := by
  obtain ⟨A,hA,he⟩ := pairs_eq rh
  obtain ⟨c,hc,hg⟩ := modular_grh grh
  refine ⟨A,c,hA,hc,hg,?_⟩
  filter_upwards [he] with X hX
  refine ⟨?_, by rw [hX, probe_eq]⟩
  intro n hn hu
  have h := Finset.ext_iff.mp hX n
  rw [pairs, mem_filter, mem_Icc, mem_starts] at h
  rw [mark_pair hn]
  by_cases ht : Twin n
  · exact iff_of_true (h.mpr ⟨ht,hu⟩).2 (by simp [ht])
  · exact iff_of_false (fun hv => ht (h.mp ⟨⟨hn,by omega⟩,hv⟩).1) (by simp [ht])

end RiemannResearch.Analysis.PrimeShift
