import RiemannResearch.RH.CenteredMeanTwoSeedConverse
import RiemannResearch.RH.ThresholdTwoSeedEquivalence
import RiemannResearch.RH.ResidueClosureDensity

/-! # Full legal projection on the Pareto space under RH

The density theorem already in CenteredMeanTwoSeedConverse suffices for
every Hilbert vector, with either all legal seeds or the two seeds 2 and 3.
This statement concerns the closed span. It says nothing about the rate at
which any sequence of finite-dimensional projections approaches that span.
-/
noncomputable section
namespace RiemannResearch.RH.Pareto
open PrimePowerSchur.CenteredMeanSnake CoefficientStabilization

theorem full_legal_of_RH (rh : RiemannHypothesis) :
    hilbertLegalClosure {n : ℕ | 0 < n} = ⊤ :=
  positiveResidueDensityFromRH rh

theorem full_two_seed_of_RH (rh : RiemannHypothesis) :
    hilbertLegalClosure {2, 3} = ⊤ :=
  (riemannHypothesis_iff_twoSeed_density_of_density_from_rh
    positiveResidueDensityFromRH).mp rh

theorem closedSpace_top_of_RH (rh : RiemannHypothesis) : closedSpace = ⊤ :=
  closedSpace_eq_top_iff_one_mem.mpr (BaezDuarte.naturalApproximation_iff_one_mem.mp
    (riemannHypothesis_iff_naturalApproximation.mp rh))

local instance legalProjectionExists (A : Set ℕ) :
    (hilbertLegalClosure A).HasOrthogonalProjection := by
  have : CompleteSpace (hilbertLegalClosure A) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

theorem full_projection_of_RH (rh : RiemannHypothesis) (v : ThresholdHilbert) :
    (hilbertLegalClosure {n : ℕ | 0 < n}).starProjection v = v := by
  apply Submodule.starProjection_eq_self_iff.mpr
  rw [full_legal_of_RH rh]
  trivial

theorem full_residual_of_RH (rh : RiemannHypothesis) (v : ThresholdHilbert) :
    v - (hilbertLegalClosure {n : ℕ | 0 < n}).starProjection v = 0 := by
  rw [full_projection_of_RH rh, sub_self]

theorem two_seed_residual_of_RH (rh : RiemannHypothesis) (v : ThresholdHilbert) :
    v - (hilbertLegalClosure {2, 3}).starProjection v = 0 := by
  apply sub_eq_zero.mpr
  symm
  apply Submodule.starProjection_eq_self_iff.mpr
  rw [full_two_seed_of_RH rh]
  trivial

/-- No condition on the two rows, the cutoff, the signs or the pair mask. -/
theorem full_residual_sum_of_RH (rh : RiemannHypothesis)
    {ι : Type*} (s : Finset ι) (x y : ι → ThresholdHilbert) (w : ι → ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, w i j *
      inner ℝ (x i - (hilbertLegalClosure {n : ℕ | 0 < n}).starProjection (x i))
        (y j - (hilbertLegalClosure {n : ℕ | 0 < n}).starProjection (y j)) = 0 := by
  simp [full_residual_of_RH rh]

end RiemannResearch.RH.Pareto
