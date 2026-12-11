import RiemannResearch.RH.ParetoLCMFirstSiteRecovery
import RiemannResearch.RH.ParetoLCMFixedWitness

/-! # Vanishing fixed-window energy of the running-LCM first-site residuals

The estimate applies to strongly converging physical witnesses even when the
center moves. Paired with the growing-band recovery lemma, it locates the
energy of the finite first-site witnesses. It supplies no upper or lower
bound on the trace of the full reduced-Palm-minus-legal projection.
-/
noncomputable section
open Filter MeasureTheory FourierTransform Set
open scoped Topology
namespace RiemannResearch.RH.Pareto.SparseComposite
open CoefficientStabilization

theorem strongPhysical_windowEnergy_tendsto_zero
    {f : ℕ → ThresholdHilbert} {v : ThresholdHilbert} (hf : Tendsto f atTop (𝓝 v))
    (c : ℕ → ℝ) {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    Tendsto (fun j => ∫ ξ in lcmFourierWindow j (c j) W, ‖paretoMellinLogFourier (f j) ξ‖ ^ 2)
      atTop (𝓝 0) := by
  let u := fun j => paretoMellinLogFourier (f j)
  let z := paretoMellinLogFourier v
  have hu : Tendsto u atTop (𝓝 z) :=
    ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto _).comp
      ((paretoMellinLogIsometry.continuous.tendsto v).comp hf)
  let S := fun j => lcmFourierWindow j (c j) W
  let E (h : Lp ℂ 2 (volume : Measure ℝ)) (j : ℕ) := ∫ ξ in S j, ‖h ξ‖ ^ 2
  have eh (j : ℕ) : E (u j) j ≤ 2 * ‖u j-z‖ ^ 2 + 2 * E z j := by
    let T := LpToLpRestrictCLM ℝ ℂ ℂ volume 2 (S j)
    have et (h : Lp ℂ 2 (volume : Measure ℝ)) : E h j = ‖T h‖ ^ 2 :=
      bandEnergy_eq_restriction (S j) h
    rw [et, et]
    have hb : ‖T (u j-z)‖ ≤ ‖u j-z‖ := norm_Lp_toLp_restrict_le (S j) (u j-z)
    have ht := norm_add_le (T (u j-z)) (T z)
    rw [← map_add, sub_add_cancel] at ht
    have hsum : ‖T (u j)‖ ≤ ‖u j-z‖ + ‖T z‖ := by linarith only [ht, hb]
    have h0 := norm_nonneg (u j-z)
    have h1 := norm_nonneg (T z)
    nlinarith [sq_nonneg (‖u j-z‖ - ‖T z‖), norm_nonneg (T (u j)),
      mul_self_le_mul_self (norm_nonneg (T (u j))) hsum]
  have hv : Tendsto (E z) atTop (𝓝 0) := fixedPhysical_windowEnergy_tendsto_zero v c hsub
  have hd : Tendsto (fun j => ‖u j-z‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hu.sub (tendsto_const_nhds (x := z))).norm.pow 2
  have hupper := (hd.const_mul 2).add (hv.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hupper)
    (fun j => integral_nonneg fun ξ => sq_nonneg _) eh

/-- The actual finite first-site residuals have vanishing energy on each
bounded unfolded window, without assuming RH or simplicity. -/
theorem lcmFirstSiteResidual_fixedBand_vanishes (c : ℕ → ℝ) {W : Set ℝ} {R : ℝ}
    (hsub : W ⊆ Icc (-R) R) :
    Tendsto (fun j => ∫ ξ in lcmFourierWindow j (c j) W,
      ‖paretoMellinLogFourier (lcmFirstSiteResidual j) ξ‖ ^ 2) atTop (𝓝 0) :=
  strongPhysical_windowEnergy_tendsto_zero (v := paretoPointHilbert 0 -
    closedSpace.starProjection (paretoPointHilbert 0))
    (tendsto_const_nhds.sub (lcmPhysicalLegalProjection_tendsto _)) c hsub

end RiemannResearch.RH.Pareto.SparseComposite
