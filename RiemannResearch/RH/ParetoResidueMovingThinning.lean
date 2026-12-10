import RiemannResearch.RH.ParetoResidueWindowFredholm
import RiemannResearch.Probability.VaryingThinning

/-!
# A moving critical-zero test of legal Palm convergence

Source: the DPP Atlas, “Single-thinning criterion and kernel error”.
The comparison is between the ordinary legal law and the auxiliary reduced
Palm law. The normalized count statistic permits stage-dependent thinnings
arbitrarily close to zero.
-/

noncomputable section
open Filter MeasureTheory Matrix Set
open scoped BigOperators Topology ComplexOrder ENNReal
namespace RiemannResearch.RH.Pareto.ResidueMellin
open ProbabilityTheory.ContinuousProjectionDPP

theorem moving_legalPalm_limit_iff_normalized_thinning {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {c : ℕ → ℝ}
    (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((N j : ℝ) + 1)) atTop (𝓝 0))
    (hz : ∀ᶠ j in atTop, riemannZeta (MellinFrequency.criticalPoint (c j)) = 0)
    {W : Set ℝ} (hW : MeasurableSet W) {R : ℝ} (hsub : W ⊆ Icc (-R) R)
    {q : ℕ → ℝ} {b : ℝ} (hb : b < 1) (hq : ∀ᶠ j in atTop, 0 < q j ∧ q j ≤ b) :
    Tendsto (fun j => RiemannResearch.Analysis.HilbertNuclear.traceNorm
      (residueSpatial (N j) (c j) (complexLegalClassSpace (N j)) hsub -
        residuePalmSineSpatial hsub)) atTop (𝓝 0) ↔
    Tendsto (fun j => ((∫ x, (1-q j)^windowCount W x
        ∂actualClassLaw (N j) (c j) (complexLegalClassSpace (N j))) -
      ∫ x, (1-q j)^windowCount W x ∂actualClassLaw (N j) (c j) (palmClassSpace (N j) (c j))) /
        q j) atTop (𝓝 0) := by
  let A := fun j => classWindowRepresentative (N j) (c j) W (complexLegalClassSpace (N j))
  let Q := fun j => classWindowRepresentative (N j) (c j) W (palmClassSpace (N j) (c j))
  let s := ∫ x in W, 1 - Real.sinc (Real.pi * x) ^ 2
  have htrace : Tendsto (fun j => RHLinalg.rtrace (Q j)) atTop (𝓝 s) := by
    change Tendsto (fun j => (classWindowRepresentative (N j) (c j) W
      (palmClassSpace (N j) (c j))).trace.re) atTop (𝓝 s)
    simpa only [actualPalmWindow_trace, s] using
      unfoldedPalm_slowCenter_set_trace_tendsto N hN c hc W hW hsub
  have hbound := htrace.eventually (gt_mem_nhds (lt_add_one s))
  have hm := RiemannResearch.WindowComparison.normalized_thinning_tendsto_iff
    (A := A) (Q := Q) (q := q) (C := s+1) hb (by
      filter_upwards [hz, hq, hbound] with j hj hqj htr
      exact ⟨classWindowRepresentative_pos _ _ _ _, classWindowRepresentative_pos _ _ _ _,
        actualLegalWindow_le_reducedPalm _ _ hj W, actualClassWindowRepresentative_contraction _ _ hW _,
        hqj.1, hqj.2, htr.le⟩)
  refine (legalPalm_spatial_limit_iff_deficit hN hc hz hW hsub).trans ?_
  simpa only [A, Q, actualClassLaw_thinnedVoidDet _ _ hW, actualLegalPalm_rtrace_gap_eq_setIntegral]
    using hm.symm

end RiemannResearch.RH.Pareto.ResidueMellin
