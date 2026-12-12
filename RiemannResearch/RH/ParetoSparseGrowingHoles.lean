import RiemannResearch.RH.ParetoSparseCompositeTower
import RiemannResearch.RH.ParetoPrimeCriticalPalmHoleGap
import RiemannResearch.RH.ParetoResiduePalmUniform
import RiemannResearch.RH.ParetoPrimePalmMovingCenter
import RiemannResearch.RH.ParetoLegalCriticalPalmTrace
import RiemannResearch.Probability.ContinuousProjectionGenerating
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Growing-window separation on the sparse composite tower

The legal estimate uses the full growing interval. For the reduced Palm
law it suffices first to use a large fixed subinterval, then let the
tower index grow. No uniform-in-radius sine approximation is required.
-/

noncomputable section
open MeasureTheory Filter Set Matrix RHLinalg
open scoped Topology ComplexOrder BigOperators
namespace RiemannResearch.RH.Pareto.SparseComposite
open ResidueMellin QFullDivisorProjection
open ProbabilityTheory.ContinuousProjectionDPP (windowCount)

theorem legal_trace_growing (c R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hsmall : Tendsto (fun j => R j * tolerance j) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in Icc (-R j) (R j), legalQuotientDiagonal (index j) (c j) x)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, hR.eventually_ge_atTop 0,
    hsmall.eventually (Iio_mem_nhds (half_pos hε))] with j hj hr he
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  rw [Real.dist_eq, sub_zero]
  have h := legal_trace_succ k (c (k+1))
    (measurableSet_Icc (a := -R (k+1)) (b := R (k+1))) isCompact_Icc.measure_lt_top.ne
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ R (k+1) - -R (k+1))] at h
  change R (k+1) * tolerance (k+1) < ε/2 at he
  exact h.trans_lt (by linarith)

private theorem sine_mass_lower {M : ℝ} (hM : 1 ≤ M) :
    (M-1) * (1/2) ≤ ∫ x in Icc 1 M, 1 - Real.sinc (Real.pi*x)^2 := by
  have hi : IntegrableOn (fun x => 1 - Real.sinc (Real.pi*x)^2) (Icc 1 M) :=
    (show Continuous (fun x => 1 - Real.sinc (Real.pi*x)^2) by
      fun_prop).continuousOn.integrableOn_Icc
  calc
    _ = ∫ _ in Icc (1:ℝ) M, (1/2:ℝ) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hM)]
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        hi measurableSet_Icc
      intro x hx
      have ht : 2 ≤ Real.pi*x := by nlinarith [Real.pi_gt_three, hx.1]
      have he : |Real.sinc (Real.pi*x)| ≤ 1/2 := by
        rw [Real.sinc_of_ne_zero (by linarith), abs_div, abs_of_pos (by linarith : 0 < Real.pi*x),
          div_le_iff₀ (by linarith : 0 < Real.pi*x)]
        linarith [Real.abs_sin_le_one (Real.pi*x)]
      nlinarith [sq_abs (Real.sinc (Real.pi*x)),abs_nonneg (Real.sinc (Real.pi*x))]

/-- Comparison of actual void events, valid even when the two class spaces
have different dimensions. -/
private theorem hole_antitone (N : ℕ) (c : ℝ) (S : Submodule ℂ (ClassFiber N))
    {I J : Set ℝ} (h : I ⊆ J) :
    (actualClassLaw N c S).real {x | windowCount J x = 0} ≤
      (actualClassLaw N c S).real {x | windowCount I x = 0} := by
  classical
  let _ : IsProbabilityMeasure (actualClassLaw N c S) := actualClassLaw_probability N c S
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change windowCount J x = 0 at hx
  change windowCount I x = 0
  refine Nat.eq_zero_of_le_zero (le_trans ?_ hx.le)
  unfold windowCount
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hi).2⟩

theorem actual_growing_hole_gap (c R : ℕ → ℝ)
    (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((index j : ℝ) + 1)) atTop (𝓝 0))
    (hR : Tendsto R atTop atTop)
    (hsmall : Tendsto (fun j => R j * tolerance j) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ hOrigin : 0 < (unfoldedResidueKernel (index j) (c j) 0 0).re,
      1 - ε < (actualClassLaw (index j) (c j) (complexLegalClassSpace (index j))).real
          {x | windowCount (Icc (-R j) (R j)) x = 0} -
        (positiveIntensityPalmLaw (index j) (c j) hOrigin).real
          {x | windowCount (Icc (-R j) (R j)) x = 0} := by
  obtain ⟨B,hB,hBe⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds (half_pos hε)))).exists
  let M := 2*B+3
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hD : B < ∫ x in Icc 1 M, 1 - Real.sinc (Real.pi*x)^2 :=
    lt_of_lt_of_le (by dsimp [M]; linarith) (sine_mass_lower hM)
  have hp := unfoldedPalm_slowCenter_set_trace_tendsto index index_tendsto c hc
    (Icc 1 M) measurableSet_Icc (Subset.rfl)
  filter_upwards [unfoldedResidue_origin_eventually_positive index_tendsto hc,
    (legal_trace_growing c R hR hsmall).eventually (Iio_mem_nhds (half_pos hε)),
    hp.eventually (Ioi_mem_nhds hD), hR.eventually_ge_atTop M] with j hOrigin ha hq hr
  refine ⟨hOrigin, ?_⟩
  let N := index j
  let W := Icc (-R j) (R j)
  have hsub : Icc 1 M ⊆ W := Icc_subset_Icc (by linarith) hr
  have hl := (actualClassLaw_hole_bounds N (c j) (complexLegalClassSpace N)
    (show MeasurableSet W from measurableSet_Icc)).1
  have hu := (actualClassLaw_hole_bounds N (c j) (palmClassSpace N (c j))
    (show MeasurableSet (Icc 1 M) from measurableSet_Icc)).2
  have hmono := hole_antitone N (c j) (palmClassSpace N (c j)) hsub
  change 1 - (classWindowRepresentative N (c j) W (complexLegalClassSpace N)).trace.re ≤ _ at hl
  change _ ≤ Real.exp (-(classWindowRepresentative N (c j) (Icc 1 M)
    (palmClassSpace N (c j))).trace.re) at hu
  rw [actualLegalWindow_trace] at hl
  rw [actualPalmWindow_trace] at hu
  change B < ∫ x in Icc 1 M, (palmAtOrigin (unfoldedResidueKernel N (c j)) x x).re at hq
  change (∫ x in W, legalQuotientDiagonal N (c j) x) < ε/2 at ha
  change Real.exp (-B) < ε/2 at hBe
  have hprob := (hmono.trans hu).trans_lt ((Real.exp_lt_exp.mpr (neg_lt_neg hq)).trans hBe)
  change 1 - ε < (actualClassLaw N (c j) (complexLegalClassSpace N)).real
      {x | windowCount W x = 0} - (actualClassLaw N (c j) (palmClassSpace N (c j))).real
      {x | windowCount W x = 0}
  linarith only [hl, ha, hprob]

end RiemannResearch.RH.Pareto.SparseComposite
