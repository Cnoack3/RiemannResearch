import RiemannResearch.RH.ParetoPrimeCriticalPalmPGFGap
import RiemannResearch.Probability.BoundedCountGenerating

/-! # Hole separation of the actual prime legal and auxiliary reduced-Palm laws

The prime legal trace tends to zero while the auxiliary reduced-Palm trace
tends to the positive sine-Palm trace. The two hole probabilities therefore
stay separated at every fixed height, in particular at a critical zero. -/
noncomputable section
open MeasureTheory Filter Set Matrix RHLinalg
open scoped Topology ComplexOrder BigOperators
namespace RiemannResearch.RH.Pareto.ResidueMellin
open ProbabilityTheory.ContinuousProjectionDPP (windowCount measurable_windowCount)
open RiemannResearch.Probability (count_hole_probability count_hole_probability_le_exp)
open RiemannResearch.WindowComparison (thinnedVoidDet thinnedVoidDet_eq_product thinnedVoidDet_trace_gap_bounds)

/-- Trace bounds for the actual zero-count event of a finite class projection. -/
theorem actualClassLaw_hole_bounds (N : ℕ) (c : ℝ) (S : Submodule ℂ (ClassFiber N))
    {W : Set ℝ} (hW : MeasurableSet W) :
    let t := rtrace (classWindowRepresentative N c W S)
    let H := (actualClassLaw N c S).real {x | windowCount W x = 0}
    1 - t ≤ H ∧ H ≤ Real.exp (-t) := by
  let B := classWindowRepresentative N c W S
  have hB : B.PosSemidef := classWindowRepresentative_pos N c W S
  have hI : (1-B).PosSemidef := actualClassWindowRepresentative_contraction N c hW S
  let p := hB.isHermitian.eigenvalues
  letI : IsProbabilityMeasure (actualClassLaw N c S) := actualClassLaw_probability N c S
  have hg (z : ℝ) : (∫ x, z ^ windowCount W x ∂actualClassLaw N c S) =
      ∏ i, (1 - p i + z * p i) := by
    have he := actualClassLaw_thinnedVoidDet c S hW (1-z)
    change (∫ x, (1 - (1-z)) ^ windowCount W x ∂actualClassLaw N c S) =
      thinnedVoidDet B (1-z) at he
    rw [sub_sub_cancel, thinnedVoidDet_eq_product hB.isHermitian] at he
    apply he.trans (Finset.prod_congr rfl fun i _ => ?_)
    change 1 - (1-z)*p i = 1 - p i + z*p i
    ring
  have hspec : thinnedVoidDet B 1 = ∏ i, (1 - p i) := by
    rw [thinnedVoidDet_eq_product hB.isHermitian]
    simp only [one_mul, p]
  have hhole := count_hole_probability (measurable_windowCount hW) hg
  rw [← hspec] at hhole
  have ht : (∑ i, p i) = rtrace B := (rtrace_eq_sum_eigenvalues hB.isHermitian).symm
  have hu := count_hole_probability_le_exp (measurable_windowCount hW)
    (hB.complex_eigenvalues_mem_Icc hI) hg
  change _ ≤ Real.exp (-(∑ i, p i)) at hu
  rw [ht] at hu
  have hz : (0 : Matrix (Fin N) (Fin N) ℂ).PosSemidef := Matrix.PosSemidef.zero
  have hb := (thinnedVoidDet_trace_gap_bounds hz hB (by simpa only [sub_zero] using hB) hI
    (q := 1) ⟨zero_le_one,le_rfl⟩).2
  have he0 : thinnedVoidDet (0 : Matrix (Fin N) (Fin N) ℂ) 1 = 1 := by
    simp [thinnedVoidDet]
  rw [he0, sub_zero, one_mul] at hb
  refine ⟨?_, hu⟩
  change 1 - rtrace B ≤ (actualClassLaw N c S).real {x | windowCount W x = 0}
  rw [hhole]
  linarith only [hb]

/-- At every fixed critical-line height, along divergent prime periods the
actual legal hole probability eventually exceeds the auxiliary reduced-Palm
hole probability by at least half the Poisson trace bound deficit. The
auxiliary origin intensity is positive on this same tail. -/
theorem actualPrime_eventually_hole_gap (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hp : ∀ j, (N j + 1).Prime) (c : ℝ) {W : Set ℝ} (hW : MeasurableSet W)
    (hmass : volume W ≠ 0) {a b : ℝ} (hsub : W ⊆ Icc a b) :
    let D := ∫ x in W, 1 - Real.sinc (Real.pi*x) ^ 2
    let ε := (1 - Real.exp (-(D/2)))/2
    0 < ε ∧ ∀ᶠ j in atTop, ∃ hOrigin : 0 < (unfoldedResidueKernel (N j) c 0 0).re,
      ε ≤ (actualClassLaw (N j) c (complexLegalClassSpace (N j))).real {x | windowCount W x = 0} -
        (positiveIntensityPalmLaw (N j) c hOrigin).real {x | windowCount W x = 0} := by
  let D := ∫ x in W, 1 - Real.sinc (Real.pi*x) ^ 2
  let ε := (1 - Real.exp (-(D/2)))/2
  let A (j : ℕ) := classWindowRepresentative (N j) c W (complexLegalClassSpace (N j))
  let Q (j : ℕ) := classWindowRepresentative (N j) c W (palmClassSpace (N j) c)
  have hD : 0 < D := RiemannResearch.RH.Pareto.SparseComposite.sine_deficit_pos hW hmass hsub
  have heps : 0 < ε := half_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos hD))))
  have hpos (j : ℕ) : 0 < N j := by have := (hp j).one_lt; omega
  have hQ : Tendsto (fun j => rtrace (Q j)) atTop (𝓝 D) := by
    change Tendsto (fun j => (classWindowRepresentative (N j) c W (palmClassSpace (N j) c)).trace.re)
      atTop (𝓝 D)
    simp_rw [actualPalmWindow_trace]
    exact unfoldedPalm_set_trace_tendsto N hN hpos c W hW hsub
  have hA : Tendsto (fun j => rtrace (A j)) atTop (𝓝 0) := by
    have hfin : volume W ≠ ⊤ := (lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top).ne
    change Tendsto (fun j => (classWindowRepresentative (N j) c W (complexLegalClassSpace (N j))).trace.re)
      atTop (𝓝 0)
    simp_rw [actualLegalWindow_trace]
    have he (j : ℕ) : legalQuotientDiagonal (N j) c =
        fun x => ‖actualPrimeUnfoldedFeature (N j + 1) c x‖ ^ 2 :=
      funext (legalQuotientDiagonal_prime (N j) (hp j) c)
    simp_rw [he]
    exact actualPrimeUnfoldedFeature_set_mass_tendsto_zero (fun j => N j + 1)
      (tendsto_atTop_mono (fun j => Nat.le_succ (N j)) hN) hp (fun _ => c) W hW hfin
  have hsmall : ∀ᶠ j in atTop, rtrace (A j) < ε := hA.eventually (Iio_mem_nhds heps)
  have hlarge : ∀ᶠ j in atTop, D/2 < rtrace (Q j) :=
    hQ.eventually (Ioi_mem_nhds (by linarith only [hD] : D/2 < D))
  refine ⟨heps, ?_⟩
  filter_upwards [auxiliaryOrigin_eventually_positive N hN c, hsmall, hlarge] with j hOrigin ha hq
  refine ⟨hOrigin, ?_⟩
  have hl := (actualClassLaw_hole_bounds (N j) c (complexLegalClassSpace (N j)) hW).1
  have hu := (actualClassLaw_hole_bounds (N j) c (palmClassSpace (N j) c) hW).2
  change 1 - rtrace (A j) ≤ _ at hl
  change _ ≤ Real.exp (-rtrace (Q j)) at hu
  have hprob := hu.trans (Real.exp_le_exp.mpr (neg_le_neg hq.le))
  change ε ≤ (actualClassLaw (N j) c (complexLegalClassSpace (N j))).real {x | windowCount W x = 0} -
    (actualClassLaw (N j) c (palmClassSpace (N j) c)).real {x | windowCount W x = 0}
  dsimp only [ε] at ha ⊢
  linarith only [ha, hl, hprob]

end RiemannResearch.RH.Pareto.ResidueMellin
