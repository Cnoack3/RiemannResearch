import RiemannResearch.RH.ParetoLegalCriticalPalmGenerating
import RiemannResearch.RH.ParetoSparseCompositeTower

/-! A uniform positive gap between the actual prime-period legal and auxiliary
positive-intensity reduced-Palm count PGFs on every bounded measurable window
of positive measure, at fixed interior thinning and a fixed critical zero. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators ComplexOrder
namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)
open ProbabilityTheory.ContinuousProjectionDPP (windowCount)
open RiemannResearch.WindowComparison

private theorem prime_trial_eq_span_unit {N : ℕ} (hp : (N+1).Prime) :
    trialSpace (N+1) = ℝ ∙ actualPrimeUnit (N+1) := by
  let p : ℕ+ := ⟨N+1,Nat.succ_pos N⟩
  have he : trialSpace (N+1) = ℝ ∙ actualPrimeGenerator (N+1) :=
    (fullDivisorParetoStage_eq_trialSpace p).symm.trans
      (RiemannResearch.RH.QFullDivisorProjection.paretoStage_prime_eq_span p hp)
  have hunit : IsUnit (‖actualPrimeGenerator (N+1)‖⁻¹) :=
    isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (actualPrimeGenerator_ne_zero hp)))
  rw [he, actualPrimeUnit, Submodule.span_singleton_smul_eq hunit]

/-- At a prime period the full legal diagonal is the single actual, physically normalized Mellin mode. -/
theorem legalQuotientDiagonal_prime (N : ℕ) (hp : (N+1).Prime) (c x : ℝ) :
    legalQuotientDiagonal N c x = ‖actualPrimeUnfoldedFeature (N+1) c x‖ ^ 2 := by
  let u := actualPrimeUnit (N+1)
  let v := quotientEval N u
  let L := Real.log ((N : ℝ)+1)
  let t := c + 2 * Real.pi * x / L
  let z := paretoMellin u (criticalPoint t)
  let F := fun r : Fin N => classFrequencyFeature N r t
  let V := quotientLegalSpace N
  have hu : u ∈ trialSpace (N+1) := by
    rw [prime_trial_eq_span_unit hp]
    exact Submodule.mem_span_singleton_self u
  have hV : V = ℝ ∙ v := by
    dsimp only [V]
    rw [quotientLegalSpace, prime_trial_eq_span_unit hp, Submodule.map_span, Set.image_singleton]
  have hv : ‖v‖ = 1 := by
    have hh := quotientEval_norm_sq_of_trial hu
    have hu1 : ‖u‖ = 1 := actualPrimeUnit_norm hp
    rw [hu1, one_pow] at hh
    nlinarith only [hh,norm_nonneg v]
  have hnorm (y : EuclideanSpace ℝ (Fin (N+1))) :
      ‖V.starProjection y‖ ^ 2 = (inner ℝ y v)^2 := by
    rw [hV, Submodule.starProjection_unit_singleton ℝ hv, norm_smul, hv, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_comm v y]
  have hz := legalMellin_components hu t
  have hr : z.re = inner ℝ (paddedFeaturePart F Complex.re) v := hz.1
  have hi : z.im = inner ℝ (paddedFeaturePart F Complex.im) v := hz.2
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have habs : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  calc
    legalQuotientDiagonal N c x = (z.re ^ 2 + z.im ^ 2) / L := by
      change (‖V.starProjection (paddedFeaturePart F Complex.re)‖ ^ 2 +
        ‖V.starProjection (paddedFeaturePart F Complex.im)‖ ^ 2) / L = _
      rw [hnorm, hnorm, ← hr, ← hi]
    _ = ‖z‖ ^ 2 / L := by rw [habs]
    _ = ‖actualPrimeUnfoldedFeature (N+1) c x‖ ^ 2 := by
      simp only [actualPrimeUnfoldedFeature, Nat.cast_add, Nat.cast_one]
      change ‖z‖ ^ 2 / L = ‖(Real.sqrt L⁻¹ : ℂ) * z‖ ^ 2
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (inv_nonneg.mpr hL), div_eq_mul_inv, mul_comm]

/-- For fixed q in (0,1), the two actual count PGFs stay separated by a
positive constant depending only on the limiting sine-Palm trace and q.
The positive origin condition is obtained on the same tail. -/
theorem actualPrimeCriticalPalm_eventually_pgf_gap (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hp : ∀ j, (N j+1).Prime) (c : ℝ) (hz : riemannZeta (criticalPoint c) = 0)
    {W : Set ℝ} (hW : MeasurableSet W) (hmass : volume W ≠ 0) {a b : ℝ} (hsub : W ⊆ Icc a b)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let D := ∫ x in W, 1 - Real.sinc (Real.pi*x) ^ 2
    let ε := q * (1-q) ^ (D+1) * (D/2)
    0 < ε ∧ ∀ᶠ j in atTop, ∃ hOrigin : 0 < (unfoldedResidueKernel (N j) c 0 0).re,
      ε ≤ (∫ x, (1-q) ^ windowCount W x ∂actualClassLaw (N j) c (complexLegalClassSpace (N j))) -
        ∫ x, (1-q) ^ windowCount W x ∂positiveIntensityPalmLaw (N j) c hOrigin := by
  let D := ∫ x in W, 1 - Real.sinc (Real.pi*x) ^ 2
  let Q (j : ℕ) := classWindowRepresentative (N j) c W (palmClassSpace (N j) c)
  let A (j : ℕ) := classWindowRepresentative (N j) c W (complexLegalClassSpace (N j))
  have hD : 0 < D := RiemannResearch.RH.Pareto.SparseComposite.sine_deficit_pos hW hmass hsub
  have hb : 0 < (1-q)^(D+1) := Real.rpow_pos_of_pos (sub_pos.mpr hq1) _
  have hpos (j : ℕ) : 0 < N j := by have := (hp j).one_lt; omega
  have hQlim : Tendsto (fun j => RHLinalg.rtrace (Q j)) atTop (𝓝 D) := by
    change Tendsto (fun j => (classWindowRepresentative (N j) c W (palmClassSpace (N j) c)).trace.re)
      atTop (𝓝 D)
    simp_rw [actualPalmWindow_trace]
    exact unfoldedPalm_set_trace_tendsto N hN hpos c W hW hsub
  have hgap : Tendsto (fun j => RHLinalg.rtrace (Q j-A j)) atTop (𝓝 D) := by
    change Tendsto (fun j => (Q j - A j).trace.re) atTop (𝓝 D)
    simp only [Matrix.trace_sub, Complex.sub_re, Q, A, actualPalmWindow_trace, actualLegalWindow_trace]
    have he (j : ℕ) : legalQuotientDiagonal (N j) c =
        fun x => ‖actualPrimeUnfoldedFeature (N j+1) c x‖^2 :=
      funext (legalQuotientDiagonal_prime (N j) (hp j) c)
    simp_rw [he]
    exact unfoldedPalm_actual_prime_set_trace_deficit_tendsto N hN hp c W hW hsub
  have hQu : ∀ᶠ j in atTop, RHLinalg.rtrace (Q j) < D+1 :=
    hQlim.eventually (Iio_mem_nhds (show D < D+1 by linarith))
  have hGl : ∀ᶠ j in atTop, D/2 < RHLinalg.rtrace (Q j-A j) :=
    hgap.eventually (Ioi_mem_nhds (show D/2 < D by linarith))
  refine ⟨mul_pos (mul_pos hq0 hb) (half_pos hD), ?_⟩
  filter_upwards [auxiliaryOrigin_eventually_positive N hN c, hQu, hGl] with j hOrigin hj hg
  refine ⟨hOrigin, ?_⟩
  let palmPGF := ∫ x, (1-q) ^ windowCount W x ∂positiveIntensityPalmLaw (N j) c hOrigin
  have hDet : (1-q)^(D+1) ≤ palmPGF := by
    change _ ≤ ∫ x, (1-q) ^ windowCount W x ∂actualClassLaw (N j) c (palmClassSpace (N j) c)
    rw [actualClassLaw_thinnedVoidDet c (palmClassSpace (N j) c) hW]
    exact (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hq1) (sub_le_self 1 hq0.le) hj.le).trans
      (one_sub_rpow_rtrace_le_thinnedVoidDet (classWindowRepresentative_pos (N j) c W _)
        (actualClassWindowRepresentative_contraction (N j) c hW _) hq0.le hq1)
  have hm := actualLegalPalm_count_pgf_gap_bounds (N j) c hz hOrigin hW (q := q) ⟨hq0.le,hq1.le⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hDet hq0.le) hg.le (half_pos hD).le
    (mul_nonneg hq0.le (hb.le.trans hDet))).trans hm.1

end RiemannResearch.RH.Pareto.ResidueMellin
