import RiemannResearch.RH.ParetoLegalCriticalPalmGenerating
import RiemannResearch.RH.ParetoResidueSpatialTransfer
import RiemannResearch.Analysis.VanishingTraceDeterminant
import RiemannResearch.Probability.ContinuousProjectionFredholm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Window Fredholm limits for the ordinary and reduced auxiliary laws

The exact finite-dimensional count laws enter through their Fredholm expansion.
The Gram diagonal bound is independent of rank. Factorial domination then works
on every bounded measurable window, including windows of zero measure.
For the Fredholm series convention see F. Bornemann, Math. Comp. 79 (2010),
§3, https://doi.org/10.1090/S0025-5718-09-02280-7.
-/
noncomputable section
open Filter MeasureTheory Matrix Set
open scoped BigOperators Topology ComplexOrder ENNReal
namespace RiemannResearch.RH.Pareto.ResidueMellin
open ProbabilityTheory.ContinuousProjectionDPP

/-- The Fredholm expansion of a spatial kernel on a Borel window in Lebesgue measure. -/
def windowFredholm (W : Set ℝ) (K : ℝ → ℝ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, z^k * ((∫ x : Fin k → ℝ, (Matrix.of fun i j => K (x i) (x j)).det
    ∂Measure.pi (fun _ : Fin k => volume.restrict W)) / (k.factorial : ℂ))

private theorem actualClassLaw_windowFredholm (N : ℕ) (c : ℝ)
    (S : Submodule ℂ (ClassFiber N)) {W : Set ℝ} (hW : MeasurableSet W) (z : ℂ) :
    (∫ x, z ^ windowCount W x ∂actualClassLaw N c S) =
      windowFredholm W (kernel (actualClassMode N c S)) (z-1) :=
  windowCount_generating_fredholm _ (actualClassMode_memLp c S) (actualClassMode_gram c S) hW z

private theorem det_le_pow_of_diag {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.PosSemidef) (hd : ∀ i, (A i i).re ≤ 2) : ‖A.det‖ ≤ (2 : ℝ)^k := by
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨hn,hi⟩ := RCLike.nonneg_iff.mp hA.det_nonneg
    have he : A.det = (A.det.re : ℂ) := Complex.ext rfl (by simpa using hi)
    have e : ‖A.det‖ = A.det.re := (congrArg norm he).trans (Complex.norm_of_nonneg hn)
    have hs : A.trace.re ≤ ((k+1 : ℕ) : ℝ) * 2 := by
      change (∑ i, A i i).re ≤ _
      rw [Complex.re_sum]
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i))
    have htr : 0 ≤ A.trace.re := (RCLike.nonneg_iff.mp hA.trace_nonneg).1
    have hk : 0 < ((k+1 : ℕ) : ℝ) := by positivity
    rw [e]
    exact (RiemannResearch.Analysis.VanishingTraceDeterminant.det_le_mean_trace_pow hA).trans
      (by simpa only [Fintype.card_fin] using
        pow_le_pow_left₀ (div_nonneg htr hk.le) ((div_le_iff₀ hk).2 (by linarith)) (k+1))

private theorem limit_windowFredholm (W : Set ℝ) (hW : MeasurableSet W) (hvol : volume W < ⊤)
    (K : ℕ → ℝ → ℝ → ℂ) (G : ℝ → ℝ → ℂ)
    (hcont : ∀ n, Continuous (fun p : ℝ × ℝ => K n p.1 p.2))
    (hbound : ∀ᶠ n in atTop, ∀ k (x : Fin k → ℝ), (∀ i, x i ∈ W) →
      ‖(Matrix.of fun i j => K n (x i) (x j)).det‖ ≤ (2 : ℝ)^k)
    (hl : ∀ k (x : Fin k → ℝ), Tendsto (fun n => (Matrix.of fun i j => K n (x i) (x j)).det)
      atTop (𝓝 ((Matrix.of fun i j => G (x i) (x j)).det)))
    {z : ℕ → ℂ} {w : ℂ} (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun n => windowFredholm W (K n) (z n)) atTop (𝓝 (windowFredholm W G w)) := by
  let μ := volume.restrict W
  let ν := fun k : ℕ => Measure.pi (fun _ : Fin k => μ)
  let C := volume.real W
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hvol⟩
  have hν (k : ℕ) : (ν k).real univ = C^k := by
    simp [ν, C, μ, Measure.real, Measure.pi_univ, ENNReal.toReal_pow]
  have hae (k : ℕ) : ∀ᵐ x ∂ν k, ∀ i, x i ∈ W := by
    have he : (ν k) = (volume : Measure (Fin k → ℝ)).restrict (univ.pi fun _ => W) :=
      (Measure.restrict_pi_pi _ _).symm
    rw [he]
    exact (ae_restrict_mem (MeasurableSet.univ_pi (fun _ => hW))).mono
      (fun x hx i => hx i (mem_univ i))
  let detK := fun (B : ℝ → ℝ → ℂ) (k : ℕ) (x : Fin k → ℝ) =>
    (Matrix.of fun i j => B (x i) (x j)).det
  have hint (k : ℕ) : Tendsto (fun n => ∫ x, detK (K n) k x ∂ν k) atTop
      (𝓝 (∫ x, detK G k x ∂ν k)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ)^k)
    · apply Eventually.of_forall
      intro n
      apply Continuous.aestronglyMeasurable
      apply Continuous.matrix_det
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      change Continuous (fun x : Fin k → ℝ => K n (x i) (x j))
      have hpair : Continuous (fun x : Fin k → ℝ => (x i, x j)) :=
        (continuous_apply i).prodMk (continuous_apply j)
      exact Continuous.comp (g := fun p : ℝ × ℝ => K n p.1 p.2)
        (f := fun x : Fin k → ℝ => (x i, x j)) (hcont n) hpair
    · filter_upwards [hbound] with n hn
      exact (hae k).mono fun x hx => hn k x hx
    · exact integrable_const _
    · exact ae_of_all _ (hl k)
  have hzB := hz.norm.eventually (gt_mem_nhds (lt_add_one ‖w‖))
  unfold windowFredholm
  apply tendsto_tsum_of_dominated_convergence
    (NormedSpace.expSeries_div_hasSum_exp ((‖w‖+1)*(2*C))).summable
  · intro k
    exact (hz.pow k).mul ((hint k).div_const _)
  · filter_upwards [hbound,hzB] with n hn hzn
    intro k
    have he : ‖∫ x, detK (K n) k x ∂ν k‖ ≤ (2:ℝ)^k*C^k := by
      simpa only [hν] using norm_integral_le_of_norm_le_const ((hae k).mono fun x hx => hn k x hx)
    change ‖z n^k * ((∫ x, detK (K n) k x ∂ν k) / (k.factorial : ℂ))‖ ≤ _
    rw [norm_mul, norm_pow, norm_div, Complex.norm_natCast]
    rw [mul_pow, mul_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzn.le _) he (norm_nonneg _) (by positivity))
      (by positivity)

private theorem projected_continuous (N : ℕ) (c : ℝ) (S : Submodule ℂ (ClassFiber N)) :
    Continuous (fun p : ℝ × ℝ => kernel (actualClassMode N c S) p.1 p.2) := by
  simp only [actualClassMode_kernel]
  exact ((S.starProjection.continuous.comp (chartClassVector_continuous N c)).comp continuous_fst).inner
    ((S.starProjection.continuous.comp (chartClassVector_continuous N c)).comp continuous_snd)

private theorem mode_bound (N : ℕ) (c : ℝ) (S : Submodule ℂ (ClassFiber N))
    (k : ℕ) (x : Fin k → ℝ) (h : ∀ i, (unfoldedResidueKernel N c (x i) (x i)).re ≤ 2) :
    ‖(Matrix.of fun i j => kernel (actualClassMode N c S) (x i) (x j)).det‖ ≤ (2:ℝ)^k := by
  apply det_le_pow_of_diag
  · simp only [actualClassMode_kernel]
    exact Matrix.posSemidef_gram ℂ _
  · intro i
    have hi := h i
    have hs (v : ClassFiber N) : (inner ℂ v v).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    rw [← chartClassVector_inner, hs] at hi
    change (kernel _ _ _).re ≤ _
    rw [actualClassMode_kernel, hs]
    exact (pow_le_pow_left₀ (norm_nonneg _) (S.norm_orthogonalProjectionOnto_apply_le _) 2).trans hi

/-- All complex count generating functions, including the hole probability,
for both true auxiliary projection laws. The argument may vary with the stage. -/
theorem auxiliary_window_generating_limits {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c : ℕ → ℝ} (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((N j : ℝ) + 1)) atTop (𝓝 0))
    {W : Set ℝ} (hW : MeasurableSet W) {R : ℝ} (hR : 0 ≤ R) (hsub : W ⊆ Icc (-R) R)
    {z : ℕ → ℂ} {w : ℂ} (hz : Tendsto z atTop (𝓝 w)) :
    let pgf := fun (S : (j : ℕ) → Submodule ℂ (ClassFiber (N j))) j =>
      ∫ x, (z j) ^ windowCount W x ∂actualClassLaw (N j) (c j) (S j)
    Tendsto (pgf (fun _ => ⊤)) atTop
      (𝓝 (windowFredholm W (fun x y => (Real.sinc (Real.pi*(x-y)) : ℂ)) (w-1))) ∧
    Tendsto (pgf (fun j => palmClassSpace (N j) (c j))) atTop
      (𝓝 (windowFredholm W (fun x y => (reducedSineKernel x y : ℂ)) (w-1))) := by
  let K := fun (S : (j : ℕ) → Submodule ℂ (ClassFiber (N j))) j =>
    kernel (actualClassMode (N j) (c j) (S j))
  have applyLimit (S : (j : ℕ) → Submodule ℂ (ClassFiber (N j))) (G : ℝ → ℝ → ℂ)
      (hdet : ∀ k (x : Fin k → ℝ), Tendsto (fun j => (Matrix.of (fun i l => K S j (x i) (x l))).det)
        atTop (𝓝 ((Matrix.of (fun i l => G (x i) (x l))).det))) :=
    limit_windowFredholm W hW ((measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top)
      (K S) G (fun j => projected_continuous _ _ _) (by
        filter_upwards [unfoldedOrdinary_slowCenter_eventually_window_le N hN c hc R hR] with j hj
        exact fun k x hx => mode_bound _ _ _ k x (fun i => hj (x i) (abs_le.mpr (hsub (hx i))))) hdet
      (hz.sub_const 1)
  dsimp only
  simp_rw [actualClassLaw_windowFredholm _ _ _ hW]
  constructor
  · apply applyLimit
    intro k x
    have he : ∀ j u v, K (fun _ => ⊤) j u v = unfoldedResidueKernel (N j) (c j) u v := by
      intro j u v
      change kernel (actualClassMode _ _ ⊤) u v = _
      rw [actualClassMode_kernel, Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top,
        Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top, chartClassVector_inner]
    simp only [he]
    have hentry := fun i l : Fin k => unfoldedResidueKernel_slowCenter_tendsto N hN c hc (x i) (x l)
    have hd := (continuous_id.matrix_det.tendsto _).comp
      (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l => hentry i l)
    change Tendsto (fun j => Matrix.det (fun i l => unfoldedResidueKernel (N j) (c j) (x i) (x l)))
      atTop (𝓝 (Matrix.det (fun i l => SpectralObstruction.logPhaseKernel (2 * Real.pi * (x i-x l))))) at hd
    rw [SpectralObstruction.logPhaseKernel_scaled_det_eq_sine] at hd
    exact hd
  · apply applyLimit
    intro k x
    simp only [K, actualPalmMode_kernel]
    let G := fun u v => palmAtOrigin residueSine u v
    have detlim (d : ℕ → ℝ) (he : ∀ x y, Tendsto (fun j => unfoldedResidueKernel (N j) (d j) x y)
        atTop (𝓝 (residueSine x y))) :
        Tendsto (fun j => (Matrix.of fun i l => palmAtOrigin
          (unfoldedResidueKernel (N j) (d j)) (x i) (x l)).det)
          atTop (𝓝 ((Matrix.of fun i l => G (x i) (x l)).det)) := by
      apply (continuous_id.matrix_det.tendsto _).comp
      exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l =>
        (he _ _).sub (((he _ _).mul (he _ _)).div (he 0 0) (by simp))
    have htarget := tendsto_nhds_unique (detlim (fun _ => 0) (unfoldedResidueKernel_tendsto N hN 0))
      (unfoldedResidueKernel_palm_det_tendsto N hN 0 x)
    exact htarget ▸ detlim c (unfoldedResidueKernel_slowCenter_tendsto N hN c hc)


/-- Ordered positive matrices have complex Fredholm error controlled by their
signed trace deficit, uniformly on bounded spectral parameters. -/
private theorem det_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q : Matrix ι ι ℂ} (hA : A.PosSemidef) (hQ : Q.PosSemidef)
    (hAQ : (Q - A).PosSemidef) (z : ℂ) :
    ‖(1 + z • A).det - (1 + z • Q).det‖ ≤ ‖z‖ * RHLinalg.rtrace (Q - A) *
      Real.exp (‖z‖ * (RHLinalg.rtrace A + RHLinalg.rtrace Q)) := by
  have he (i : ι) : hA.isHermitian.eigenvalues i ≤ hQ.isHermitian.eigenvalues i := by
    simpa only [← RHLinalg.eigenvalues_eigEquiv, Equiv.apply_symm_apply] using
      hA.isHermitian.eigenvalues₀_le_of_sub_posSemidef hQ.isHermitian hAQ
        ((RHLinalg.eigEquiv (n := ι)).symm i)
  have hs : (∑ i, |hQ.isHermitian.eigenvalues i - hA.isHermitian.eigenvalues i|) =
      RHLinalg.rtrace (Q - A) := by
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (he _))]
    rw [Finset.sum_sub_distrib, ← RHLinalg.rtrace_eq_sum_eigenvalues hQ.isHermitian,
      ← RHLinalg.rtrace_eq_sum_eigenvalues hA.isHermitian]
    simp [RHLinalg.rtrace, Matrix.trace_sub]
  rw [norm_sub_rev]
  simpa only [hs] using RiemannResearch.WindowComparison.fredholm_difference_le hA hQ z

/-- At critical zeros the same signed deficit transfers every complex count
generating function of the actual legal process to the reduced-sine Fredholm
series, even when the count parameter varies with the stage. -/
theorem legal_window_generating_limit_of_deficit {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c : ℕ → ℝ} (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((N j : ℝ) + 1)) atTop (𝓝 0))
    (hzero : ∀ᶠ j in atTop, riemannZeta (MellinFrequency.criticalPoint (c j)) = 0)
    {W : Set ℝ} (hW : MeasurableSet W) {R : ℝ} (hR : 0 ≤ R) (hsub : W ⊆ Icc (-R) R)
    (hgap : Tendsto (fun j => ∫ x in W, (palmAtOrigin (unfoldedResidueKernel (N j) (c j)) x x).re
      - legalQuotientDiagonal (N j) (c j) x) atTop (𝓝 0))
    {z : ℕ → ℂ} {w : ℂ} (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun j => ∫ x, (z j) ^ windowCount W x
      ∂actualClassLaw (N j) (c j) (complexLegalClassSpace (N j))) atTop
      (𝓝 (windowFredholm W (fun x y => (reducedSineKernel x y : ℂ)) (w-1))) := by
  let A := fun j => classWindowRepresentative (N j) (c j) W (complexLegalClassSpace (N j))
  let Q := fun j => classWindowRepresentative (N j) (c j) W (palmClassSpace (N j) (c j))
  let s := ∫ x in W, 1 - Real.sinc (Real.pi * x) ^ 2
  have hg : Tendsto (fun j => RHLinalg.rtrace (Q j - A j)) atTop (𝓝 0) := by
    simpa only [Q, A, actualLegalPalm_rtrace_gap_eq_setIntegral] using hgap
  have hq : Tendsto (fun j => RHLinalg.rtrace (Q j)) atTop (𝓝 s) := by
    change Tendsto (fun j => (classWindowRepresentative (N j) (c j) W
      (palmClassSpace (N j) (c j))).trace.re) atTop (𝓝 s)
    simpa only [actualPalmWindow_trace, s] using
      unfoldedPalm_slowCenter_set_trace_tendsto N hN c hc W hW hsub
  have ha : Tendsto (fun j => RHLinalg.rtrace (A j)) atTop (𝓝 s) := by
    have htr (j : ℕ) : RHLinalg.rtrace (Q j - A j) = RHLinalg.rtrace (Q j) - RHLinalg.rtrace (A j) := by
      change (Q j - A j).trace.re = (Q j).trace.re - (A j).trace.re
      rw [Matrix.trace_sub, Complex.sub_re]
    simpa only [htr, sub_sub_cancel, sub_zero] using hq.sub hg
  have hArg := (hz.sub_const 1).norm
  have hexp := (Real.continuous_exp.tendsto _).comp (hArg.mul (ha.add hq))
  have hbound := (hArg.mul hg).mul hexp
  let d := fun j => (1 + (z j-1) • A j).det - (1 + (z j-1) • Q j).det
  have hd : Tendsto d atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hzero.mono fun j hj => det_gap (classWindowRepresentative_pos _ _ _ _)
        (classWindowRepresentative_pos _ _ _ _) (actualLegalWindow_le_reducedPalm _ _ hj W) _)
    simpa only [Function.comp_def, A, Q, mul_zero, zero_mul] using hbound
  have hp := (auxiliary_window_generating_limits hN hc hW hR hsub hz).2
  simp only [actualClassLaw_count_generating _ _ hW] at hp ⊢
  simpa only [d, A, Q, sub_add_cancel, zero_add] using hd.add hp

/-- At a fixed critical zero, one bounded count statistic detects the entire
spatial trace-norm limit. Any one thinning in the open unit interval works. -/
theorem fixedCenter_legalPalm_limit_iff_thinned_count {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c : ℝ} (hz : riemannZeta (MellinFrequency.criticalPoint c) = 0)
    {W : Set ℝ} (hW : MeasurableSet W) {R : ℝ} (hsub : W ⊆ Icc (-R) R)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => RiemannResearch.Analysis.HilbertNuclear.traceNorm
      (residueSpatial (N n) c (complexLegalClassSpace (N n)) hsub - residuePalmSineSpatial hsub))
      atTop (𝓝 0) ↔
    Tendsto (fun n => (∫ x, (1-q) ^ windowCount W x ∂actualClassLaw (N n) c (complexLegalClassSpace (N n))) -
      ∫ x, (1-q) ^ windowCount W x ∂actualClassLaw (N n) c (palmClassSpace (N n) c)) atTop (𝓝 0) := by
  let A := fun n => classWindowRepresentative (N n) c W (complexLegalClassSpace (N n))
  let Q := fun n => classWindowRepresentative (N n) c W (palmClassSpace (N n) c)
  let s := ∫ x in W, 1 - Real.sinc (Real.pi * x) ^ 2
  have htrace : Tendsto (fun n => RHLinalg.rtrace (Q n)) atTop (𝓝 s) := by
    change Tendsto (fun n => (classWindowRepresentative (N n) c W (palmClassSpace (N n) c)).trace.re)
      atTop (𝓝 s)
    simpa only [actualPalmWindow_trace, s] using
      unfoldedPalm_slowCenter_set_trace_tendsto N hN (fun _ => c) (fixedCenter_sublog hN c) W hW hsub
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n => RHLinalg.rtrace (Q n)) :=
    ⟨s + 1, (htrace.eventually (gt_mem_nhds (lt_add_one s))).mono fun _ ht => ht.le⟩
  obtain ⟨C,hC⟩ := hb.bddAbove_range
  have hm := RiemannResearch.WindowComparison.thinnedVoidDet_difference_tendsto_zero_iff_of_bounded_rtrace
    (A := A) (Q := Q) (fun n => classWindowRepresentative_pos _ _ _ _)
    (fun n => classWindowRepresentative_pos _ _ _ _)
    (fun n => actualLegalWindow_le_reducedPalm _ _ hz W)
    (fun n => actualClassWindowRepresentative_contraction _ _ hW _) hq.1 hq.2
    (fun n => hC (Set.mem_range_self n))
  refine (legalPalm_spatial_limit_iff_deficit hN (fixedCenter_sublog hN c)
    (Eventually.of_forall fun _ => hz) hW hsub).trans ?_
  simpa only [A, Q, actualClassLaw_thinnedVoidDet _ _ hW, actualLegalPalm_rtrace_gap_eq_setIntegral] using hm.symm

end RiemannResearch.RH.Pareto.ResidueMellin
