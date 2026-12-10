import RiemannResearch.Analysis.GramWindowTraceLimit
import RiemannResearch.RH.ParetoResidueBandRows
import RiemannResearch.RH.ParetoLegalCriticalPalmGenerating
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Prod

/-! # Spatial trace-norm limits and the exact legal transfer criterion

Every operator acts on L²(volume.restrict W) in the same unfolded coordinate.
The two limits use Lebesgue frequency on (0,1] and its orthogonal complement
to the origin row. The full-divisor legal rows enter through the actual
critical-zero inclusion. The composite-period mass estimate is an independent
arithmetic condition.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal ComplexOrder
namespace RiemannResearch.RH.Pareto.ResidueMellin
open RiemannResearch.Analysis HilbertNuclear

private theorem re_self {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (v : F) :
    (inner ℂ v v).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm

private theorem local_sq_integrable {F : Type*} [NormedAddCommGroup F] {v : ℝ → F}
    (hv : Continuous v) {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    Integrable (fun x => ‖v x‖ ^ 2) (volume.restrict W) := by
  have hc : Continuous (fun x => ‖v x‖ ^ 2) := by fun_prop
  exact hc.continuousOn.integrableOn_Icc.mono_set hsub

private theorem localL2 {F : Type*} [NormedAddCommGroup F] {v : ℝ → F} (hv : Continuous v)
    {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) : MemLp v 2 (volume.restrict W) := by
  apply (integrable_norm_rpow_iff hv.aestronglyMeasurable (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).mp
  simpa using local_sq_integrable hv hsub

def projectedResidueRow (N : ℕ) (c : ℝ) (S : Submodule ℂ (ClassFiber N)) (x : ℝ) :=
  S.starProjection (chartClassVector N c x)

private theorem projected_cont (N : ℕ) (c : ℝ) (S : Submodule ℂ (ClassFiber N)) :
    Continuous (projectedResidueRow N c S) :=
  S.starProjection.continuous.comp (chartClassVector_continuous N c)

/-- Finite-rank compression on the spatial window, for any class subspace. -/
def residueSpatial (N : ℕ) (c : ℝ) (S : Submodule ℂ (ClassFiber N))
    {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) :=
  GramWindow.operator (localL2 (projected_cont N c S) hsub)

/-- Spatial compressions of the gauged ordinary and reduced-Palm sine kernels. -/
def residueSineSpatial {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) :=
  GramWindow.operator (localL2 continuous_bandRow hsub)

def residuePalmSineSpatial {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) :=
  GramWindow.operator (localL2 continuous_bandPalmRow hsub)

private theorem residual_gram {N : ℕ} (U V : Submodule ℂ (ClassFiber N)) (h : V ≤ U)
    (x y : ClassFiber N) :
    inner ℂ (U.starProjection x) (U.starProjection y) -
      inner ℂ (V.starProjection x) (V.starProjection y) =
      inner ℂ (Vᗮ.starProjection (U.starProjection x)) (Vᗮ.starProjection (U.starProjection y)) := by
  have comp (a : ClassFiber N) : V.starProjection (U.starProjection a) = V.starProjection a :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le h) a
  have idem (a : ClassFiber N) : V.starProjection (V.starProjection a) = V.starProjection a :=
    Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem a)
  rw [Vᗮ.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Vᗮ.starProjection_apply_mem _),
    Submodule.starProjection_orthogonal_val, inner_sub_right, comp]
  congr 1
  calc
    _ = inner ℂ (V.starProjection (U.starProjection x)) (V.starProjection y) := by rw [comp]
    _ = _ := (V.inner_starProjection_left_eq_right _ _).trans
      (congrArg (inner ℂ (U.starProjection x)) (idem y))

/-- The residual is itself a positive Gram compression, on the original spatial space. -/
theorem residueSpatial_sub_eq_residual {N : ℕ} (c : ℝ) (U V : Submodule ℂ (ClassFiber N))
    (h : V ≤ U) {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    residueSpatial N c U hsub - residueSpatial N c V hsub =
      GramWindow.operator (localL2 (Vᗮ.starProjection.continuous.comp (projected_cont N c U)) hsub) := by
  exact GramWindow.operator_sub_eq_of_gram_sub _ _ _ fun x y => residual_gram U V h _ _

theorem residueSpatial_gap_positive_finiteRank {N : ℕ} (c : ℝ) (U V : Submodule ℂ (ClassFiber N))
    (h : V ≤ U) {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    let D := residueSpatial N c U hsub - residueSpatial N c V hsub
    D.IsPositive ∧ FiniteDimensional ℂ (LinearMap.range D.toLinearMap) := by
  dsimp only
  rw [residueSpatial_sub_eq_residual c U V h hsub]
  exact ⟨GramWindow.operator_isPositive _, GramWindow.operator_finite_range _⟩

/-- Exact trace-norm identity for arbitrary nested subspaces, including the
ordinary comparison with U = ⊤. -/
theorem residueSpatial_traceNorm_gap {N : ℕ} (c : ℝ) (U V : Submodule ℂ (ClassFiber N))
    (h : V ≤ U) {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    traceNorm (residueSpatial N c U hsub - residueSpatial N c V hsub) =
      ENNReal.ofReal (∫ x in W, ‖projectedResidueRow N c U x‖^2 - ‖projectedResidueRow N c V x‖^2) := by
  rw [residueSpatial_sub_eq_residual c U V h hsub, GramWindow.traceNorm_operator
    (stdOrthonormalBasis ℂ (ClassFiber N)).toHilbertBasis]
  apply congrArg ENNReal.ofReal
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    have he := congrArg Complex.re (residual_gram U V h (chartClassVector N c x) (chartClassVector N c x))
    simpa only [Function.comp_apply, projectedResidueRow, Complex.sub_re, re_self] using he.symm

theorem legalPalm_spatial_traceNorm_eq {N : ℕ} {c : ℝ}
    (hz : riemannZeta (MellinFrequency.criticalPoint c) = 0)
    {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    traceNorm (residueSpatial N c (palmClassSpace N c) hsub -
      residueSpatial N c (complexLegalClassSpace N) hsub) =
        ENNReal.ofReal (∫ x in W, (palmAtOrigin (unfoldedResidueKernel N c) x x).re -
          legalQuotientDiagonal N c x) := by
  rw [residueSpatial_traceNorm_gap c _ _ (complexLegalClassSpace_le_palm hz) hsub]
  apply congrArg ENNReal.ofReal
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [projectedResidueRow, ← re_self, palmClassSpace_inner,
      ← legalClassKernel_diag_eq_legalQuotientDiagonal, legalClassKernel]

private theorem limit_rows {N : ℕ → ℕ} {v : (n : ℕ) → ℝ → ClassFiber (N n)}
    (hv : ∀ n, Continuous (v n)) {u : ℝ → BandSpace} (hu : Continuous u)
    {W : Set ℝ} (hW : MeasurableSet W) {R : ℝ} (hsub : W ⊆ Icc (-R) R) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hK : ∀ᶠ n in atTop, ∀ x ∈ W, ∀ y ∈ W,
      ‖inner ℂ (v n x) (v n y) - inner ℂ (u x) (u y)‖ ≤ e n) :
    Tendsto (fun n => traceNorm (GramWindow.operator (localL2 (hv n) hsub) -
      GramWindow.operator (localL2 hu hsub))) atTop (𝓝 0) := by
  let μ := volume.restrict W
  let : IsFiniteMeasure μ :=
    ⟨by simpa [μ] using (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top⟩
  obtain ⟨J,hJ,⟨d⟩⟩ := exists_countable_band_basis
  let : Countable J := hJ
  apply GramWindow.traceNorm_tendsto_of_kernel_error
    (fun n => (stdOrthonormalBasis ℂ (ClassFiber (N n))).toHilbertBasis) d _ _ he
  · exact hK.mono fun n hn => (ae_restrict_mem hW).mono fun x hx =>
      (ae_restrict_mem hW).mono fun y hy => hn x hx y hy
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul] using he.mul_const (μ.real univ))
    filter_upwards [hK] with n hn
    rw [← integral_sub (local_sq_integrable (hv n) hsub) (local_sq_integrable hu hsub)]
    apply norm_integral_le_of_norm_le_const (μ := μ)
    filter_upwards [ae_restrict_mem hW] with x hx
    have h := (Complex.abs_re_le_norm (inner ℂ (v n x) (v n x) - inner ℂ (u x) (u x))).trans
      (hn x hx x hx)
    simpa only [Complex.sub_re, re_self, Real.norm_eq_abs] using h

/-- Both actual auxiliary compressions converge in trace norm, along every
sublogarithmic-center schedule. Fixed centers are included. -/
theorem auxiliary_spatial_traceNorm_limits {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c : ℕ → ℝ} (hc : Tendsto (fun n => (1 + |c n|) / Real.log ((N n : ℝ) + 1)) atTop (𝓝 0))
    {W : Set ℝ} (hW : MeasurableSet W) {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    Tendsto (fun n => traceNorm (residueSpatial (N n) (c n) ⊤ hsub - residueSineSpatial hsub))
      atTop (𝓝 0) ∧
    Tendsto (fun n => traceNorm (residueSpatial (N n) (c n) (palmClassSpace (N n) (c n)) hsub -
      residuePalmSineSpatial hsub)) atTop (𝓝 0) := by
  have hl := (Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun n =>
    show (N n : ℝ) ≤ (N n : ℝ) + 1 by linarith) (tendsto_natCast_atTop_atTop.comp hN))).eventually
      (eventually_ge_atTop (1:ℝ))
  have he := residueWindowError_tendsto hN hc R
  constructor
  · apply limit_rows (fun n => projected_cont (N n) (c n) ⊤) continuous_bandRow hW hsub he
    filter_upwards [hl] with n hn
    intro x hx y hy
    have ht (z : ClassFiber (N n)) : (⊤ : Submodule ℂ (ClassFiber (N n))).starProjection z = z :=
      Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
    simpa only [projectedResidueRow, ht, chartClassVector_inner, bandRow_inner] using
      unfoldedResidue_window_error (c := c n) hn (abs_le.mpr (hsub hx)) (abs_le.mpr (hsub hy))
  · apply limit_rows (fun n => projected_cont (N n) (c n) (palmClassSpace (N n) (c n)))
      continuous_bandPalmRow hW hsub (by simpa using he.const_mul 8)
    filter_upwards [hl, he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hsmall
    intro x hx y hy
    simpa only [projectedResidueRow, palmClassSpace_inner, bandPalmRow_inner] using
      unfoldedPalm_window_error hn (abs_le.mpr (hsub hx)) (abs_le.mpr (hsub hy)) hsmall.le

theorem fixedCenter_spatial_traceNorm_limits {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (c : ℝ)
    {W : Set ℝ} (hW : MeasurableSet W) {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    Tendsto (fun n => traceNorm (residueSpatial (N n) c ⊤ hsub - residueSineSpatial hsub))
      atTop (𝓝 0) ∧
    Tendsto (fun n => traceNorm (residueSpatial (N n) c (palmClassSpace (N n) c) hsub -
      residuePalmSineSpatial hsub)) atTop (𝓝 0) :=
  auxiliary_spatial_traceNorm_limits hN (fixedCenter_sublog hN c) hW hsub

private theorem ofReal_tendsto_zero_iff {ι : Type*} {l : Filter ι} (g : ι → ℝ)
    (hpos : ∀ᶠ n in l, 0 ≤ g n) :
    Tendsto (fun n => ENNReal.ofReal (g n)) l (𝓝 0) ↔ Tendsto g l (𝓝 0) := by
  constructor
  · intro h
    have ht := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h
    change Tendsto (fun n => (ENNReal.ofReal (g n)).toReal) l (𝓝 ((0 : ℝ≥0∞).toReal)) at ht
    rw [ENNReal.toReal_zero] at ht
    exact (tendsto_congr' (hpos.mono fun n hn => ENNReal.toReal_ofReal hn)).mp ht
  · intro h
    have ht := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp h
    change Tendsto (fun n => ENNReal.ofReal (g n)) l (𝓝 (ENNReal.ofReal 0)) at ht
    simpa only [ENNReal.ofReal_zero] using ht

/-- The signed diagonal deficit is necessary and sufficient. The center need
only be a critical zero eventually. -/
theorem legalPalm_spatial_limit_iff_deficit {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c : ℕ → ℝ} (hc : Tendsto (fun n => (1 + |c n|) / Real.log ((N n : ℝ) + 1)) atTop (𝓝 0))
    (hz : ∀ᶠ n in atTop, riemannZeta (MellinFrequency.criticalPoint (c n)) = 0)
    {W : Set ℝ} (hW : MeasurableSet W) {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    Tendsto (fun n => traceNorm (residueSpatial (N n) (c n) (complexLegalClassSpace (N n)) hsub -
      residuePalmSineSpatial hsub)) atTop (𝓝 0) ↔
    Tendsto (fun n => ∫ x in W, (palmAtOrigin (unfoldedResidueKernel (N n) (c n)) x x).re -
      legalQuotientDiagonal (N n) (c n) x) atTop (𝓝 0) := by
  rw [traceNorm_tendsto_iff_gap _ _ _ (auxiliary_spatial_traceNorm_limits hN hc hW hsub).2]
  let gap := fun n => ∫ x in W, (palmAtOrigin (unfoldedResidueKernel (N n) (c n)) x x).re -
    legalQuotientDiagonal (N n) (c n) x
  have he := hz.mono fun n hn => legalPalm_spatial_traceNorm_eq (N := N n) hn hsub
  rw [tendsto_congr' he]
  change Tendsto (fun n => ENNReal.ofReal (gap n)) atTop (𝓝 0) ↔ Tendsto gap atTop (𝓝 0)
  have hpos : ∀ᶠ n in atTop, 0 ≤ gap n := hz.mono fun n hn => by
    change 0 ≤ ∫ x in W, (palmAtOrigin (unfoldedResidueKernel (N n) (c n)) x x).re -
      legalQuotientDiagonal (N n) (c n) x
    rw [← actualLegalPalm_rtrace_gap_eq_setIntegral]
    exact (RCLike.nonneg_iff.mp (actualLegalWindow_le_reducedPalm (N n) (c n) hn W).trace_nonneg).1
  exact ofReal_tendsto_zero_iff gap hpos

/-- The spatial nuclear norm equals the ordinary finite matrix trace
of the omitted positive window operator. -/
theorem legalPalm_spatial_traceNorm_eq_rtrace {N : ℕ} {c : ℝ}
    (hz : riemannZeta (MellinFrequency.criticalPoint c) = 0)
    {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    traceNorm (residueSpatial N c (palmClassSpace N c) hsub -
      residueSpatial N c (complexLegalClassSpace N) hsub) =
      ENNReal.ofReal (RHLinalg.rtrace (classWindowRepresentative N c W (palmClassSpace N c) -
        classWindowRepresentative N c W (complexLegalClassSpace N))) := by
  rw [actualLegalPalm_rtrace_gap_eq_setIntegral, legalPalm_spatial_traceNorm_eq hz hsub]

/-- Unconditioned spatial comparison holds at every height. -/
theorem legalOrdinary_spatial_limit_iff_deficit {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c : ℕ → ℝ} (hc : Tendsto (fun n => (1 + |c n|) / Real.log ((N n : ℝ) + 1)) atTop (𝓝 0))
    {W : Set ℝ} (hW : MeasurableSet W) {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    Tendsto (fun n => traceNorm (residueSpatial (N n) (c n) (complexLegalClassSpace (N n)) hsub -
      residueSineSpatial hsub)) atTop (𝓝 0) ↔
    Tendsto (fun n => ∫ x in W, (unfoldedResidueKernel (N n) (c n) x x).re -
      legalQuotientDiagonal (N n) (c n) x) atTop (𝓝 0) := by
  let gap := fun n => ∫ x in W, (unfoldedResidueKernel (N n) (c n) x x).re -
    legalQuotientDiagonal (N n) (c n) x
  have hs (n : ℕ) (x : ℝ) :
      (unfoldedResidueKernel (N n) (c n) x x).re - legalQuotientDiagonal (N n) (c n) x =
        ‖projectedResidueRow (N n) (c n) ⊤ x‖^2 -
        ‖projectedResidueRow (N n) (c n) (complexLegalClassSpace (N n)) x‖^2 := by
    have ht (v : ClassFiber (N n)) : (⊤ : Submodule ℂ (ClassFiber (N n))).starProjection v = v :=
      Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
    rw [← chartClassVector_inner, ← legalClassKernel_diag_eq_legalQuotientDiagonal]
    simp only [legalClassKernel, projectedResidueRow, ht, re_self]
  have hpos (n : ℕ) : 0 ≤ gap n := by
    apply integral_nonneg
    intro x
    change 0 ≤ (unfoldedResidueKernel (N n) (c n) x x).re - legalQuotientDiagonal (N n) (c n) x
    rw [hs, sub_nonneg]
    have ht (v : ClassFiber (N n)) : (⊤ : Submodule ℂ (ClassFiber (N n))).starProjection v = v :=
      Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
    simp only [projectedResidueRow, ht]
    exact pow_le_pow_left₀ (norm_nonneg _) ((complexLegalClassSpace (N n)).norm_orthogonalProjectionOnto_apply_le _) 2
  have id (n : ℕ) : traceNorm (residueSpatial (N n) (c n) ⊤ hsub -
      residueSpatial (N n) (c n) (complexLegalClassSpace (N n)) hsub) = ENNReal.ofReal (gap n) := by
    rw [residueSpatial_traceNorm_gap _ _ _ le_top hsub]
    exact congrArg ENNReal.ofReal (integral_congr_ae (ae_of_all _ fun x => (hs n x).symm))
  rw [traceNorm_tendsto_iff_gap _ _ _ (auxiliary_spatial_traceNorm_limits hN hc hW hsub).1]
  simp_rw [id]
  exact ofReal_tendsto_zero_iff gap (Eventually.of_forall hpos)

/-- Integrated squared kernel error on the product window. Its square root is
the Hilbert–Schmidt norm in the spatial integral-kernel model. -/
def windowKernelL2Sq (W : Set ℝ) (K J : ℝ → ℝ → ℂ) : ℝ :=
  ∫ p : ℝ × ℝ in W ×ˢ W, ‖K p.1 p.2 - J p.1 p.2‖ ^ 2

/-- Uniform kernel error bounds both the squared L² error on the product
window and the signed diagonal integral, with their exact volume factors. -/
theorem window_kernel_error_bounds {W : Set ℝ} (hW : MeasurableSet W) {R : ℝ}
    (hsub : W ⊆ Icc (-R) R) {K J : ℝ → ℝ → ℂ} {e : ℝ}
    (herr : ∀ x ∈ W, ∀ y ∈ W, ‖K x y - J x y‖ ≤ e) :
    windowKernelL2Sq W K J ≤ e ^ 2 * volume.real (W ×ˢ W) ∧
    ‖∫ x in W, (K x x - J x x).re‖ ≤ e * volume.real W := by
  have hwfin : volume W < ⊤ := (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top
  have hprod : volume (W ×ˢ W) < ⊤ :=
    (measure_mono (Set.prod_mono hsub hsub)).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  let : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hwfin⟩
  let : IsFiniteMeasure (volume.restrict (W ×ˢ W)) := ⟨by simpa using hprod⟩
  constructor
  · have hb : ∀ᵐ p ∂volume.restrict (W ×ˢ W), ‖‖K p.1 p.2 - J p.1 p.2‖ ^ 2‖ ≤ e ^ 2 :=
      (ae_restrict_mem (hW.prod hW)).mono fun p hp => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (herr _ hp.1 _ hp.2) 2
    have hi := norm_integral_le_of_norm_le_const
      (f := fun p : ℝ × ℝ => ‖K p.1 p.2 - J p.1 p.2‖ ^ 2) hb
    exact (le_abs_self _).trans (by simpa [windowKernelL2Sq, Measure.real, Real.norm_eq_abs] using hi)
  · have hb : ∀ᵐ x ∂volume.restrict W, ‖(K x x - J x x).re‖ ≤ e :=
      (ae_restrict_mem hW).mono fun x hx => by
        exact (Complex.abs_re_le_norm _).trans (herr x hx x hx)
    simpa [Measure.real] using norm_integral_le_of_norm_le_const hb

/-- Both ordinary and Palm kernels converge in the squared Hilbert–Schmidt
kernel norm on bounded Borel windows along every sublogarithmic center schedule. -/
theorem auxiliary_window_kernelL2Sq_limits {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c : ℕ → ℝ} (hc : Tendsto (fun n => (1 + |c n|) / Real.log ((N n : ℝ) + 1)) atTop (𝓝 0))
    {W : Set ℝ} (hW : MeasurableSet W) {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    Tendsto (fun n => windowKernelL2Sq W (unfoldedResidueKernel (N n) (c n)) residueSine)
      atTop (𝓝 0) ∧
    Tendsto (fun n => windowKernelL2Sq W (palmAtOrigin (unfoldedResidueKernel (N n) (c n)))
      (palmAtOrigin residueSine)) atTop (𝓝 0) := by
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun n =>
    show (N n : ℝ) ≤ (N n : ℝ) + 1 by linarith) (tendsto_natCast_atTop_atTop.comp hN))).eventually
      (eventually_ge_atTop (1 : ℝ))
  have he := residueWindowError_tendsto hN hc R
  have pass (K : ℕ → ℝ → ℝ → ℂ) (J : ℝ → ℝ → ℂ) (e : ℕ → ℝ)
      (hlim : Tendsto e atTop (𝓝 0))
      (hevt : ∀ᶠ n in atTop, ∀ x ∈ W, ∀ y ∈ W, ‖K n x y - J x y‖ ≤ e n) :
      Tendsto (fun n => windowKernelL2Sq W (K n) J) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun n => e n ^ 2 * volume.real (W ×ˢ W))
      (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _)
      (hevt.mono fun n hn => (window_kernel_error_bounds hW hsub hn).1)
    simpa using (hlim.pow 2).mul_const (volume.real (W ×ˢ W))
  constructor
  · apply pass _ _ _ he
    exact hlog.mono fun n hn x hx y hy => unfoldedResidue_window_error hn
      (abs_le.mpr (hsub hx)) (abs_le.mpr (hsub hy))
  · apply pass _ _ (fun n => 8 * residueWindowError (N n) (c n) R) (by simpa using he.const_mul 8)
    filter_upwards [hlog, he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn hs
    intro x hx y hy
    exact unfoldedPalm_window_error hn (abs_le.mpr (hsub hx)) (abs_le.mpr (hsub hy)) hs.le

end RiemannResearch.RH.Pareto.ResidueMellin
