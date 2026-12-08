import RiemannResearch.RH.ParetoLegalCriticalPalmTrace
import RiemannResearch.Probability.ContinuousProjectionGenerating
import RiemannResearch.Probability.WindowTraceDeterminantComparison

/-! The actual finite projection laws on the full-divisor and reduced-Palm
subspaces. Their modes are the orthonormal coordinate transforms of the
physical residue features. Sylvester's determinant identity identifies each
law's count PGF with its common coefficient-space representative. -/
noncomputable section
open Matrix MeasureTheory Finset Filter
open scoped ComplexOrder MatrixOrder BigOperators ComplexConjugate Topology
namespace RiemannResearch.RH.Pareto.ResidueMellin
open ProbabilityTheory.ContinuousProjectionDPP
open RiemannResearch.WindowComparison (thinnedVoidDet)

private abbrev FrameIndex {N : ℕ} (S : Submodule ℂ (ClassFiber N)) :=
  Fin (Module.finrank ℂ S)

private def classFrame {N : ℕ} (S : Submodule ℂ (ClassFiber N)) :
    Matrix (Fin N) (FrameIndex S) ℂ :=
  fun r j => ((stdOrthonormalBasis ℂ S j : S) : ClassFiber N) r

/-- Mellin feature corresponding to an orthonormal basis vector of the given class subspace. -/
def actualClassMode (N : ℕ) (c : ℝ) (S : Submodule ℂ (ClassFiber N))
    (j : Fin (Module.finrank ℂ S)) (x : ℝ) : ℂ :=
  ∑ r, classFrame S r j * unfoldedClassFeature N c r x

private theorem actualClassMode_eq_inner {N : ℕ} (c : ℝ) (S : Submodule ℂ (ClassFiber N))
    (j : FrameIndex S) (x : ℝ) :
    actualClassMode N c S j x =
      inner ℂ (chartClassVector N c x) ((stdOrthonormalBasis ℂ S j : S) : ClassFiber N) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  rfl

theorem actualClassMode_kernel {N : ℕ} (c : ℝ) (S : Submodule ℂ (ClassFiber N)) (x y : ℝ) :
    kernel (actualClassMode N c S) x y =
      inner ℂ (S.starProjection (chartClassVector N c x)) (S.starProjection (chartClassVector N c y)) := by
  let b := stdOrthonormalBasis ℂ S
  have h := b.sum_inner_mul_inner (S.orthogonalProjectionOnto (chartClassVector N c x))
    (S.orthogonalProjectionOnto (chartClassVector N c y))
  calc
    _ = ∑ j, inner ℂ (S.orthogonalProjectionOnto (chartClassVector N c x)) (b j) *
          inner ℂ (b j) (S.orthogonalProjectionOnto (chartClassVector N c y)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, actualClassMode_eq_inner,
        actualClassMode_eq_inner]
      change _ * starRingEnd ℂ (inner ℂ (chartClassVector N c y) ((b j : S) : ClassFiber N)) = _
      rw [inner_conj_symm]
    _ = _ := h

theorem actualLegalMode_kernel (N : ℕ) (c x y : ℝ) :
    kernel (actualClassMode N c (complexLegalClassSpace N)) x y = legalClassKernel N c x y :=
  actualClassMode_kernel c (complexLegalClassSpace N) x y

theorem actualPalmMode_kernel (N : ℕ) (c x y : ℝ) :
    kernel (actualClassMode N c (palmClassSpace N c)) x y = palmAtOrigin (unfoldedResidueKernel N c) x y :=
  (actualClassMode_kernel c (palmClassSpace N c) x y).trans (palmClassSpace_inner N c x y)

private theorem actualClassMode_memLp {N : ℕ} (c : ℝ) (S : Submodule ℂ (ClassFiber N))
    (j : FrameIndex S) : MemLp (actualClassMode N c S j) 2 volume := by
  change MemLp (fun x => ∑ r, classFrame S r j * unfoldedClassFeature N c r x) 2 volume
  simpa only [Pi.smul_apply, smul_eq_mul] using
    (memLp_finsetSum univ (fun r _ => (unfoldedClassFeature_memLp N c r).const_smul (classFrame S r j)))

/-- Rectangular frame version of the finite window-compression identity. -/
private theorem actualClassMode_window_eq {N : ℕ} (c : ℝ) (S : Submodule ℂ (ClassFiber N)) (W : Set ℝ) :
    windowCompression volume (actualClassMode N c S) W =
      (classFrame S)ᴴ * actualClassWindowGram N c W * classFrame S := by
  ext i j
  let v := unfoldedClassFeature N c
  let U := classFrame S
  let C (k l : Fin N) := conj (U k i) * U l j
  let f (k l : Fin N) (x : ℝ) := C k l * (conj (v k x) * v l x)
  have hi (k l : Fin N) : IntegrableOn (f k l) W volume :=
    ((integrable_cross_of_memLp v (unfoldedClassFeature_memLp N c) k l).const_mul (C k l)).integrableOn
  have he (x : ℝ) : conj (actualClassMode N c S i x) * actualClassMode N c S j x =
      ∑ l, ∑ k, f k l x := by
    simp only [actualClassMode, map_sum, map_mul, mul_sum, sum_mul, f, C, v, U]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro k _
    ring
  change (∫ x in W, conj (actualClassMode N c S i x) * actualClassMode N c S j x) = _
  simp_rw [he]
  rw [integral_finsetSum univ (fun l _ => integrable_finsetSum _ fun k _ => hi k l)]
  simp only [Matrix.mul_apply, sum_mul, Matrix.conjTranspose_apply]
  apply sum_congr rfl
  intro l _
  rw [integral_finsetSum univ (fun k _ => hi k l)]
  apply sum_congr rfl
  intro k _
  change (∫ x in W, C k l * (conj (v k x) * v l x)) =
    star (U k i) * (∫ x in W, conj (v k x) * v l x) * U l j
  rw [integral_const_mul]
  simp only [C, Complex.star_def]
  ring

private theorem classFrame_conjTranspose_mul {N : ℕ} (S : Submodule ℂ (ClassFiber N)) :
    (classFrame S)ᴴ * classFrame S = 1 := by
  ext i j
  let b := stdOrthonormalBasis ℂ S
  calc
    _ = inner ℂ ((b i : S) : ClassFiber N) ((b j : S) : ClassFiber N) := by
      rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
      apply Finset.sum_congr rfl
      intro r _
      change star (((b i : S) : ClassFiber N) r) * (((b j : S) : ClassFiber N) r) = _
      exact mul_comm _ _
    _ = _ := (orthonormal_iff_ite.mp b.orthonormal) i j

private theorem actualClassMode_gram {N : ℕ} (c : ℝ) (S : Submodule ℂ (ClassFiber N))
    (i j : FrameIndex S) :
    (∫ x, conj (actualClassMode N c S i x) * actualClassMode N c S j x) =
      if i = j then 1 else 0 := by
  have hfull : actualClassWindowGram N c Set.univ = 1 := by
    ext r s
    change (∫ x in Set.univ, conj (unfoldedClassFeature N c r x) * unfoldedClassFeature N c s x) = _
    rw [setIntegral_univ, Matrix.one_apply]
    exact unfoldedClassFeature_gram N c r s
  have h := actualClassMode_window_eq c S Set.univ
  rw [hfull, Matrix.mul_one, classFrame_conjTranspose_mul] at h
  have h' := congrFun (congrFun h i) j
  change (∫ x in Set.univ, conj (actualClassMode N c S i x) * actualClassMode N c S j x) = _ at h'
  simpa only [setIntegral_univ, Matrix.one_apply] using h'

/-- The labeled projection law in orthonormal coordinates on the actual class subspace. -/
def actualClassLaw (N : ℕ) (c : ℝ) (S : Submodule ℂ (ClassFiber N)) :
    Measure (Fin (Module.finrank ℂ S) → ℝ) :=
  law volume (actualClassMode N c S)

theorem actualClassLaw_probability (N : ℕ) (c : ℝ) (S : Submodule ℂ (ClassFiber N)) :
    IsProbabilityMeasure (actualClassLaw N c S) :=
  isProbabilityMeasure_law_of_orthonormal (actualClassMode N c S) (actualClassMode_memLp c S)
    (actualClassMode_gram c S)

/-- At positive auxiliary intensity the origin row defines the removed complex line. -/
theorem chartClassVector_origin_ne_zero_of_pos {N : ℕ} {c : ℝ}
    (h : 0 < (unfoldedResidueKernel N c 0 0).re) : chartClassVector N c 0 ≠ 0 := by
  intro hz
  have he := chartClassVector_inner N c 0 0
  rw [hz, inner_zero_left] at he
  rw [← he] at h
  exact (lt_irrefl (0 : ℝ)) h

/-- Projection law with the auxiliary reduced-Palm Schur kernel at a
positive-intensity origin. Its correlation kernel is identified by
`actualPalmMode_kernel`. -/
def positiveIntensityPalmLaw (N : ℕ) (c : ℝ)
    (_h : 0 < (unfoldedResidueKernel N c 0 0).re) :=
  actualClassLaw N c (palmClassSpace N c)

theorem auxiliaryOrigin_eventually_positive (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (c : ℝ) :
    ∀ᶠ j in atTop, 0 < (unfoldedResidueKernel (N j) c 0 0).re := by
  have h : Tendsto (fun j => unfoldedResidueKernel (N j) c 0 0) atTop (𝓝 (1 : ℂ)) := by
    simpa using unfoldedResidueKernel_tendsto N hN c 0 0
  have hr : Tendsto (fun j => (unfoldedResidueKernel (N j) c 0 0).re) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def, Complex.one_re] using (Complex.continuous_re.tendsto 1).comp h
  exact hr.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))

/-- The common representative is the Gram dual of the mode-space window. -/
private theorem classWindowRepresentative_eq_frame {N : ℕ} (c : ℝ) (I : Set ℝ)
    (S : Submodule ℂ (ClassFiber N)) :
    let H := CFC.sqrt (actualClassWindowGram N c I)
    let U := classFrame S
    classWindowRepresentative N c I S = (H * U) * (Uᴴ * H) := by
  let B := actualClassWindowGram N c I
  let H := CFC.sqrt B
  let U := classFrame S
  let b := stdOrthonormalBasis ℂ S
  let v (j : Fin N) : S := S.orthogonalProjectionOnto (classWindowRootColumn N c I j)
  have hH : Hᴴ = H := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have hc : Matrix.of (fun i j => b.repr (v j) i) = Uᴴ * H := by
    ext i j
    change b.repr (S.orthogonalProjectionOnto (classWindowRootColumn N c I j)) i = _
    rw [b.repr_apply_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
    apply sum_congr rfl
    intro r _
    change H r j * star (U r i) = star (U r i) * H r j
    exact mul_comm _ _
  have hg := Matrix.gram_eq_conjTranspose_mul b v
  change Matrix.gram ℂ v =
    (Matrix.of (fun i j => b.repr (v j) i))ᴴ * Matrix.of (fun i j => b.repr (v j) i) at hg
  rw [hc, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH] at hg
  exact hg

/-- PGF of the actual law, evaluated on its common finite representative. -/
theorem actualClassLaw_count_generating {N : ℕ} (c : ℝ) (S : Submodule ℂ (ClassFiber N))
    {I : Set ℝ} (hI : MeasurableSet I) (z : ℂ) :
    (∫ x, z ^ windowCount I x ∂actualClassLaw N c S) =
      (1 + (z-1) • classWindowRepresentative N c I S).det := by
  let B := actualClassWindowGram N c I
  let H := CFC.sqrt B
  have hs : H * H = B := by
    rw [← pow_two]
    exact CFC.sq_sqrt B (actualClassWindowGram_posSemidef N c I).nonneg
  have h := windowCount_generating_det (actualClassMode N c S) (actualClassMode_memLp c S)
    (actualClassMode_gram c S) hI z
  rw [actualClassMode_window_eq] at h
  rw [classWindowRepresentative_eq_frame]
  exact h.trans (windowRootFrame_det H B (classFrame S) hs (z-1)).symm

theorem actualClassLaw_thinnedVoidDet {N : ℕ} (c : ℝ) (S : Submodule ℂ (ClassFiber N))
    {I : Set ℝ} (hI : MeasurableSet I) (q : ℝ) :
    (∫ x, (1-q) ^ windowCount I x ∂actualClassLaw N c S) =
      thinnedVoidDet (classWindowRepresentative N c I S) q := by
  have h := actualClassLaw_count_generating c S hI (((1-q : ℝ) : ℂ))
  have he : (∫ x, ((1-q : ℝ) : ℂ) ^ windowCount I x ∂actualClassLaw N c S) =
      ((∫ x, (1-q) ^ windowCount I x ∂actualClassLaw N c S : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_pow]
    exact integral_complex_ofReal
  rw [he] at h
  have hq : ((1-q : ℝ) : ℂ) - 1 = -(q : ℂ) := by push_cast; ring
  rw [hq, neg_smul, ← sub_eq_add_neg] at h
  simpa only [Complex.ofReal_re, thinnedVoidDet] using congrArg Complex.re h

/-- Count PGFs of the legal law and the positive-intensity auxiliary reduced-Palm
projection law. The conditioning point belongs to the unrestricted class process. -/
theorem actualLegalPalm_count_pgf_gap_bounds (N : ℕ) (c : ℝ)
    (hz : riemannZeta (MellinFrequency.criticalPoint c) = 0)
    (hOrigin : 0 < (unfoldedResidueKernel N c 0 0).re)
    {I : Set ℝ} (hI : MeasurableSet I) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let V := complexLegalClassSpace N
    let P := palmClassSpace N c
    let A := classWindowRepresentative N c I V
    let Q := classWindowRepresentative N c I P
    let legalPGF := ∫ x, (1-q) ^ windowCount I x ∂actualClassLaw N c V
    let palmPGF := ∫ x, (1-q) ^ windowCount I x ∂positiveIntensityPalmLaw N c hOrigin
    q * palmPGF * RHLinalg.rtrace (Q-A) ≤ legalPGF - palmPGF ∧
      legalPGF - palmPGF ≤ q * RHLinalg.rtrace (Q-A) := by
  dsimp only [positiveIntensityPalmLaw]
  rw [actualClassLaw_thinnedVoidDet c (complexLegalClassSpace N) hI,
    actualClassLaw_thinnedVoidDet c (palmClassSpace N c) hI]
  exact RiemannResearch.WindowComparison.thinnedVoidDet_trace_gap_bounds
    (classWindowRepresentative_pos N c I _) (classWindowRepresentative_pos N c I _)
    (actualLegalWindow_le_reducedPalm N c hz I)
    (actualClassWindowRepresentative_contraction N c hI _) hq

theorem actualLegalPalm_rtrace_gap_eq_setIntegral (N : ℕ) (c : ℝ) (I : Set ℝ) :
    RHLinalg.rtrace (classWindowRepresentative N c I (palmClassSpace N c) -
      classWindowRepresentative N c I (complexLegalClassSpace N)) =
        ∫ x in I, (palmAtOrigin (unfoldedResidueKernel N c) x x).re - legalQuotientDiagonal N c x := by
  have hp : Integrable (fun x => (palmAtOrigin (unfoldedResidueKernel N c) x x).re) := by
    apply (kernel_diagonal_integrable (actualClassMode N c (palmClassSpace N c))
      (actualClassMode_memLp c (palmClassSpace N c))).re.congr
    exact Filter.Eventually.of_forall fun x => congrArg Complex.re (actualPalmMode_kernel N c x x)
  have hl : Integrable (legalQuotientDiagonal N c) := by
    apply (kernel_diagonal_integrable (actualClassMode N c (complexLegalClassSpace N))
      (actualClassMode_memLp c (complexLegalClassSpace N))).re.congr
    refine Filter.Eventually.of_forall fun x => ?_
    exact (congrArg Complex.re (actualLegalMode_kernel N c x x)).trans
      (legalClassKernel_diag_eq_legalQuotientDiagonal N c x)
  change (_ - _ : Matrix (Fin N) (Fin N) ℂ).trace.re = _
  rw [Matrix.trace_sub, Complex.sub_re, actualPalmWindow_trace, actualLegalWindow_trace,
    integral_sub hp.integrableOn hl.integrableOn]

/-- The Palm-minus-legal intensity integral appearing in the spatial asymptotics bounds
the difference of the two actual count PGFs at every positive-intensity critical center. -/
theorem actualLegalPalm_count_pgf_integral_gap_bounds (N : ℕ) (c : ℝ)
    (hz : riemannZeta (MellinFrequency.criticalPoint c) = 0)
    (hOrigin : 0 < (unfoldedResidueKernel N c 0 0).re)
    {I : Set ℝ} (hI : MeasurableSet I) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let gap := ∫ x in I, (palmAtOrigin (unfoldedResidueKernel N c) x x).re - legalQuotientDiagonal N c x
    let legalPGF := ∫ x, (1-q) ^ windowCount I x ∂actualClassLaw N c (complexLegalClassSpace N)
    let palmPGF := ∫ x, (1-q) ^ windowCount I x ∂positiveIntensityPalmLaw N c hOrigin
    q * palmPGF * gap ≤ legalPGF - palmPGF ∧ legalPGF - palmPGF ≤ q * gap := by
  have h := actualLegalPalm_count_pgf_gap_bounds N c hz hOrigin hI hq
  dsimp only at h ⊢
  rwa [actualLegalPalm_rtrace_gap_eq_setIntegral] at h

end RiemannResearch.RH.Pareto.ResidueMellin
