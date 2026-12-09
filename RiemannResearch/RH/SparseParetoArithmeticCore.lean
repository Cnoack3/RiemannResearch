import RiemannResearch.RH.SparseParetoWindowCompression
import RiemannResearch.RH.SparseParetoMellinFredholm
import RiemannResearch.RH.MellinLegalPalmRepulsion
import RiemannResearch.Analysis.PrimeOrdinatePhaseGram
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Weighted arithmetic cores of the sparse Pareto Mellin projection

The sparse projection uses the least-eligible conductor sequence. The weighted
unitary intertwines the selected modes and preserves the local Gram minors.
Pointwise convergence on arbitrary ordinates uses a compact majorant.
Names ending in Target specify the precise analytic statements.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators ComplexConjugate Topology

namespace RiemannResearch.RH.Pareto.SparseMellin.ArithmeticCore

open MellinFrequency
open RiemannResearch.Analysis.HilbertNuclear
open RiemannResearch.Analysis.SquareSummableSynthesis (rankOne)

/-! ## The multiplication unitary -/

def weight (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (‖zetaEnvelope t‖ ^ 2)

def weighted (m : Measure ℝ) : Measure ℝ := m.withDensity weight

abbrev coreMeasure := weighted frequencyMeasure
abbrev CoreSpace := Lp ℂ 2 coreMeasure
abbrev CoreWindow (B : Set ℝ) := Lp ℂ 2 (weighted (frequencyMeasure.restrict B))

instance coreMeasure_sigmaFinite : SigmaFinite coreMeasure :=
  SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

theorem continuous_envelope : Continuous zetaEnvelope := by
  have hs : Continuous criticalPoint := by unfold criticalPoint; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (actualMellinZetaQuotient_analyticAt t).continuousAt.comp hs.continuousAt

theorem measurable_weight : Measurable weight :=
  ENNReal.continuous_ofReal.measurable.comp (continuous_envelope.norm.pow 2).measurable

theorem envelope_ne_zero_ae : ∀ᵐ t ∂frequencyMeasure, zetaEnvelope t ≠ 0 :=
  zeta_ne_zero_ae.mono fun t ht => div_ne_zero ht (criticalPoint_ne_zero t)

private theorem base_ae {m : Measure ℝ} (hn : ∀ᵐ t ∂m, zetaEnvelope t ≠ 0)
    {p : ℝ → Prop} (h : ∀ᵐ t ∂weighted m, p t) : ∀ᵐ t ∂m, p t := by
  have hw := (ae_withDensity_iff measurable_weight).mp h
  filter_upwards [hw, hn] with t ht he
  exact ht (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr he))).ne'

theorem window_measure_eq {B : Set ℝ} (hB : MeasurableSet B) :
    coreMeasure.restrict B = weighted (frequencyMeasure.restrict B) :=
  restrict_withDensity hB weight

theorem weighted_integral_sq (m : Measure ℝ) (f : ℝ → ℂ) :
    (∫ t, ‖f t‖ ^ 2 ∂(weighted m)) = ∫ t, ‖zetaEnvelope t * f t‖ ^ 2 ∂m := by
  rw [weighted, integral_withDensity_eq_integral_toReal_smul measurable_weight
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [weight, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, norm_mul, mul_pow]

theorem memLp_weighted_iff (m : Measure ℝ) {f : ℝ → ℂ} (hf : StronglyMeasurable f) :
    MemLp f 2 (weighted m) ↔ MemLp (fun t => zetaEnvelope t * f t) 2 m := by
  have hm : StronglyMeasurable (fun t => zetaEnvelope t * f t) :=
    (continuous_envelope.measurable.mul hf.measurable).stronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable,
    memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, weighted,
    integrable_withDensity_iff_integrable_smul' measurable_weight
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [weight, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, norm_mul, mul_pow]

def multiply (m : Measure ℝ) (f : Lp ℂ 2 (weighted m)) : Lp ℂ 2 m :=
  ((memLp_weighted_iff m (Lp.stronglyMeasurable f)).1 (Lp.memLp f)).toLp
    (fun t => zetaEnvelope t * f t)

theorem multiply_ae (m : Measure ℝ) (f : Lp ℂ 2 (weighted m)) :
    ⇑(multiply m f) =ᵐ[m] fun t => zetaEnvelope t * f t :=
  ((memLp_weighted_iff m (Lp.stronglyMeasurable f)).1 (Lp.memLp f)).coeFn_toLp

private theorem lp_norm_sq (m : Measure ℝ) (f : Lp ℂ 2 m) :
    ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂m := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

def multiplyIsometry (m : Measure ℝ) (hn : ∀ᵐ t ∂m, zetaEnvelope t ≠ 0) :
    Lp ℂ 2 (weighted m) →ₗᵢ[ℂ] Lp ℂ 2 m where
  toFun := multiply m
  map_add' f g := by
    apply Lp.ext
    filter_upwards [multiply_ae m (f + g), base_ae hn (Lp.coeFn_add f g),
      Lp.coeFn_add (multiply m f) (multiply m g), multiply_ae m f, multiply_ae m g]
      with t ha hab hb hf hg
    simp only [Pi.add_apply] at *
    rw [ha, hab, hb, hf, hg, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [multiply_ae m (c • f), base_ae hn (Lp.coeFn_smul c f),
      Lp.coeFn_smul c (multiply m f), multiply_ae m f] with t ha hab hb hf
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul] at *
    rw [ha, hab, hb, hf]
    ring
  norm_map' f := by
    have h : ‖multiply m f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [lp_norm_sq m (multiply m f), lp_norm_sq (weighted m) f, weighted_integral_sq]
      exact integral_congr_ae ((multiply_ae m f).mono fun _ ht =>
        congrArg (fun z : ℂ => ‖z‖ ^ 2) ht)
    change ‖multiply m f‖ = ‖f‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def envelopeUnitary (m : Measure ℝ) (hn : ∀ᵐ t ∂m, zetaEnvelope t ≠ 0) :
    Lp ℂ 2 (weighted m) ≃ₗᵢ[ℂ] Lp ℂ 2 m := by
  apply LinearIsometryEquiv.ofSurjective (multiplyIsometry m hn)
  intro g
  let f : ℝ → ℂ := fun t => g t / zetaEnvelope t
  have hf : StronglyMeasurable f :=
    ((Lp.stronglyMeasurable g).measurable.div continuous_envelope.measurable).stronglyMeasurable
  have he : (fun t => zetaEnvelope t * f t) =ᵐ[m] ⇑g := by
    filter_upwards [hn] with t ht
    dsimp [f]
    field_simp [ht]
  have hmem : MemLp f 2 (weighted m) :=
    (memLp_weighted_iff m hf).2 ((memLp_congr_ae he).2 (Lp.memLp g))
  refine ⟨hmem.toLp f, Lp.ext ?_⟩
  change ⇑(multiply m (hmem.toLp f)) =ᵐ[m] ⇑g
  filter_upwards [multiply_ae m (hmem.toLp f), base_ae hn hmem.coeFn_toLp, he]
    with t ht hft hprod
  exact ht.trans ((congrArg (zetaEnvelope t * ·) hft).trans hprod)

theorem envelopeUnitary_ae (m : Measure ℝ) (hn : ∀ᵐ t ∂m, zetaEnvelope t ≠ 0)
    (f : Lp ℂ 2 (weighted m)) :
    ⇑(envelopeUnitary m hn f) =ᵐ[m] fun t => zetaEnvelope t * f t :=
  multiply_ae m f

def globalUnitary : CoreSpace ≃ₗᵢ[ℂ] Space := envelopeUnitary _ envelope_ne_zero_ae

def windowUnitary (B : Set ℝ) : CoreWindow B ≃ₗᵢ[ℂ] WindowSpace B :=
  envelopeUnitary _ (ae_restrict_of_ae envelope_ne_zero_ae)

/-! ## Local masses and positive nuclear series -/

def coreMass (B : Set ℝ) (k : ℕ) : ℝ := ∫ t in B, ‖arithmeticCore k t‖ ^ 2 ∂coreMeasure

theorem coreMass_eq {B : Set ℝ} (hm : MeasurableSet B) (k : ℕ) :
    coreMass B k = mass B k := by
  change (∫ t, ‖arithmeticCore k t‖ ^ 2 ∂(coreMeasure.restrict B)) =
    ∫ t, ‖feature k t‖ ^ 2 ∂(frequencyMeasure.restrict B)
  rw [window_measure_eq hm, weighted_integral_sq]
  simp only [feature_factorization]

theorem coreMode_continuous (k : ℕ) : Continuous (arithmeticCore k) := by
  have hc : Continuous criticalPoint := by unfold criticalPoint; fun_prop
  have hr (i : ℕ) : Continuous (residueSymbol i) := by
    have hi : ((i + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact continuous_const.sub (hc.neg.const_cpow (.inl hi))
  unfold arithmeticCore
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (hr i.val))

theorem coreMode_memLp (k : ℕ) : MemLp (arithmeticCore k) 2 coreMeasure := by
  apply (memLp_weighted_iff frequencyMeasure (coreMode_continuous k).stronglyMeasurable).2
  have h : MemLp (feature k) 2 frequencyMeasure := modeFeature_memLp (index k)
  exact (memLp_congr_ae (Eventually.of_forall (feature_factorization k))).1 h

theorem coreMode_sq_integrable (k : ℕ) :
    Integrable (fun t => ‖arithmeticCore k t‖ ^ 2) coreMeasure :=
  (memLp_two_iff_integrable_sq_norm
    (coreMode_continuous k).measurable.aestronglyMeasurable).1 (coreMode_memLp k)

def coreVector (k : ℕ) : CoreSpace := (coreMode_memLp k).toLp (arithmeticCore k)

theorem unitary_on_coreVector (k : ℕ) : globalUnitary (coreVector k) = vector k := by
  apply Lp.ext
  have hc : ⇑(coreVector k) =ᵐ[coreMeasure] arithmeticCore k := (coreMode_memLp k).coeFn_toLp
  filter_upwards [envelopeUnitary_ae _ envelope_ne_zero_ae (coreVector k),
    base_ae envelope_ne_zero_ae hc, vector_ae k] with t he ha hv
  exact he.trans ((congrArg (zetaEnvelope t * ·) ha).trans
    ((feature_factorization k t).symm.trans hv.symm))

theorem coreVector_orthonormal : Orthonormal ℂ coreVector := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [← globalUnitary.inner_map_map (coreVector i) (coreVector j), unitary_on_coreVector,
    unitary_on_coreVector]
  exact (orthonormal_iff_ite.mp vector_orthonormal) i j

section Conjugation
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def pullOperator (U : H ≃ₗᵢ[ℂ] K) : (K →L[ℂ] K) ≃L[ℂ] (H →L[ℂ] H) :=
  U.symm.toContinuousLinearEquiv.arrowCongr U.symm.toContinuousLinearEquiv

theorem pull_rankOne (U : H ≃ₗᵢ[ℂ] K) (a b : K) :
    pullOperator U (rankOne a b) = rankOne (U.symm a) (U.symm b) := by
  apply ContinuousLinearMap.ext
  intro x
  change U.symm (inner ℂ b (U x) • a) = inner ℂ (U.symm b) x • U.symm a
  rw [map_smul]
  have hi := U.inner_map_map (U.symm b) x
  rw [U.apply_symm_apply] at hi
  rw [hi]
end Conjugation

def coreProjection : CoreSpace →L[ℂ] CoreSpace := pullOperator globalUnitary projection
def coreCompression (B : Set ℝ) : CoreWindow B →L[ℂ] CoreWindow B :=
  pullOperator (windowUnitary B) (compression B)
def coreHead (B : Set ℝ) (N : ℕ) : CoreWindow B →L[ℂ] CoreWindow B :=
  pullOperator (windowUnitary B) (head B N)

theorem core_tail_traceNorm {B : Set ℝ} {R : ℕ} (hm : MeasurableSet B)
    (hB : B ⊆ box R) (N : ℕ) :
    traceNorm (coreCompression B - coreHead B N) =
      ENNReal.ofReal (∑' k : ℕ, coreMass B (k + N)) := by
  let U := windowUnitary B
  let c := fun k : ℕ => U.symm (column B (k + N))
  have hsq (k : ℕ) : ‖c k‖ ^ 2 = mass B (k + N) := by
    dsimp only [c]
    rw [U.symm.norm_map, column_sq]
  have hs : Summable (fun k => ‖c k‖ ^ 2) := by
    simpa only [hsq] using (summable_nat_add_iff N).2 (mass_summable hB)
  have hseries : HasSum (fun k => pullOperator U
      (rankOne (column B (k + N)) (column B (k + N))))
      (pullOperator U (compression B - head B N)) :=
    (pullOperator U).toContinuousLinearMap.hasSum (compression_tail_hasSum hB N)
  have ht : HasSum (fun k => rankOne (c k) (c k)) (coreCompression B - coreHead B N) := by
    simpa only [map_sub, pull_rankOne, c, U, coreCompression, coreHead] using hseries
  rw [traceNorm_eq_tsum_sq_of_hasSum c hs ht]
  simp only [hsq, coreMass_eq hm]

theorem core_tail_traceNorm_integral {B : Set ℝ} {R : ℕ} (hm : MeasurableSet B)
    (hB : B ⊆ box R) (N : ℕ) :
    traceNorm (coreCompression B - coreHead B N) =
      ENNReal.ofReal (∫ t in B, ∑' n : ℕ, ‖arithmeticCore (n + N) t‖ ^ 2 ∂coreMeasure) := by
  rw [core_tail_traceNorm hm hB N]
  apply congrArg ENNReal.ofReal
  have hs : Summable (fun n : ℕ => ∫ t in B, ‖‖arithmeticCore (n + N) t‖ ^ 2‖ ∂coreMeasure) := by
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    change Summable (fun n : ℕ => coreMass B (n + N))
    simpa only [coreMass_eq hm] using (summable_nat_add_iff N).2 (mass_summable hB)
  exact integral_tsum_of_summable_integral_norm
    (fun n => (coreMode_sq_integrable (n + N)).integrableOn) hs

/-! ## The Fredholm series from weighted Gram integrals -/

def coreGramEntry (B : Set ℝ) (i j : ℕ) : ℂ :=
  ∫ t in B, star (arithmeticCore i t) * arithmeticCore j t ∂coreMeasure

private theorem weight_pair (e x y : ℂ) :
    (‖e‖ ^ 2 : ℝ) • (star x * y) = star (e * x) * (e * y) := by
  change ((‖e‖ ^ 2 : ℝ) : ℂ) * (star x * y) = _
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [Complex.star_def, map_mul]
  ring

theorem coreGramEntry_eq {B : Set ℝ} (hm : MeasurableSet B) (i j : ℕ) :
    coreGramEntry B i j = inner ℂ (column B i) (column B j) := by
  unfold coreGramEntry
  rw [window_measure_eq hm, weighted, integral_withDensity_eq_integral_toReal_smul
    measurable_weight (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [column_ae B i, column_ae B j] with t hi hj
  rw [hi, hj]
  simp only [weight, ENNReal.toReal_ofReal (sq_nonneg _), feature_factorization, weight_pair,
    RCLike.inner_apply]
  exact mul_comm _ _

def coreMinor (B : Set ℝ) (S : Finset ℕ) : ℂ :=
  (Matrix.of (fun i j : S => coreGramEntry B i.val j.val)).det

theorem coreMinor_eq {B : Set ℝ} (hm : MeasurableSet B) (S : Finset ℕ) :
    coreMinor B S = localMinor B S := by
  unfold coreMinor localMinor
  apply congrArg Matrix.det
  ext i j
  exact coreGramEntry_eq hm i.val j.val

def coreFredholm (B : Set ℝ) (w : ℂ) : ℂ :=
  ∑' S : Finset ℕ, w ^ S.card * coreMinor B S

theorem coreFredholm_eq {B : Set ℝ} (hm : MeasurableSet B) (w : ℂ) :
    coreFredholm B w = localFredholm B w := by
  simp only [coreFredholm, localFredholm, minorTerm, coreMinor_eq hm]

theorem coreFredholm_norm_summable {B : Set ℝ} {R : ℕ} (hm : MeasurableSet B)
    (hB : B ⊆ box R) (w : ℂ) :
    Summable (fun S : Finset ℕ => ‖w ^ S.card * coreMinor B S‖) := by
  simpa only [minorTerm, coreMinor_eq hm] using fredholm_norm_summable hB w

theorem coreFredholm_error {B : Set ℝ} {R N : ℕ} (hm : MeasurableSet B)
    (hB : B ⊆ box R) (hN : R ≤ N) (w : ℂ) :
    ‖coreFredholm B w - prefixPolynomial B w N‖ ≤
      (‖w‖ * Real.exp (‖w‖ * ∑' i, coreMass B i)) * (2 * (1 / 2 : ℝ) ^ N) := by
  simpa only [coreFredholm_eq hm, coreMass_eq hm] using localFredholm_error hB hN w

theorem core_count_pgf_tendsto {B : Set ℝ} {R : ℕ} (hm : MeasurableSet B)
    (hB : B ⊆ box R) (z : ℂ) :
    Tendsto (fun N => ∫ x, z ^ ProbabilityTheory.ContinuousProjectionDPP.windowCount B x
      ∂(finiteLaw N)) atTop (𝓝 (coreFredholm B (z - 1))) := by
  rw [coreFredholm_eq hm]
  exact count_pgf_tendsto hB hm z

/-! ## Canonical feature rows and their finite kernels -/

def CoreGood (t : ℝ) : Prop := Summable (fun k => ‖arithmeticCore k t‖ ^ 2)

open Classical in
def coreRow (t : ℝ) : CoeffSpace :=
  if h : CoreGood t then
    ⟨fun k => arithmeticCore k t, (memℓp_gen_iff (by norm_num)).2 (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, CoreGood] using h)⟩
  else 0

theorem coreRow_coord {t : ℝ} (ht : CoreGood t) (k : ℕ) :
    coreRow t k = arithmeticCore k t := by simp [coreRow, ht]

def coreKernel (t u : ℝ) : ℂ := inner ℂ (coreRow u) (coreRow t)

def coreKernelN (N : ℕ) (t u : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, arithmeticCore k t * star (arithmeticCore k u)

theorem finite_kernel_factor (N : ℕ) (t u : ℝ) :
    (∑ k ∈ Finset.range N, feature k t * star (feature k u)) =
      zetaEnvelope t * coreKernelN N t u * star (zetaEnvelope u) := by
  simp only [feature_factorization, coreKernelN, star_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem core_kernel_hasSum {t u : ℝ} (ht : CoreGood t) (hu : CoreGood u) :
    HasSum (fun k => arithmeticCore k t * star (arithmeticCore k u)) (coreKernel t u) := by
  change HasSum (fun k => arithmeticCore k t * (starRingEnd ℂ) (arithmeticCore k u))
    (inner ℂ (coreRow u) (coreRow t))
  simpa only [RCLike.inner_apply, coreRow_coord ht, coreRow_coord hu, mul_comm]
    using (lp.hasSum_inner (𝕜 := ℂ) (coreRow u) (coreRow t))

theorem coreKernelN_tendsto {t u : ℝ} (ht : CoreGood t) (hu : CoreGood u) :
    Tendsto (fun N => coreKernelN N t u) atTop (𝓝 (coreKernel t u)) :=
  (core_kernel_hasSum ht hu).tendsto_sum_nat

theorem sparse_good_of_core_good {t : ℝ} (ht : CoreGood t) : Good t := by
  change Summable (fun k => ‖arithmeticCore k t‖ ^ 2) at ht
  simpa only [Good, feature_factorization, norm_mul, mul_pow] using
    ht.mul_left (‖zetaEnvelope t‖ ^ 2)

theorem kernel_factor_on_coreGood {t u : ℝ} (ht : CoreGood t) (hu : CoreGood u) :
    sparseKernel t u = zetaEnvelope t * coreKernel t u * star (zetaEnvelope u) := by
  have h := ((core_kernel_hasSum ht hu).mul_left (zetaEnvelope t)).mul_right (star (zetaEnvelope u))
  have he : (fun k => feature k t * star (feature k u)) =
      (fun k => (zetaEnvelope t * (arithmeticCore k t * star (arithmeticCore k u))) *
        star (zetaEnvelope u)) := by
    funext k
    simp only [feature_factorization, star_mul]
    ring
  have hs := kernel_hasSum (sparse_good_of_core_good ht) (sparse_good_of_core_good hu)
  rw [he] at hs
  exact hs.unique h

/-- The two factors per height give exactly the new product reference density. -/
theorem tuple_det_factor (q : ℕ) (x : Fin q → ℝ) (hx : ∀ i, CoreGood (x i)) :
    (Matrix.of (fun i j => sparseKernel (x i) (x j))).det =
      (∏ i, zetaEnvelope (x i)) * (∏ j, star (zetaEnvelope (x j))) *
        (Matrix.of (fun i j => coreKernel (x i) (x j))).det := by
  let A := Matrix.of (fun i j => coreKernel (x i) (x j))
  let T := Matrix.of (fun i j => star (zetaEnvelope (x j)) * A i j)
  have he : Matrix.of (fun i j => sparseKernel (x i) (x j)) =
      Matrix.of (fun i j => zetaEnvelope (x i) * T i j) := by
    ext i j
    change sparseKernel (x i) (x j) = zetaEnvelope (x i) *
      (star (zetaEnvelope (x j)) * coreKernel (x i) (x j))
    rw [kernel_factor_on_coreGood (hx i) (hx j)]
    ring
  rw [he, Matrix.det_mul_column, show T.det = (∏ j, star (zetaEnvelope (x j))) * A.det
    from Matrix.det_mul_row _ A]
  dsimp only [A]
  ring

def correlationMeasure (m : Measure ℝ) [SigmaFinite m] (K : ℝ → ℝ → ℂ) (q : ℕ) :
    Measure (Fin q → ℝ) :=
  (Measure.pi (fun _ : Fin q => m)).withDensity
    (fun x => ENNReal.ofReal ((Matrix.of (fun i j => K (x i) (x j))).det.re))

def CorrelationMeasureTarget : Prop := ∀ q : ℕ,
  correlationMeasure coreMeasure coreKernel q = correlationMeasure frequencyMeasure sparseKernel q

/-! ## Analytic estimates for the least-eligible sequence (paper Sections 4 and 5) -/

def IndexBoundTarget : Prop := ∀ k : ℕ, index k + 2 ≤ 4096 * 4 ^ k

/-- The prefix inequality needed for the finite block in the index argument. -/
theorem full_box_mass_bound (k n : ℕ) [IsFiniteMeasure (frequencyMeasure.restrict (box k))] :
    (∑ j ∈ Finset.range n, MellinSpectralMass.localMellinModeMass (box k) j) ≤
      frequencyMeasure.real (box k) * (4 * Real.log ((n : ℝ) + 1) + 256) := by
  have hmode (j : ℕ) : Integrable (fun t => ‖modeFeature j t‖ ^ 2) frequencyMeasure :=
    (memLp_two_iff_integrable_sq_norm
      (modeFeature_continuous j).measurable.aestronglyMeasurable).1 (modeFeature_memLp j)
  have hsum (d : ℕ) : (∑ j ∈ Finset.range d, MellinSpectralMass.localMellinModeMass (box k) j) =
      ∫ t in box k, (MellinFrequency.kernel d t t).re ∂frequencyMeasure := by
    induction d with
    | zero => simp [diagonal_eq_sum_norm_sq]
    | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      simp_rw [diagonal_succ_add_mode]
      exact (integral_add (diagonal_integrable d).integrableOn (hmode d).integrableOn).symm
  rw [hsum]
  calc
    _ ≤ ∫ _ in box k, 4 * Real.log ((n : ℝ) + 1) + 256 ∂frequencyMeasure :=
      integral_mono (diagonal_integrable n).integrableOn (integrable_const _)
        (legal_diagonal_log_upper_four n)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

theorem index_le_candidate (k j : ℕ) (hsep : index k + 2 ≤ j)
    (hm : MellinSpectralMass.localMellinModeMass (box (k + 1)) j ≤ (1 / 2 : ℝ) ^ (k + 1)) :
    index (k + 1) ≤ j := by
  rw [index]
  apply Nat.find_min'
  exact ⟨hsep, hm⟩

def TaylorApproximationTarget : Prop :=
  ∀ (k : ℕ) (c r : ℝ), 0 < r → r ≤ 1 / 2 →
    ∃ P : Polynomial ℂ, P.natDegree ≤ 39 + 7 * k ∧
      ∀ t ∈ Set.Icc (c - r) (c + r), ‖arithmeticCore k t - P.eval (t : ℂ)‖ ≤ (1 / 2 : ℝ) ^ k

def WeightedPolynomialTarget : Prop :=
  ∀ (r : ℝ) (m : ℕ), 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ (c : ℝ) (P : Polynomial ℂ)
    (t : ℝ), t ∈ Set.Icc (c - r) (c + r) →
    ‖P.eval (t : ℂ)‖ ≤ C * ((P.natDegree : ℝ) + 1) ^ (2 * m + 1) *
      Real.sqrt (∫ x in Set.Icc (c - r) (c + r), |x - c| ^ (2 * m) * ‖P.eval (x : ℂ)‖ ^ 2)

/-- Squaring the local estimate in the paper gives a summable geometric majorant. -/
def LocalModeEstimateTarget : Prop := ∀ (c : ℝ) (m : ℕ),
  analyticOrderAt riemannZeta (criticalPoint c) = m →
    ∃ r : ℝ, 0 < r ∧ ∃ D : ℝ, 0 < D ∧ ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (c - r) (c + r) →
      ‖arithmeticCore k t‖ ^ 2 ≤ D * ((k : ℝ) + 1) ^ (4 * m + 2) * (1 / 2 : ℝ) ^ k

/-- A real summable majorant for the actual squared mode on each box. -/
def CompactSquareTarget : Prop := ∀ R : ℕ, ∃ M : ℕ → ℝ, Summable M ∧
  ∀ (k : ℕ) (t : ℝ), t ∈ box R → ‖arithmeticCore k t‖ ^ 2 ≤ M k

theorem coreGood_everywhere_of_compact (h : CompactSquareTarget) (t : ℝ) : CoreGood t := by
  obtain ⟨R, hR⟩ := exists_nat_gt |t|
  obtain ⟨M, hM, hb⟩ := h R
  have ht : t ∈ box R := ⟨(abs_lt.mp hR).1.le, (abs_lt.mp hR).2.le⟩
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => hb k t ht) hM

theorem coreKernel_at_ordinate_of_compact (h : CompactSquareTarget) (γ u : ℝ) :
    Tendsto (fun N => coreKernelN N γ u) atTop (𝓝 (coreKernel γ u)) :=
  coreKernelN_tendsto (coreGood_everywhere_of_compact h γ) (coreGood_everywhere_of_compact h u)

def UniformKernelTarget : Prop :=
  (Continuous (fun p : ℝ × ℝ => coreKernel p.1 p.2)) ∧
  ∀ R : ℕ, TendstoUniformlyOn
    (fun N (p : ℝ × ℝ) => coreKernelN N p.1 p.2)
    (fun p => coreKernel p.1 p.2) atTop (Set.prod (box R) (box R))

def WindowActionTarget : Prop := ∀ (B : Set ℝ), MeasurableSet B → ∀ f : CoreWindow B,
  ⇑(coreCompression B f) =ᵐ[weighted (frequencyMeasure.restrict B)] fun t =>
    ∫ u, coreKernel t u * f u ∂(weighted (frequencyMeasure.restrict B))

/-- Dividing the square-summability test at an individually nonzero envelope. -/
theorem coreGood_of_good_of_ne {t : ℝ} (ht : Good t) (he : zetaEnvelope t ≠ 0) :
    CoreGood t := by
  change Summable (fun k => ‖feature k t‖ ^ 2) at ht
  have hn : ‖zetaEnvelope t‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr he)
  have h := ht.mul_left ((‖zetaEnvelope t‖ ^ 2)⁻¹)
  simpa only [CoreGood, feature_factorization, norm_mul, mul_pow, ← mul_assoc,
    inv_mul_cancel₀ hn, one_mul] using h

theorem coreGood_ae_base : ∀ᵐ t ∂frequencyMeasure, CoreGood t := by
  filter_upwards [good_ae, envelope_ne_zero_ae] with t ht he
  exact coreGood_of_good_of_ne ht he

theorem coreGood_ae : ∀ᵐ t ∂coreMeasure, CoreGood t :=
  (ae_withDensity_iff measurable_weight).2 (coreGood_ae_base.mono fun _ ht _ => ht)

private theorem weighted_section (e k z : ℂ) :
    (‖e‖ ^ 2 : ℝ) • (k * z) = (k * star e) * (e * z) := by
  change ((‖e‖ ^ 2 : ℝ) : ℂ) * (k * z) = _
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  change (e * star e) * (k * z) = _
  ring

/-- Every window input has the indicated a.e. representative. The original
kernel action holds even on unbounded windows. Local trace class is needed
for the count determinant, independently of this identity. -/
theorem coreCompression_apply_eq_kernel_integral (B : Set ℝ) (f : CoreWindow B) :
    ⇑(coreCompression B f) =ᵐ[weighted (frequencyMeasure.restrict B)] fun t =>
      ∫ u, coreKernel t u * f u ∂(weighted (frequencyMeasure.restrict B)) := by
  let m := frequencyMeasure.restrict B
  let U := windowUnitary B
  have hn : ∀ᵐ t ∂m, zetaEnvelope t ≠ 0 := ae_restrict_of_ae envelope_ne_zero_ae
  have hg : ∀ᵐ t ∂m, CoreGood t := ae_restrict_of_ae coreGood_ae_base
  have hu : ⇑(U f) =ᵐ[m] fun t => zetaEnvelope t * f t := envelopeUnitary_ae m hn f
  have hC : U (coreCompression B f) = compression B (U f) := U.apply_symm_apply _
  have hU := envelopeUnitary_ae m hn (coreCompression B f)
  change ⇑(U (coreCompression B f)) =ᵐ[m] _ at hU
  rw [hC] at hU
  have hw (g : ℝ → ℂ) : (∫ u, g u ∂(weighted m)) =
      ∫ u, (weight u).toReal • g u ∂m :=
    integral_withDensity_eq_integral_toReal_smul measurable_weight
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g
  have hi (t : ℝ) (ht : CoreGood t) :
      (∫ u, sparseKernel t u * U f u ∂m) =
        zetaEnvelope t * ∫ u, coreKernel t u * f u ∂(weighted m) := by
    rw [hw (fun u => coreKernel t u * f u), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hu, hg] with u hfu hgu
    change sparseKernel t u * U f u =
      zetaEnvelope t * ((weight u).toReal • (coreKernel t u * f u))
    rw [hfu, kernel_factor_on_coreGood ht hgu]
    simp only [weight, ENNReal.toReal_ofReal (sq_nonneg _), weighted_section]
    ring
  have hbase : ∀ᵐ t ∂m, coreCompression B f t =
      ∫ u, coreKernel t u * f u ∂(weighted m) := by
    filter_upwards [hn, hg, hU, compression_apply_eq_kernel_integral B (U f)]
      with t ht hgt hUt hat
    exact mul_left_cancel₀ ht (hUt.symm.trans (hat.trans (hi t hgt)))
  exact (ae_withDensity_iff measurable_weight).2 (hbase.mono fun _ ht _ => ht)

theorem windowAction : WindowActionTarget :=
  fun B _ f => coreCompression_apply_eq_kernel_integral B f

/-! ## Labeled raw prime phases -/

open RiemannResearch.Analysis in
theorem prime_cancel {p : ℕ} (hp : p.Prime) (t : ℝ) :
    PrimeOrdinatePhaseGram.column p t * (1 / (p : ℂ) - residueSymbol (p - 2) t) =
      (Real.sqrt (p : ℝ) : ℂ)⁻¹ := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hi : p - 2 + 2 = p := Nat.sub_add_cancel hp.two_le
  have hs : (p : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (p : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg p)]
    norm_num [Complex.ofReal_div]
  rw [residueSymbol, hi, sub_sub_cancel, PrimeOrdinatePhaseGram.column_eq_prime_power hp,
    ← Complex.cpow_add _ _ hn]
  rw [show (t : ℂ) * Complex.I + -criticalPoint t = -(1 / 2 : ℂ) by
    unfold criticalPoint; ring, Complex.cpow_neg, hs]

open RiemannResearch.Analysis in
theorem recover_prime_column {p : ℕ} (hp : p.Prime) (t : ℝ) :
    PrimeOrdinatePhaseGram.column p t =
      (Real.sqrt (p : ℝ) : ℂ) * star (1 / (p : ℂ) - residueSymbol (p - 2) t) := by
  let z := PrimeOrdinatePhaseGram.column p t
  let r := 1 / (p : ℂ) - residueSymbol (p - 2) t
  let a : ℂ := Real.sqrt (p : ℝ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)).ne'
  have hz : star z * z = 1 := by
    dsimp only [z]
    rw [PrimeOrdinatePhaseGram.column_pair, sub_self,
      PrimeOrdinatePhaseGram.column_eq_prime_power hp]
    simp
  have hprod : z * r = a⁻¹ := prime_cancel hp t
  have hd : a * r = star z := calc
    _ = (star z * z) * (a * r) := by rw [hz, one_mul]
    _ = star z * (a * (z * r)) := by ring
    _ = star z := by rw [hprod, mul_inv_cancel₀ ha, mul_one]
  change z = a * star r
  calc
    z = star (star z) := (star_star z).symm
    _ = star (a * r) := congrArg star hd.symm
    _ = a * star r := by
      rw [star_mul, show star a = a from Complex.conj_ofReal _, mul_comm]

theorem first_core (t : ℝ) : arithmeticCore 0 t =
    ((2 / Real.sqrt (Real.log 2) : ℝ) : ℂ) * residueSymbol 0 t := by
  unfold arithmeticCore
  simp only [index_zero]
  change (∑ i : Fin 1, (CoefficientStabilization.modeMatrix 1 0 i : ℂ) *
    residueSymbol i.val t) = _
  rw [Fin.sum_univ_one]
  exact congrArg (fun x : ℝ => (x : ℂ) * residueSymbol 0 t) modeCoefficient_two_zero

theorem second_full_mode_omitted (k : ℕ) : index k ≠ 1 := by
  cases k with
  | zero => simp
  | succ k =>
    have h := (index_step k).1
    omega

/-- Full mode coefficients of the raw conductor i+2 in its first complete prefix. -/
def rawCoefficient (i : ℕ) (j : Fin (i + 1)) : ℝ :=
  (IntegerDPP.fullGram (i + 1) * (CoefficientStabilization.modeMatrix (i + 1)).transpose)
    ⟨i, Nat.lt_succ_self _⟩ j

open Classical in
/-- Existence of the actual raw vector and its exact omitted-coordinate norm. -/
def RawDefectTarget : Prop := ∀ i : ℕ, ∃ v : CoreSpace,
  (⇑v =ᵐ[coreMeasure] residueSymbol i) ∧
  ‖v - coreProjection v‖ ^ 2 =
    ∑ j : Fin (i + 1), if j.val ∈ Set.range index then 0 else (rawCoefficient i j)^2

def ConductorThreeDefectTarget : Prop := ∃ v : CoreSpace,
  (⇑v =ᵐ[coreMeasure] residueSymbol 1) ∧ 0 < ‖v - coreProjection v‖ ^ 2

end RiemannResearch.RH.Pareto.SparseMellin.ArithmeticCore
