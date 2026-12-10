import RiemannResearch.RH.ParetoOccupationMoments
import RiemannResearch.Analysis.VanishingTraceDeterminant
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# The window factorial moments are integrals of the actual weighted kernel

On simple point measures, the symmetric factorial measure is determined
by the values on B^k for Borel B. Inclusion-exclusion on unions of disjoint
intervals recovers the values on rectangles off the diagonals. The companion
paper also gives a direct proof for arbitrary nonnegative tuple tests.

The finite Gram bound is the private determinant lemma in
`RH/SparseParetoMellinFredholm.lean` at the pinned base. The argument for
the row and its exceptional set follows `RH/SparseParetoMellin.lean`.
-/

noncomputable section
open MeasureTheory Matrix Filter
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder Topology

namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency
open RiemannResearch.Probability.FiniteSelection
open ProbabilityTheory.ContinuousProjectionDPP

/-- Gram's determinant inequality, with zero columns allowed. -/
private theorem gram_det_bound {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : ι → H) :
    ‖(Matrix.gram ℂ v).det‖ ≤ ∏ i, ‖v i‖ ^ 2 := by
  cases isEmpty_or_nonempty ι with
  | inl h => let := h; simp
  | inr h =>
    let := h
    let r : ι → ℂ := fun i => (‖v i‖ : ℂ)
    let u : ι → H := fun i => (r i)⁻¹ • v i
    let A := Matrix.gram ℂ u
    have hr (i : ι) : ‖r i‖ = ‖v i‖ := by simp [r]
    have hu (i : ι) : ‖u i‖ ≤ 1 := by
      by_cases hi : v i = 0
      · simp [u, hi]
      · simp [u, norm_smul, hr, norm_ne_zero_iff.mpr hi]
    have recover (i : ι) : r i • u i = v i := by
      by_cases hi : v i = 0
      · simp [u, hi]
      · have hn : r i ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi)
        simp [u, smul_smul, hn]
    have hA := Matrix.posSemidef_gram ℂ u
    have htrace : A.trace.re = ∑ i, ‖u i‖ ^ 2 := by
      simp only [A, Matrix.trace, Matrix.diag, Matrix.gram_apply, Complex.re_sum]
      exact Finset.sum_congr rfl (fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (u i)).symm)
    have htr : A.trace.re ≤ (Fintype.card ι : ℝ) := by
      calc
        _ = ∑ i, ‖u i‖ ^ 2 := htrace
        _ ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
        _ = _ := by simp
    have htr0 : 0 ≤ A.trace.re := by
      rw [htrace]
      exact Finset.sum_nonneg (fun i _ => sq_nonneg ‖u i‖)
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hm : A.trace.re / (Fintype.card ι : ℝ) ≤ 1 :=
      (div_le_one hcard).2 htr
    have hd : 0 ≤ A.det.re ∧ A.det.im = 0 := RCLike.nonneg_iff.mp hA.det_nonneg
    have hre : A.det = (A.det.re : ℂ) :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using hd.2)
    have hdet : ‖A.det‖ ≤ 1 := by
      calc
        _ = A.det.re := (congrArg norm hre).trans (Complex.norm_of_nonneg hd.1)
        _ ≤ _ := (RiemannResearch.Analysis.VanishingTraceDeterminant.det_le_mean_trace_pow hA).trans
          (by simpa using pow_le_pow_left₀ (div_nonneg htr0 hcard.le) hm (Fintype.card ι))
    let C : Matrix ι ι ℂ := Matrix.of fun i j => r j * A i j
    have he : Matrix.gram ℂ v = Matrix.of fun i j => r i * C i j := by
      ext i j
      change inner ℂ (v i) (v j) = r i * (r j * inner ℂ (u i) (u j))
      calc
        _ = inner ℂ (r i • u i) (r j • u j) := by rw [recover, recover]
        _ = _ := by
          rw [inner_smul_left, inner_smul_right]
          rw [show (starRingEnd ℂ) (r i) = r i from Complex.conj_ofReal _]
    rw [he, Matrix.det_mul_column, show C.det = (∏ i, r i) * A.det from Matrix.det_mul_row r A]
    simp only [norm_mul, norm_prod, hr]
    calc
      _ ≤ (∏ i, ‖v i‖) * ((∏ i, ‖v i‖) * 1) := by gcongr
      _ = _ := by simp [pow_two, Finset.prod_mul_distrib]

private abbrev F (b : Schedule) := MellinOccupations.feature b.weight
private def scale (b : Schedule) (j : ℕ) : ℂ := (Real.sqrt (b.weight j) : ℂ)

private theorem cross (b : Schedule) (i j : ℕ) :
    (fun t => conj (F b i t) * F b j t) =
    fun t => (scale b i * scale b j) * (conj (modeFeature i t) * modeFeature j t) := by
  funext t
  simp only [F, scale, MellinOccupations.feature, map_mul, Complex.conj_ofReal]
  ring

def diagonalMass (b : Schedule) (t : ℝ) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (‖F b j t‖ ^ 2)

theorem measurable_diagonalMass (b : Schedule) : Measurable (diagonalMass b) :=
  Measurable.tsum fun j => (ENNReal.continuous_ofReal.comp
    ((MellinOccupations.feature_continuous b.weight j).norm.pow 2)).measurable

private theorem mode_norm_integral (j : ℕ) :
    (∫ t, ‖modeFeature j t‖ ^ 2 ∂frequencyMeasure) = 1 := by
  have hd := integral_re (modeFeature_self_product_integrable j)
  rw [frequencyMeasure_gram, if_pos rfl] at hd
  simpa [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re] using hd

theorem diagonalMass_lintegral (b : Schedule) :
    (∫⁻ t, diagonalMass b t ∂frequencyMeasure) = ENNReal.ofReal (∑' j, b.weight j) := by
  have hi (j : ℕ) : (∫⁻ t, ENNReal.ofReal (‖F b j t‖ ^ 2) ∂frequencyMeasure) =
      ENNReal.ofReal (b.weight j) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (MellinOccupations.feature_sq_integrable b.weight
      (fun j => (b.bounds j).1) j) (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [MellinOccupations.feature_norm_sq _ (fun j => (b.bounds j).1),
      integral_const_mul, mode_norm_integral, mul_one]
  have hm (j : ℕ) : Measurable (fun t : ℝ => ENNReal.ofReal (‖F b j t‖ ^ 2)) :=
    (ENNReal.continuous_ofReal.comp
      ((MellinOccupations.feature_continuous b.weight j).norm.pow 2)).measurable
  unfold diagonalMass
  rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
  simp_rw [hi]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun j => (b.bounds j).1) b.summable).symm

private theorem good_ae (b : Schedule) :
    ∀ᵐ t ∂frequencyMeasure, diagonalMass b t ≠ ⊤ :=
  (ae_lt_top (measurable_diagonalMass b)
    (by rw [diagonalMass_lintegral]; exact ENNReal.ofReal_ne_top)).mono (fun _ ht => ht.ne)

private theorem diagonal_integrable (b : Schedule) :
    Integrable (fun t => (diagonalMass b t).toReal) frequencyMeasure :=
  integrable_toReal_of_lintegral_ne_top (measurable_diagonalMass b).aemeasurable
    (by rw [diagonalMass_lintegral]; exact ENNReal.ofReal_ne_top)

private theorem good_summable (b : Schedule) {t : ℝ} (ht : diagonalMass b t ≠ ⊤) :
    Summable (fun j => ‖F b j t‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
    (ENNReal.summable_toReal (f := fun j => ENNReal.ofReal (‖F b j t‖ ^ 2)) ht)

private def goodRow (b : Schedule) (t : ℝ) (ht : diagonalMass b t ≠ ⊤) :
    MellinOccupations.CoeffSpace :=
  ⟨fun j => F b j t, (memℓp_gen_iff (by norm_num)).2 (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using good_summable b ht)⟩

/-- A jointly measurable representative for an arbitrary summable schedule, with zero bad rows. -/
def kernelVersion (b : Schedule) (t u : ℝ) : ℂ :=
  if diagonalMass b t ≠ ⊤ ∧ diagonalMass b u ≠ ⊤ then
    ∑' j, F b j t * star (F b j u) else 0

theorem measurable_kernelVersion (b : Schedule) :
    Measurable (fun z : ℝ × ℝ => kernelVersion b z.1 z.2) := by
  apply Measurable.ite
  · exact (((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage
        ((measurable_diagonalMass b).comp measurable_fst)).compl).inter
      (((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage
        ((measurable_diagonalMass b).comp measurable_snd)).compl)
  · exact Measurable.tsum fun j =>
      (((MellinOccupations.feature_continuous b.weight j).comp continuous_fst).mul
        (((MellinOccupations.feature_continuous b.weight j).comp continuous_snd).star)).measurable
  · exact measurable_const

theorem kernelVersion_eq_native (b : Schedule) (hp : MellinOccupations.PointwiseSummable b.weight)
    (t u : ℝ) : kernelVersion b t u = MellinOccupations.occupationKernel b.weight hp t u := by
  have hg (v : ℝ) : diagonalMass b v ≠ ⊤ := (hp v).tsum_ofReal_ne_top
  rw [kernelVersion, if_pos ⟨hg t, hg u⟩]
  exact (MellinOccupations.occupationKernel_hasSum b.weight hp t u).tsum_eq

private theorem entry_limit (b : Schedule) {t u : ℝ}
    (ht : diagonalMass b t ≠ ⊤) (hu : diagonalMass b u ≠ ⊤) :
    Tendsto (fun n => ProbabilityTheory.ContinuousProjectionDPP.kernel
      (fun i : Fin n => F b i.val) t u) atTop (𝓝 (kernelVersion b t u)) := by
  have hs : HasSum (fun j => F b j t * star (F b j u))
      (inner ℂ (goodRow b u hu) (goodRow b t ht)) := by
    change HasSum (fun j => inner ℂ (goodRow b u hu j) (goodRow b t ht j))
      (inner ℂ (goodRow b u hu) (goodRow b t ht))
    exact lp.hasSum_inner (𝕜 := ℂ) (goodRow b u hu) (goodRow b t ht)
  rw [kernelVersion, if_pos ⟨ht, hu⟩]
  have he (n : ℕ) : ProbabilityTheory.ContinuousProjectionDPP.kernel
      (fun i : Fin n => F b i.val) t u =
      ∑ j ∈ Finset.range n, F b j t * star (F b j u) :=
    (Finset.sum_range (n := n) (fun j => F b j t * star (F b j u))).symm
  simp_rw [he]
  exact hs.summable.hasSum.tendsto_sum_nat

def prefixDensity (b : Schedule) (n k : ℕ) (x : Fin k → ℝ) : ℂ :=
  (Matrix.of (fun i j => ProbabilityTheory.ContinuousProjectionDPP.kernel
    (fun v : Fin n => F b v.val) (x i) (x j))).det

def densityAt (b : Schedule) (k : ℕ) (x : Fin k → ℝ) : ℂ :=
  (Matrix.of fun i j => kernelVersion b (x i) (x j)).det

private theorem density_bound (b : Schedule) (n k : ℕ) (x : Fin k → ℝ)
    (h : ∀ i, diagonalMass b (x i) ≠ ⊤) :
    ‖prefixDensity b n k x‖ ≤ ∏ i, (diagonalMass b (x i)).toReal := by
  let v (i : Fin k) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j => F b j.val (x i))
  have he : prefixDensity b n k x = (Matrix.gram ℂ v).det := by
    unfold prefixDensity
    rw [← Matrix.det_transpose (Matrix.gram ℂ v)]
    apply congrArg Matrix.det
    ext i j
    simp [ProbabilityTheory.ContinuousProjectionDPP.kernel, Matrix.gram_apply, PiLp.inner_apply,
      Matrix.transpose_apply, RCLike.inner_apply, v]
  rw [he]
  apply (gram_det_bound v).trans
  apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
  intro i _
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ j : Fin n, ‖F b j.val (x i)‖ ^ 2) ≤ _
  rw [← Finset.sum_range (n := n) (fun j => ‖F b j (x i)‖ ^ 2), diagonalMass,
    ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  exact (good_summable b (h i)).sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem integral_density_limit (b : Schedule) (B : Set ℝ) (k : ℕ) :
    Tendsto (fun n => ∫ x, prefixDensity b n k x
      ∂(Measure.pi fun _ : Fin k => frequencyMeasure.restrict B)) atTop
      (𝓝 (∫ x, densityAt b k x ∂(Measure.pi fun _ : Fin k => frequencyMeasure.restrict B))) := by
  let μ := frequencyMeasure.restrict B
  have hg : ∀ᵐ t ∂μ, diagonalMass b t ≠ ⊤ := ae_restrict_of_ae (good_ae b)
  have hall : ∀ᵐ x ∂(Measure.pi fun _ : Fin k => μ), ∀ i, diagonalMass b (x i) ≠ ⊤ :=
    ae_all_iff.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => μ) (i := i)).eventually hg
  apply tendsto_integral_of_dominated_convergence (fun x => ∏ i, (diagonalMass b (x i)).toReal)
  · intro n
    apply Continuous.aestronglyMeasurable
    unfold prefixDensity
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun x : Fin k → ℝ =>
      ∑ a : Fin n, F b a.val (x i) * star (F b a.val (x j)))
    exact continuous_finsetSum (Finset.univ : Finset (Fin n)) fun a _ =>
      ((MellinOccupations.feature_continuous b.weight a.val).comp (continuous_apply i)).mul
        (((MellinOccupations.feature_continuous b.weight a.val).comp (continuous_apply j)).star)
  · exact Integrable.fintype_prod (fun _ : Fin k => (diagonal_integrable b).integrableOn)
  · intro n
    exact hall.mono (fun x => density_bound b n k x)
  · filter_upwards [hall] with x hx
    apply (continuous_id.matrix_det.tendsto _).comp
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact entry_limit b (hx i) (hx j)

private def entry (B : Set ℝ) (i j : ℕ) : ℂ :=
  ∫ t in B, conj (modeFeature i t) * modeFeature j t ∂frequencyMeasure

private def scaledEntry (b : Schedule) (B : Set ℝ) (i j : ℕ) : ℂ :=
  scale b i * (scale b j * entry B i j)

private theorem scaled_minor (b : Schedule) (B : Set ℝ) (s : Finset ℕ) :
    (Matrix.of (fun i j : s => scaledEntry b B i.val j.val)).det =
      (∏ j ∈ s, b.weight j) • minor B s := by
  let r (i : s) := scale b i.val
  let C : Matrix s s ℂ := Matrix.of (fun i j => r j * labelledGram B s i j)
  change (Matrix.of (fun i j => r i * C i j)).det = _
  rw [Matrix.det_mul_column, show C.det = (∏ i, r i) * (labelledGram B s).det from
    Matrix.det_mul_row r _, ← mul_assoc, ← Finset.prod_mul_distrib]
  have h (i : s) : r i * r i = (b.weight i.val : ℂ) := by
    change (Real.sqrt (b.weight i) : ℂ) * (Real.sqrt (b.weight i) : ℂ) = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (b.bounds i).1]
  simp only [h, minor, Complex.real_smul, Complex.ofReal_prod]
  exact congrArg (fun z : ℂ => z * (labelledGram B s).det)
    (Finset.prod_coe_sort s (fun j : ℕ => (b.weight j : ℂ)))

private theorem poly_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (w : ℂ) :
    (compressionPolynomial A).eval w = (1 + w • A).det := by
  change (Polynomial.evalRingHom w)
    ((1 + (Polynomial.X : Polynomial ℂ) • A.map Polynomial.C).det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [mul_comm]

theorem prefix_integral_coefficient (b : Schedule) (B : Set ℝ) (k n : ℕ) :
    (∫ x, prefixDensity b n k x ∂(Measure.pi fun _ : Fin k => frequencyMeasure.restrict B)) /
      (k.factorial : ℂ) =
      ∑ s ∈ (Finset.range n).powerset, (∏ j ∈ s, b.weight j) • coefficient B k s := by
  let ψ (i : Fin n) := F b i.val
  let μ := frequencyMeasure.restrict B
  let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have he : Finset.univ.map e = Finset.range n := by
    ext j
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_range.mpr i.isLt
    · intro h
      exact Finset.mem_map.mpr ⟨⟨j, Finset.mem_range.mp h⟩, Finset.mem_univ _, rfl⟩
  have hc (i j : Fin n) : Integrable (fun t => conj (ψ i t) * ψ j t) μ := by
    change Integrable (fun t => conj (F b i.val t) * F b j.val t) μ
    rw [cross]
    have hmode : Integrable (fun t => star (modeFeature i.val t) * modeFeature j.val t) μ :=
      (modeFeature_cross_product_integrable i.val j.val).integrableOn
    simpa only [starRingEnd_apply] using hmode.const_mul (scale b i.val * scale b j.val)
  have hG : featureCrossGram μ ψ = Matrix.of fun i j => scaledEntry b B (e i) (e j) := by
    ext i j
    change (∫ t, conj (F b i.val t) * F b j.val t ∂μ) = _
    rw [cross, integral_const_mul]
    change (scale b i.val * scale b j.val) * entry B i.val j.val = _
    exact mul_assoc _ _ _
  let p : Polynomial ℂ := ∑ s ∈ (Finset.range n).powerset,
    Polynomial.monomial s.card ((∏ j ∈ s, b.weight j) • minor B s)
  have hp : compressionPolynomial (featureCrossGram μ ψ) = p := by
    apply Polynomial.funext
    intro w
    rw [poly_eval, hG, det_labelled_minors _ e (Finset.range n) he]
    simp [p, Polynomial.eval_finsetSum, scaled_minor, mul_comm]
  change (∫ x : Fin k → ℝ, (Matrix.of fun i j => ProbabilityTheory.ContinuousProjectionDPP.kernel
    ψ (x i) (x j)).det ∂(Measure.pi fun _ : Fin k => μ)) / _ = _
  rw [kernel_tupleDet_coefficient ψ hc, hp]
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.card = k <;> simp [coefficient, h]

private theorem range_cofinal :
    Tendsto (fun n : ℕ => (Finset.range n).powerset) atTop atTop := by
  apply tendsto_atTop.2
  intro T
  let D := T.biUnion id
  filter_upwards [eventually_ge_atTop (D.sup id + 1)] with n hn
  intro s hs
  apply Finset.mem_powerset.mpr
  intro i hi
  have hiD : i ∈ D := Finset.mem_biUnion.mpr ⟨s, hs, hi⟩
  have hi' : i ≤ D.sup id := Finset.le_sup (f := id) hiD
  exact Finset.mem_range.mpr (by omega)

/-- The actual count factorial moments agree with the determinant on every diagonal box.
This is a determining class for symmetric factorial measures of a simple point process. -/
theorem factorial_window_kernel (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) (k : ℕ) :
    (∫ c, ((count B c).choose k : ℂ) ∂continuum b) =
      (∫ x, densityAt b k x ∂(Measure.pi fun _ : Fin k => frequencyMeasure.restrict B)) /
        (k.factorial : ℂ) := by
  let a (s : Finset ℕ) : ℂ := (∏ j ∈ s, b.weight j) • coefficient B k s
  have ha : Summable a := by
    apply (summable_products b.weight (fun j => (b.bounds j).1) b.summable).of_norm_bounded
    intro s
    have hc : ‖coefficient B k s‖ ≤ 1 := by
      by_cases h : s.card = k <;> simp [coefficient, h, minor_norm_le_one hB]
    have hp := Finset.prod_nonneg (s := s) (fun j _ => (b.bounds j).1)
    simpa only [a, norm_smul, Real.norm_of_nonneg hp, mul_one] using
      (show ‖(∏ j ∈ s, b.weight j) • coefficient B k s‖ ≤ (∏ j ∈ s, b.weight j) * 1 by
        rw [norm_smul, Real.norm_of_nonneg hp]; exact mul_le_mul_of_nonneg_left hc hp)
  have h1 : Tendsto (fun n => ∑ s ∈ (Finset.range n).powerset, a s) atTop (𝓝 (∑' s, a s)) :=
    (show Tendsto (fun T : Finset (Finset ℕ) => ∑ s ∈ T, a s) atTop (𝓝 (∑' s, a s)) from
      ha.hasSum).comp range_cofinal
  have h2 := (integral_density_limit b B k).div_const (k.factorial : ℂ)
  simp_rw [prefix_integral_coefficient b B k] at h2
  rw [factorial_window b hB k]
  exact tendsto_nhds_unique h1 h2

/-- The count PGF of the constructed law is the determinant-integral Fredholm series. -/
theorem pgf_kernel_series (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) (z : ℂ) :
    (∫ c, z ^ count B c ∂continuum b) =
      ∑' k : ℕ, (z - 1) ^ k * ((∫ x, densityAt b k x
        ∂(Measure.pi fun _ : Fin k => frequencyMeasure.restrict B)) / (k.factorial : ℂ)) := by
  let w := z - 1
  let degree (s : Finset ℕ) := s.card
  have hg (k : ℕ) :
      (∑' s : degree ⁻¹' {k}, term b B w s.val) =
        w ^ k * ((∫ x, densityAt b k x ∂(Measure.pi fun _ : Fin k => frequencyMeasure.restrict B)) /
          (k.factorial : ℂ)) := by
    rw [← factorial_window_kernel b hB k, factorial_window b hB k, tsum_subtype, ← tsum_mul_left]
    apply tsum_congr
    intro s
    by_cases hs : s.card = k
    · simp [degree, term, coefficient, hs, Complex.real_smul]
      ring
    · simp [degree, coefficient, hs]
  calc
    _ = fredholm b B w := pgf_principal_minors b hB z
    _ = ∑' k, ∑' s : degree ⁻¹' {k}, term b B w s.val :=
      (((fredholm_absolute b hB w).of_norm.hasSum.tsum_fiberwise degree).tsum_eq).symm
    _ = _ := tsum_congr hg

end RiemannResearch.RH.Pareto.OccupationLaw
