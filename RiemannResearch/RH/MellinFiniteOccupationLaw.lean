import RiemannResearch.Probability.ContinuousProjectionGenerating
import RiemannResearch.Probability.BoundedCountLaw
import RiemannResearch.RH.MellinWindowCount
import RiemannResearch.RH.MellinSpectralLocalMass
import RiemannResearch.Probability.ContinuousProjectionWindowEnergy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# A finite continuous law for fractional Mellin occupations

Use the projection law on two copies of the frequency line and observe the
false layer. The two layer amplitudes square to the occupation and its
complement. This finite dilation supplies an actual joint law for all windows.
The one-window determinant uses the Gram matrix of the weighted Mellin modes.
The spectral count parameters are its eigenvalues.

Reference for projection/compression and the spectral count law:
Hough, Krishnapur, Peres and Virág, Probability Surveys 3 (2006), Theorem 7.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate BigOperators
namespace RiemannResearch.RH.Pareto.MellinOccupations.FiniteLaw
open MellinFrequency ProbabilityTheory.ContinuousProjectionDPP
open RiemannResearch.Probability

abbrev layerMeasure := (Measure.count : Measure Bool).prod frequencyMeasure

def amplitude (q : ℝ) (b : Bool) : ℂ :=
  (Real.sqrt (if b then 1 - q else q) : ℝ)

def modes {n : ℕ} (θ : Fin n → ℝ) (j : Fin n) (z : Bool × ℝ) : ℂ :=
  amplitude (θ j) z.1 * modeFeature j.val z.2

def visible (B : Set ℝ) : Set (Bool × ℝ) := ({false} : Set Bool) ×ˢ B

theorem modes_memLp {n : ℕ} (θ : Fin n → ℝ) (j : Fin n) :
    MemLp (modes θ j) 2 layerMeasure := by
  have hm : Measurable (modes θ j) :=
    ((measurable_of_finite (amplitude (θ j))).comp measurable_fst).mul
      ((modeFeature_continuous j.val).measurable.comp measurable_snd)
  have ha : Integrable (fun b : Bool => ‖amplitude (θ j) b‖ ^ 2) Measure.count :=
    Integrable.of_finite
  have hf := (memLp_two_iff_integrable_sq_norm
    (modeFeature_continuous j.val).measurable.aestronglyMeasurable).1 (modeFeature_memLp j.val)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  simpa only [modes, norm_mul, mul_pow] using ha.mul_prod hf

private theorem cross_factor {n : ℕ} (θ : Fin n → ℝ) (i j : Fin n) :
    (fun z => conj (modes θ i z) * modes θ j z) =
      fun z : Bool × ℝ => (conj (amplitude (θ i) z.1) * amplitude (θ j) z.1) *
        (conj (modeFeature i.val z.2) * modeFeature j.val z.2) := by
  funext z
  simp only [modes, map_mul]
  ring

theorem modes_gram {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ j, θ j ∈ Set.Icc 0 1)
    (i j : Fin n) :
    (∫ z, conj (modes θ i z) * modes θ j z ∂layerMeasure) = if i = j then 1 else 0 := by
  rw [cross_factor, layerMeasure, integral_prod_mul
    (fun b : Bool => conj (amplitude (θ i) b) * amplitude (θ j) b)
    (fun t : ℝ => conj (modeFeature i.val t) * modeFeature j.val t)]
  have hg := angularFeatures_gram n i j
  change (∫ t, conj (modeFeature i.val t) * modeFeature j.val t ∂frequencyMeasure) =
    if i = j then 1 else 0 at hg
  rw [hg]
  split
  · rename_i h
    subst j
    rw [mul_one, integral_count, Fintype.sum_bool]
    simp only [amplitude, Bool.false_eq_true, if_false, if_true, Complex.conj_ofReal,
      ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (hθ i).1,
      Real.sq_sqrt (sub_nonneg.mpr (hθ i).2)]
    push_cast
    ring
  · exact mul_zero _

def samplingLaw {n : ℕ} (θ : Fin n → ℝ) : Measure (Fin n → Bool × ℝ) :=
  law layerMeasure (modes θ)

theorem samplingLaw_probability {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ j, θ j ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (samplingLaw θ) :=
  isProbabilityMeasure_law_of_orthonormal (modes θ) (modes_memLp θ) (modes_gram θ hθ)

def weightedGram {n : ℕ} (θ : Fin n → ℝ) (B : Set ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => amplitude (θ i) false * amplitude (θ j) false * mellinWindowCompression n B i j

theorem visible_windowCompression {n : ℕ} (θ : Fin n → ℝ) (B : Set ℝ) :
    windowCompression layerMeasure (modes θ) (visible B) = weightedGram θ B := by
  ext i j
  change (∫ z in ({false} : Set Bool) ×ˢ B, conj (modes θ i z) * modes θ j z ∂layerMeasure) = _
  rw [cross_factor, layerMeasure, setIntegral_prod_mul
    (fun b : Bool => conj (amplitude (θ i) b) * amplitude (θ j) b)
    (fun t : ℝ => conj (modeFeature i.val t) * modeFeature j.val t)]
  simp [weightedGram, mellinWindowCompression, windowCompression, angularFeatures,
    amplitude]

/-- PGF of an actual finite continuum count for arbitrary fractional occupations. -/
theorem visible_count_pgf {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ j, θ j ∈ Set.Icc 0 1)
    (B : Set ℝ) (hB : MeasurableSet B) (z : ℂ) :
    (∫ x, z ^ windowCount (visible B) x ∂samplingLaw θ) =
      (1 + (z - 1) • weightedGram θ B).det := by
  exact (windowCount_generating_det (I := visible B) (modes θ) (modes_memLp θ) (modes_gram θ hθ)
    ((measurableSet_singleton false).prod hB) z).trans
    (by rw [visible_windowCompression θ B])

theorem visible_count_variance {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ j, θ j ∈ Set.Icc 0 1)
    (B : Set ℝ) (hB : MeasurableSet B) :
    variance (fun x => (windowCount (visible B) x : ℝ)) (samplingLaw θ) =
      ((weightedGram θ B).trace - (weightedGram θ B * weightedGram θ B).trace).re := by
  let _ := samplingLaw_probability θ hθ
  have hV : MeasurableSet (visible B) := (measurableSet_singleton false).prod hB
  have hb : (Set.range (windowCount (n := n) (visible B))).Finite :=
    (Set.finite_Iic n).subset (by rintro k ⟨x, rfl⟩; exact windowCount_le _ _)
  have hH := windowCompression_isHermitian layerMeasure (modes θ) (visible B)
  have hev := windowCompression_eigenvalues_mem_Icc layerMeasure (modes θ)
    (modes_memLp θ) (modes_gram θ hθ) hV
  have hm := count_moments_of_generating (μ := samplingLaw θ) _ (measurable_windowCount hV) hb
    hH.eigenvalues hev (windowCount_generating_spectral (modes θ) (modes_memLp θ)
      (modes_gram θ hθ) hV)
  rw [hm.2, ← visible_windowCompression θ B]
  exact (congrArg Complex.re hH.trace_sub_square_eq_sum_eigenvalue_variance).symm

/-- Simultaneous measurable phase gauges in a finite kernel leave every
Gram matrix entry, hence every count determinant, invariant. Measurability
of the phase is only needed to realize the modified modes in the DPP law. -/
theorem windowCompression_phase {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {n : ℕ} (ψ : Fin n → X → ℂ) (phase : X → ℂ)
    (hunit : ∀ x, ‖phase x‖ = 1) (B : Set X) :
    windowCompression μ (fun i x => phase x * ψ i x) B = windowCompression μ ψ B := by
  ext i j
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hn : phase x * conj (phase x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]
    norm_num
  change conj (phase x * ψ i x) * (phase x * ψ j x) = conj (ψ i x) * ψ j x
  rw [map_mul]
  calc
    _ = (phase x * conj (phase x)) * (conj (ψ i x) * ψ j x) := by ring
    _ = _ := by rw [hn, one_mul]

def observedMode {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℂ :=
  amplitude (θ i) false * modeFeature i.val t

private theorem observed_memLp {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    MemLp (observedMode θ i) 2 frequencyMeasure := by
  change MemLp (amplitude (θ i) false • modeFeature i.val) 2 frequencyMeasure
  exact (modeFeature_memLp i.val).const_smul _

private theorem observed_gram {n : ℕ} (θ : Fin n → ℝ) (B : Set ℝ) :
    windowCompression frequencyMeasure (observedMode θ) B = weightedGram θ B := by
  ext i j
  have he (x : ℝ) : conj (observedMode θ i x) * observedMode θ j x =
      (amplitude (θ i) false * amplitude (θ j) false) *
      (conj (modeFeature i.val x) * modeFeature j.val x) := by
    simp only [observedMode, map_mul, amplitude, Complex.conj_ofReal]
    ring
  change (∫ t in B, conj (observedMode θ i t) * observedMode θ j t ∂frequencyMeasure) = _
  simp_rw [he]
  rw [integral_const_mul]
  rfl

private theorem amplitude_sq {q : ℝ} (hq : 0 ≤ q) :
    amplitude q false * amplitude q false = (q : ℂ) := by
  change (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = _
  rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hq]

private theorem weightedGram_partition {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ j, θ j ∈ Set.Icc 0 1)
    (B : Set ℝ) (hB : MeasurableSet B) :
    weightedGram θ B + weightedGram θ Bᶜ = Matrix.diagonal (fun i => (θ i : ℂ)) := by
  have hc : mellinWindowCompression n Bᶜ = 1 - mellinWindowCompression n B :=
    windowCompression_compl frequencyMeasure (angularFeatures n) (fun i => modeFeature_memLp i.val)
      (angularFeatures_gram n) hB
  ext i j
  simp only [Matrix.add_apply, weightedGram, hc, Matrix.sub_apply, ← mul_add, add_sub_cancel]
  by_cases h : i = j
  · subst j
    simp [amplitude_sq (hθ i).1]
  · simp [h]

private theorem weightedGram_diag {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ j, θ j ∈ Set.Icc 0 1)
    (B : Set ℝ) (i : Fin n) :
    weightedGram θ B i i = ((θ i * MellinSpectralMass.localMellinModeMass B i.val : ℝ) : ℂ) := by
  have he (x : ℝ) : conj (modeFeature i.val x) * modeFeature i.val x =
      (‖modeFeature i.val x‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change amplitude (θ i) false * amplitude (θ i) false *
    (∫ x in B, conj (modeFeature i.val x) * modeFeature i.val x ∂frequencyMeasure) = _
  simp_rw [he]
  rw [amplitude_sq (hθ i).1, integral_complex_ofReal, Complex.ofReal_mul]
  rfl

/-- Finite fractional occupations give the full intrinsic-plus-physical-leakage
formula for the actual observed count, with no moment or law assumption. -/
theorem visible_count_variance_decomposition {n : ℕ} (θ : Fin n → ℝ)
    (hθ : ∀ j, θ j ∈ Set.Icc 0 1) (B : Set ℝ) (hB : MeasurableSet B) :
    variance (fun x => (windowCount (visible B) x : ℝ)) (samplingLaw θ) =
      (∑ i, θ i * (1 - θ i) * MellinSpectralMass.localMellinModeMass B i.val) +
        ∫ x in B, ∫ y in Bᶜ, ‖ContinuousProjectionDPP.kernel (observedMode θ) x y‖ ^ 2
          ∂frequencyMeasure ∂frequencyMeasure := by
  let Q := weightedGram θ B
  let D := Matrix.diagonal fun i => (θ i : ℂ)
  have hc : weightedGram θ Bᶜ = D - Q := by
    have hp := weightedGram_partition θ hθ B hB
    dsimp [D, Q]
    rw [← hp]
    abel
  have hk := window_kernel_norm_sq_integral frequencyMeasure (observedMode θ)
    (observed_memLp θ) B Bᶜ
  rw [observed_gram, observed_gram, hc, Matrix.mul_sub, Matrix.trace_sub] at hk
  have hi : Q.trace - (Q * D).trace =
      ((∑ i, θ i * (1 - θ i) * MellinSpectralMass.localMellinModeMass B i.val : ℝ) : ℂ) := by
    simp only [Q, D, Matrix.trace, Matrix.diag, Matrix.mul_diagonal,
      ← Finset.sum_sub_distrib, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    apply Finset.sum_congr rfl
    intro i _
    rw [weightedGram_diag θ hθ B i, Complex.ofReal_mul]
    ring
  rw [visible_count_variance θ hθ B hB]
  have hcpx : Q.trace - (Q*Q).trace =
      ((∑ i, θ i * (1 - θ i) * MellinSpectralMass.localMellinModeMass B i.val : ℝ) : ℂ) +
      ((∫ x in B, ∫ y in Bᶜ, ‖ContinuousProjectionDPP.kernel (observedMode θ) x y‖ ^ 2
        ∂frequencyMeasure ∂frequencyMeasure : ℝ) : ℂ) := by
    rw [← hi, hk]
    dsimp [Q]
    ring
  exact congrArg Complex.re hcpx

end RiemannResearch.RH.Pareto.MellinOccupations.FiniteLaw
