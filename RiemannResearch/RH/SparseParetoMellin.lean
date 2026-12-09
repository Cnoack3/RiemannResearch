import RiemannResearch.RH.MellinSpectralLocalMass
import RiemannResearch.RH.MellinDPPIntensity
import RiemannResearch.Probability.ContinuousProjectionFredholm
import RiemannResearch.Analysis.HilbertNuclearNorm
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Instances.Matrix

/-!
# A sparse projection of the arithmetic Pareto Mellin modes

The selection, angular-frequency compression, kernel, and finite count laws
use the actual conductor-ordered Pareto modes. The companion paper gives the
infinite point-process argument using Soshnikov and HKPV.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ComplexConjugate

namespace RiemannResearch.RH.Pareto.SparseMellin

open MellinFrequency MellinSpectralMass
open RiemannResearch.Analysis.HilbertNuclear
open RiemannResearch.Analysis.SquareSummableSynthesis (rankOne rankOne_norm_le)
open ProbabilityTheory.ContinuousProjectionDPP (windowCount windowCompression)

def box (k : ℕ) : Set ℝ := Set.Icc (-(k : ℝ)) (k : ℝ)

private theorem box_mono {k m : ℕ} (h : k ≤ m) : box k ⊆ box m := by
  have hr : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
  intro t ht
  exact ⟨(neg_le_neg hr).trans ht.1, ht.2.trans hr⟩

private theorem finite_box (k : ℕ) : IsFiniteMeasure (frequencyMeasure.restrict (box k)) := by
  apply isFiniteMeasure_restrict.2
  simp only [frequencyMeasure, box, Measure.smul_apply, smul_eq_mul, Real.volume_Icc]
  finiteness

private theorem eligible (k m : ℕ) :
    ∃ i : ℕ, m + 2 ≤ i ∧ localMellinModeMass (box (k + 1)) i ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  let := finite_box (k + 1)
  exact localMellinModeMass_small_after _ _ (by positivity)

open Classical in
/-- Conductor two is retained. Each subsequent index is the least eligible one. -/
def index : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.find (eligible k (index k))

@[simp] theorem index_zero : index 0 = 0 := rfl

theorem index_step (k : ℕ) :
    index k + 2 ≤ index (k + 1) ∧
      localMellinModeMass (box (k + 1)) (index (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  classical
  exact Nat.find_spec (eligible k (index k))

theorem index_strictMono : StrictMono index := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := (index_step k).1
  omega

def feature (k : ℕ) := modeFeature (index k)

def mass (B : Set ℝ) (k : ℕ) := localMellinModeMass B (index k)

/-- The squared modulus of each selected mode is integrable on the frequency line. -/
theorem feature_sq_integrable (k : ℕ) :
    Integrable (fun t => ‖feature k t‖ ^ 2) frequencyMeasure :=
  (memLp_two_iff_integrable_sq_norm
    (modeFeature_continuous (index k)).measurable.aestronglyMeasurable).1
      (modeFeature_memLp (index k))

theorem mass_nonneg (B : Set ℝ) (k : ℕ) : 0 ≤ mass B k :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem mass_mono {B C : Set ℝ} (h : B ⊆ C) (k : ℕ) : mass B k ≤ mass C k :=
  setIntegral_mono_set (feature_sq_integrable k).integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => h hx)

theorem mass_box (k : ℕ) : mass (box k) k ≤ (1 / 2 : ℝ) ^ k := by
  cases k with
  | zero =>
    have hz : frequencyMeasure (box 0) = 0 := by
      simp [box, frequencyMeasure, Measure.smul_apply]
    simp [mass, localMellinModeMass, Measure.restrict_eq_zero.2 hz]
  | succ k => exact (index_step k).2

private theorem geometric_tail (N : ℕ) :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + N)) (2 * (1 / 2 : ℝ) ^ N) := by
  simpa only [pow_add] using hasSum_geometric_two.mul_right ((1 / 2 : ℝ) ^ N)

theorem mass_tail {B : Set ℝ} {R N : ℕ} (hB : B ⊆ box R) (hN : R ≤ N) :
    Summable (fun n : ℕ => mass B (n + N)) ∧
      (∑' n : ℕ, mass B (n + N)) ≤ 2 * (1 / 2 : ℝ) ^ N := by
  have hle (n : ℕ) : mass B (n + N) ≤ (1 / 2 : ℝ) ^ (n + N) :=
    (mass_mono (hB.trans (box_mono (by omega : R ≤ n + N))) _).trans (mass_box _)
  have hs := Summable.of_nonneg_of_le (fun n => mass_nonneg B (n + N)) hle
    (geometric_tail N).summable
  exact ⟨hs, (hs.tsum_le_tsum hle (geometric_tail N).summable).trans_eq
    (geometric_tail N).tsum_eq⟩

theorem mass_summable {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R) : Summable (mass B) :=
  (summable_nat_add_iff R).1 (mass_tail hB le_rfl).1

abbrev Space := Lp ℂ 2 frequencyMeasure
abbrev CoeffSpace := lp (fun _ : ℕ => ℂ) 2
abbrev WindowSpace (B : Set ℝ) := Lp ℂ 2 (frequencyMeasure.restrict B)

def vector (k : ℕ) : Space := (modeFeature_memLp (index k)).toLp (feature k)

theorem vector_ae (k : ℕ) : (vector k : ℝ → ℂ) =ᵐ[frequencyMeasure] feature k :=
  (modeFeature_memLp (index k)).coeFn_toLp

theorem feature_gram (i j : ℕ) :
    (∫ t, star (feature i t) * feature j t ∂frequencyMeasure) =
      if i = j then (1 : ℂ) else 0 := by
  simpa only [feature, index_strictMono.injective.eq_iff] using
    frequencyMeasure_gram (index i) (index j)

theorem vector_orthonormal : Orthonormal ℂ vector := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def, ← feature_gram i j]
  apply integral_congr_ae
  filter_upwards [vector_ae i, vector_ae j] with t hi hj
  rw [hi, hj]
  simp [RCLike.inner_apply, mul_comm]

def synthesisIsometry : CoeffSpace →ₗᵢ[ℂ] Space :=
  vector_orthonormal.orthogonalFamily.linearIsometry

def synthesis : CoeffSpace →L[ℂ] Space := synthesisIsometry.toContinuousLinearMap

@[simp] theorem synthesis_unit (k : ℕ) : synthesis (lp.single 2 k 1) = vector k := by
  change vector_orthonormal.orthogonalFamily.linearIsometry (lp.single 2 k 1) = _
  rw [OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply, one_smul]

theorem adjoint_coordinate (x : Space) (k : ℕ) :
    synthesis.adjoint x k = inner ℂ (vector k) x := by
  calc
    _ = inner ℂ (lp.single 2 k (1 : ℂ) : CoeffSpace) (synthesis.adjoint x) := by
      rw [lp.inner_single_left]
      simp [RCLike.inner_apply]
    _ = _ := by rw [synthesis.adjoint_inner_right, synthesis_unit]

def projection : Space →L[ℂ] Space := synthesis.comp synthesis.adjoint

theorem projection_adjoint : projection.adjoint = projection := by simp [projection]

theorem projection_positive : projection.IsPositive := synthesis.isPositive_self_comp_adjoint

theorem projection_idempotent (x : Space) : projection (projection x) = projection x := by
  have h : synthesis.adjoint.comp synthesis = 1 :=
    synthesis.norm_map_iff_adjoint_comp_self.1 synthesisIsometry.norm_map
  have hx := congrArg (fun A : CoeffSpace →L[ℂ] CoeffSpace => A (synthesis.adjoint x)) h
  change synthesis (synthesis.adjoint (synthesis (synthesis.adjoint x))) = synthesis _
  exact congrArg (fun a : CoeffSpace => synthesis a) hx

theorem projection_expansion (x : Space) :
    HasSum (fun k => inner ℂ (vector k) x • vector k) (projection x) := by
  change HasSum _ (vector_orthonormal.orthogonalFamily.linearIsometry (synthesis.adjoint x))
  simpa only [LinearIsometry.toSpanSingleton_apply, adjoint_coordinate] using
    (vector_orthonormal.orthogonalFamily.hasSum_linearIsometry (synthesis.adjoint x))

def restriction (B : Set ℝ) : Space →L[ℂ] WindowSpace B :=
  LpToLpRestrictCLM ℝ ℂ ℂ frequencyMeasure 2 B

def column (B : Set ℝ) (k : ℕ) : WindowSpace B := restriction B (vector k)

theorem column_ae (B : Set ℝ) (k : ℕ) :
    (column B k : ℝ → ℂ) =ᵐ[frequencyMeasure.restrict B] feature k :=
  (LpToLpRestrictCLM_coeFn ℂ B (vector k)).trans (ae_restrict_of_ae (vector_ae k))

theorem column_sq (B : Set ℝ) (k : ℕ) : ‖column B k‖ ^ 2 = mass B k := by
  have h := L2.inner_def (𝕜 := ℂ) (column B k) (column B k)
  simp only [inner_self_eq_norm_sq_to_K] at h
  calc
    _ = ∫ t, ‖column B k t‖ ^ 2 ∂(frequencyMeasure.restrict B) := by exact_mod_cast h
    _ = _ := integral_congr_ae ((column_ae B k).mono fun t ht => by
      change ‖column B k t‖ ^ 2 = ‖feature k t‖ ^ 2
      rw [ht])

/-- Spatial compression to a window. For a measurable window, the adjoint of
restriction is extension by zero. -/
def compression (B : Set ℝ) : WindowSpace B →L[ℂ] WindowSpace B :=
  (restriction B).comp (projection.comp (restriction B).adjoint)

def head (B : Set ℝ) (N : ℕ) : WindowSpace B →L[ℂ] WindowSpace B :=
  ∑ k ∈ Finset.range N, rankOne (column B k) (column B k)

theorem compression_hasSum {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R) :
    HasSum (fun k => rankOne (column B k) (column B k)) (compression B) := by
  have hsum : Summable (fun k => rankOne (column B k) (column B k)) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (mass_summable hB)
    exact (rankOne_norm_le _ _).trans_eq ((pow_two ‖column B k‖).symm.trans (column_sq B k))
  have he : (∑' k, rankOne (column B k) (column B k)) = compression B := by
    apply ContinuousLinearMap.ext
    intro x
    have ha := (ContinuousLinearMap.apply ℂ (WindowSpace B) x).hasSum hsum.hasSum
    have hb : HasSum (fun k => inner ℂ (column B k) x • column B k) (compression B x) := by
      simpa only [map_smul, ContinuousLinearMap.adjoint_inner_right, column,
        compression, ContinuousLinearMap.comp_apply] using
        (restriction B).hasSum (projection_expansion ((restriction B).adjoint x))
    exact ha.unique hb
  exact he ▸ hsum.hasSum

private theorem nuclear_le_cost {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (c : ℕ → H) (D : H →L[ℂ] H)
    (hs : Summable (fun k => ‖c k‖ ^ 2)) (hr : HasSum (fun k => rankOne (c k) (c k)) D) :
    traceNorm D ≤ ENNReal.ofReal (∑' k, ‖c k‖ ^ 2) := by
  unfold traceNorm
  simp only [pow_two] at hs ⊢
  exact iInf_le_of_le c <| iInf_le_of_le c <| iInf_le_of_le hs <| iInf_le _ hr

theorem compression_nuclear {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R) :
    traceNorm (compression B) < ⊤ := by
  have h : Summable (fun k => ‖column B k‖ ^ 2) := by
    simpa only [column_sq] using mass_summable hB
  exact lt_of_le_of_lt (nuclear_le_cost _ _ h (compression_hasSum hB)) ENNReal.ofReal_lt_top

theorem compression_tail_hasSum {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R) (N : ℕ) :
    HasSum (fun n => rankOne (column B (n + N)) (column B (n + N)))
      (compression B - head B N) := by
  have h := compression_hasSum hB
  have hs := h.summable
  have ht := (summable_nat_add_iff N).2 hs
  have he := hs.sum_add_tsum_nat_add N
  rw [h.tsum_eq] at he
  apply ht.hasSum_iff.mpr
  change head B N + (∑' n, rankOne (column B (n + N)) (column B (n + N))) = compression B at he
  rw [← he]
  abel

theorem compression_error {B : Set ℝ} {R N : ℕ} (hB : B ⊆ box R) (hN : R ≤ N) :
    traceNorm (compression B - head B N) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) := by
  obtain ⟨hs, hb⟩ := mass_tail hB hN
  have hc : Summable (fun n => ‖column B (n + N)‖ ^ 2) := by
    simpa only [column_sq] using hs
  have h := nuclear_le_cost _ _ hc (compression_tail_hasSum hB N)
  simp only [column_sq] at h
  exact h.trans (ENNReal.ofReal_le_ofReal hb)

/-! The pointwise kernel uses actual continuous representatives on a common
conull set. Lean's totalized real or complex tsum is never used as a test
for finiteness of a positive series. -/

def Good (t : ℝ) : Prop := Summable (fun k => ‖feature k t‖ ^ 2)

theorem good_on_box {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R) :
    ∀ᵐ t ∂(frequencyMeasure.restrict B), Good t := by
  let g := fun (k : ℕ) (t : ℝ) => ENNReal.ofReal (‖feature k t‖ ^ 2)
  have gm (k : ℕ) : Measurable (g k) :=
    (ENNReal.continuous_ofReal.comp ((modeFeature_continuous (index k)).norm.pow 2)).measurable
  have gi (k : ℕ) : (∫⁻ t, g k t ∂(frequencyMeasure.restrict B)) = ENNReal.ofReal (mass B k) :=
    (ofReal_integral_eq_lintegral_ofReal (feature_sq_integrable k).integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have hfinite : (∫⁻ t, ∑' k, g k t ∂(frequencyMeasure.restrict B)) ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (gm k).aemeasurable)]
    simp_rw [gi]
    exact (mass_summable hB).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum gm) hfinite] with t ht
  simpa only [g, ENNReal.toReal_ofReal (sq_nonneg _), Good] using ENNReal.summable_toReal ht.ne

theorem good_ae : ∀ᵐ t ∂frequencyMeasure, Good t := by
  have h (r : ℕ) : ∀ᵐ t ∂frequencyMeasure, t ∈ box r → Good t := by
    exact (ae_restrict_iff' (show MeasurableSet (box r) from measurableSet_Icc)).1
      (good_on_box (Set.Subset.rfl : box r ⊆ box r))
  filter_upwards [ae_all_iff.2 h] with t ht
  obtain ⟨r, hr⟩ := exists_nat_gt |t|
  exact ht r ⟨(abs_lt.mp hr).1.le, (abs_lt.mp hr).2.le⟩

open Classical in
def row (t : ℝ) : CoeffSpace :=
  if h : Good t then
    ⟨fun k => feature k t, (memℓp_gen_iff (by norm_num)).2 (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Good] using h)⟩
  else 0

theorem row_coord {t : ℝ} (ht : Good t) (k : ℕ) : row t k = feature k t := by
  simp [row, ht]

def sparseKernel (t u : ℝ) := inner ℂ (row u) (row t)

theorem kernel_hasSum {t u : ℝ} (ht : Good t) (hu : Good u) :
    HasSum (fun k => feature k t * star (feature k u)) (sparseKernel t u) := by
  change HasSum (fun k => feature k t * (starRingEnd ℂ) (feature k u))
    (inner ℂ (row u) (row t))
  simpa only [RCLike.inner_apply, row_coord ht, row_coord hu, mul_comm] using
    (lp.hasSum_inner (𝕜 := ℂ) (row u) (row t))

theorem sparseKernel_hermitian (t u : ℝ) : star (sparseKernel t u) = sparseKernel u t :=
  inner_conj_symm _ _

theorem sparseKernel_diagonal (t : ℝ) : (sparseKernel t t).re = ‖row t‖ ^ 2 := by
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (row t)).symm

theorem sparseKernel_diagonal_on {t : ℝ} (ht : Good t) :
    (sparseKernel t t).re = ∑' k, ‖feature k t‖ ^ 2 := by
  rw [sparseKernel_diagonal, RiemannResearch.Analysis.SquareSummableSynthesis.norm_sq]
  simp only [row_coord ht]

theorem diagonal_integral_eq_mass {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R) :
    (∫ t in B, (sparseKernel t t).re ∂frequencyMeasure) = ∑' k, mass B k := by
  have hsum : Summable (fun k => ∫ t in B, ‖‖feature k t‖ ^ 2‖ ∂frequencyMeasure) := by
    have he : (fun k => ∫ t in B, ‖‖feature k t‖ ^ 2‖ ∂frequencyMeasure) = mass B := by
      funext k
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      rfl
    rw [he]
    exact mass_summable hB
  calc
    _ = ∫ t in B, ∑' k, ‖feature k t‖ ^ 2 ∂frequencyMeasure :=
      integral_congr_ae ((good_on_box hB).mono fun _ ht => sparseKernel_diagonal_on ht)
    _ = _ := (integral_tsum_of_summable_integral_norm
      (fun k => (feature_sq_integrable k).integrableOn) hsum).symm

theorem first_mode_mass_le {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R) :
    (4 / Real.log 2) *
        (∫ t in B, ‖zetaEnvelope t‖ ^ 2 * ‖residueSymbol 0 t‖ ^ 2 ∂frequencyMeasure) ≤
      ∫ t in B, (sparseKernel t t).re ∂frequencyMeasure := by
  rw [← firstModeWindowMass_eq_arithmetic, diagonal_integral_eq_mass hB]
  change mass B 0 ≤ _
  exact (mass_summable hB).le_tsum 0 (fun k _ => mass_nonneg B k)

theorem two_point_determinant (t u : ℝ) :
    Matrix.det !![sparseKernel t t, sparseKernel t u; sparseKernel u t, sparseKernel u u] =
      (‖row t‖ : ℂ) ^ 2 * (‖row u‖ : ℂ) ^ 2 - (‖sparseKernel t u‖ : ℂ) ^ 2 := by
  rw [Matrix.det_fin_two_of, ← sparseKernel_hermitian t u, Complex.star_def]
  apply congrArg₂ (· - ·)
  · exact congrArg₂ (· * ·) (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (row t))
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (row u))
  · exact Complex.mul_conj' (sparseKernel t u)

/-- Recover the signed, finite conductor sum for each individual selected mode. -/
def arithmeticCore (k : ℕ) (t : ℝ) : ℂ :=
  ∑ i : Fin (index k + 1),
    (CoefficientStabilization.modeMatrix (index k + 1) ⟨index k, Nat.lt_succ_self _⟩ i : ℂ) *
      residueSymbol i.val t

theorem feature_factorization (k : ℕ) (t : ℝ) :
    feature k t = zetaEnvelope t * arithmeticCore k t := by
  change modeFeature (index k) t = _
  rw [modeFeature_expansion (index k + 1) ⟨index k, Nat.lt_succ_self _⟩ t]
  simp only [residueAtom_transform, arithmeticCore, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem kernel_at_critical_zero {t : ℝ} (hz : riemannZeta (criticalPoint t) = 0) (u : ℝ) :
    sparseKernel t u = 0 := by
  have hzero (k : ℕ) : feature k t = 0 := by simp [feature_factorization, zetaEnvelope, hz]
  have hg : Good t := by simp [Good, hzero]
  have hr : row t = 0 := by
    apply lp.ext
    funext k
    simpa only [row_coord hg, lp.coeFn_zero, Pi.zero_apply] using hzero k
  simp [sparseKernel, hr]

/-- The finite count law uses the selected modes, even when their raw
conductor labels are widely separated. -/
def features (N : ℕ) (i : Fin N) := feature i.val

theorem full_kernel_increment (j : ℕ) (t u : ℝ) :
    MellinFrequency.kernel (j + 1) t u - MellinFrequency.kernel j t u =
      modeFeature j t * star (modeFeature j u) := by
  have full (n : ℕ) : MellinFrequency.kernel n t u =
      ∑ i ∈ Finset.range n, modeFeature i t * star (modeFeature i u) :=
    (kernel_eq_mode_sum n t u).trans
      (Fin.sum_univ_eq_sum_range (fun i => modeFeature i t * star (modeFeature i u)) n)
  rw [full, full, Finset.sum_range_succ]
  abel

theorem finite_inverseGram_selection (N : ℕ) (t u : ℝ) :
    ProbabilityTheory.ContinuousProjectionDPP.kernel (features N) t u =
      ∑ k ∈ Finset.range N, (MellinFrequency.kernel (index k + 1) t u -
        MellinFrequency.kernel (index k) t u) := by
  simp only [full_kernel_increment]
  exact Fin.sum_univ_eq_sum_range (fun k => feature k t * star (feature k u)) N

theorem finite_kernel_tendsto {t u : ℝ} (ht : Good t) (hu : Good u) :
    Tendsto (fun N => ProbabilityTheory.ContinuousProjectionDPP.kernel (features N) t u)
      atTop (𝓝 (sparseKernel t u)) := by
  simpa only [finite_inverseGram_selection, full_kernel_increment, feature] using
    (kernel_hasSum ht hu).tendsto_sum_nat

/-- At every finite order the selected finite tuple determinants converge on
tuples with square-summable evaluation rows. -/
theorem tuple_det_tendsto (q : ℕ) (x : Fin q → ℝ) (hx : ∀ i, Good (x i)) :
    Tendsto (fun N => (Matrix.of (fun i j =>
      ProbabilityTheory.ContinuousProjectionDPP.kernel (features N) (x i) (x j))).det)
      atTop (𝓝 ((Matrix.of (fun i j => sparseKernel (x i) (x j))).det)) := by
  apply (continuous_id.matrix_det.tendsto _).comp
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact finite_kernel_tendsto (hx i) (hx j)

private theorem finite_gram (N : ℕ) (i j : Fin N) :
    (∫ t, star (features N i t) * features N j t ∂frequencyMeasure) =
      if i = j then (1 : ℂ) else 0 := by
  simpa only [features, Fin.val_inj] using feature_gram i.val j.val

def finiteLaw (N : ℕ) : Measure (Fin N → ℝ) :=
  ProbabilityTheory.ContinuousProjectionDPP.law frequencyMeasure (features N)

instance finiteLaw_probability (N : ℕ) : IsProbabilityMeasure (finiteLaw N) :=
  ProbabilityTheory.ContinuousProjectionDPP.isProbabilityMeasure_law_of_orthonormal
    (features N) (fun i => modeFeature_memLp (index i.val)) (finite_gram N)

theorem finite_count_fredholm (N : ℕ) {B : Set ℝ} (hB : MeasurableSet B) (z : ℂ) :
    (∫ x, z ^ windowCount B x ∂finiteLaw N) =
      (1 + (z - 1) • windowCompression frequencyMeasure (features N) B).det :=
  ProbabilityTheory.ContinuousProjectionDPP.windowCount_generating_det (features N)
    (fun i => modeFeature_memLp (index i.val)) (finite_gram N) hB z

theorem finite_count_series (N : ℕ) {B : Set ℝ} (hB : MeasurableSet B) (z : ℂ) :
    (∫ x, z ^ windowCount B x ∂finiteLaw N) =
      ProbabilityTheory.ContinuousProjectionDPP.finiteKernelFredholmSeries
        (frequencyMeasure.restrict B) (features N) (z - 1) :=
  ProbabilityTheory.ContinuousProjectionDPP.windowCount_generating_fredholm (features N)
    (fun i => modeFeature_memLp (index i.val)) (finite_gram N) hB z

end RiemannResearch.RH.Pareto.SparseMellin
