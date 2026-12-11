import RiemannResearch.RH.SparseParetoOperatorFredholm
import RiemannResearch.RH.ParetoOccupationLocalGenerating
import RiemannResearch.RH.MellinOccupationCompression

/-! # The finite-section determinant of a locally summable occupation compression -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency MellinOccupations MellinSpectralMass PositiveOccupations
open RiemannResearch.Analysis
open HilbertNuclear

theorem weighted_gramTerm (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (B : Set ℝ)
    (w : ℂ) (s : Finset ℕ) :
    gramTerm (weightedColumn p B) w s = localFredholmTerm p B w s := by
  let a := fun i : s => (Real.sqrt (p i.val) : ℂ)
  let C := Matrix.of fun i j : s => a j * labelledGram B s i j
  have hu (i j : s) : inner ℂ (restriction B (vector i.val)) (restriction B (vector j.val)) =
      labelledGram B s i j := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [restricted_vector_ae B i.val, restricted_vector_ae B j.val] with t hi hj
    change inner ℂ (restriction B (vector i.val) t) (restriction B (vector j.val) t) =
      conj (modeFeature i.val t) * modeFeature j.val t
    rw [hi, hj]
    simp [RCLike.inner_apply, mul_comm]
  have he : Matrix.gram ℂ (fun i : s => weightedColumn p B i.val) =
      Matrix.of fun i j => a i * C i j := by
    ext i j
    simp only [Matrix.gram_apply, weightedColumn, PositiveOccupation.column, map_smul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, hu, a, C, Matrix.of_apply]
    ring
  have ha : (∏ i, a i) * (∏ i, a i) = ((∏ j ∈ s, p j : ℝ) : ℂ) := by
    calc
      _ = ∏ i : s, (p i.val : ℂ) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        rw [← pow_two, show a i = (Real.sqrt (p i.val) : ℂ) from rfl,
          ← Complex.ofReal_pow, Real.sq_sqrt (hp i.val)]
      _ = _ := by rw [← Complex.ofReal_prod, Finset.prod_coe_sort]
  rw [gramTerm, he, Matrix.det_mul_column,
    show C.det = (∏ i, a i) * (labelledGram B s).det from Matrix.det_mul_row a _,
    localFredholmTerm, Complex.real_smul, ← ha, minor]
  ring

theorem operatorFredholm_eq_local_series (p : ℕ → ℝ) (h0 : ∀ j, 0 ≤ p j)
    (h1 : ∀ j, p j ≤ 1) (B : Set ℝ)
    (hs : Summable (fun j => p j * localMellinModeMass B j)) (w : ℂ) :
    operatorFredholm (compression p h0 h1 B) w = ∑' s, localFredholmTerm p B w s := by
  have hv : Summable (fun j => ‖weightedColumn p B j‖ ^ 2) := by
    simpa only [weightedColumn_sq p h0] using hs
  rw [operatorFredholm_eq_gram _ hv (compression_hasSum p h0 h1 B hs)]
  exact tsum_congr (weighted_gramTerm p h0 B w)

theorem harmonic_cut_pgf_tendsto_operator {B : Set ℝ} (hB : MeasurableSet B)
    [IsFiniteMeasure (frequencyMeasure.restrict B)] (z : ℂ) :
    Tendsto (fun N => ∫ c, z ^ count B c ∂harmonicCut N) atTop
      (𝓝 (operatorFredholm (harmonicCompression B) (z - 1))) := by
  rw [harmonicCompression,
    operatorFredholm_eq_local_series _ _ _ _ (harmonic_local_mass_summable B)]
  exact harmonic_cut_pgf_tendsto hB z

end RiemannResearch.RH.Pareto.OccupationLaw
