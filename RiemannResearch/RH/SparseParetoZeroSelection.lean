import RiemannResearch.RH.SparseParetoZeroFredholm
import RiemannResearch.RH.SparseParetoMellinFredholm
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # A determinantal law on subsets of the actual occurrence labels

For each cutoff we put the finite L-ensemble on the actual labels of the
positive zeta zeros. The features are evaluated at the macroscopic ordinates
and the empty subset has weight one. The identity det(1+AB) = det(1+BA)
relates the label matrix to the Mellin mode Gram matrix. The entire count
generating function converges, including its values at zero and minus one.

For the principal-minor probability rule see A. Kulesza and B. Taskar,
*Determinantal Point Processes for Machine Learning* (2012), Section 2.2,
https://arxiv.org/abs/1207.6083.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators ComplexConjugate ComplexOrder Matrix

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
open RiemannResearch.Analysis.ActualZeroOrdinate

private def sampleScale (T : ℝ) : ℝ := (1 / (2 * Real.pi)) * (Ncount 0 T : ℝ)⁻¹

private def design (N : ℕ) (T : ℝ) : Matrix (Copies T) (Fin N) ℂ := fun c j =>
  (Real.sqrt (sampleScale T) : ℂ) * feature j.val (copyOrdinate T c / T)

/-- This positive matrix is indexed by actual occurrence labels, even at tied heights. -/
def labelMatrix (N : ℕ) (T : ℝ) : Matrix (Copies T) (Copies T) ℂ :=
  design N T * (design N T)ᴴ

private theorem design_gram (N : ℕ) (T : ℝ) :
    (design N T)ᴴ * design N T = occurrenceGram N T 1 := by
  have hd : 0 ≤ sampleScale T := by unfold sampleScale; positivity
  have hs : (Real.sqrt (sampleScale T) : ℂ) * (Real.sqrt (sampleScale T) : ℂ) = (sampleScale T : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hd
  have term (a b : ℂ) : star ((Real.sqrt (sampleScale T) : ℂ) * a) *
      ((Real.sqrt (sampleScale T) : ℂ) * b) = (sampleScale T : ℂ) * (conj a * b) := by
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [← hs]
    ring
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, design, occurrenceGram,
    Pi.one_apply, Complex.ofReal_one, one_mul]
  simp_rw [term]
  rw [← Finset.mul_sum]
  simp only [Complex.real_smul, sampleScale, Complex.ofReal_mul, mul_assoc]

private theorem labelMatrix_positive (N : ℕ) (T : ℝ) : (labelMatrix N T).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

open scoped Classical in
def labelWeight (N : ℕ) (T : ℝ) (s : Finset (Copies T)) : ℝ :=
  ((labelMatrix N T).submatrix (fun j : s => j.val) (fun j : s => j.val)).det.re

private theorem labelWeight_spec (N : ℕ) (T : ℝ) (s : Finset (Copies T)) :
    0 ≤ labelWeight N T s ∧ ((labelWeight N T s : ℝ) : ℂ) =
      ((labelMatrix N T).submatrix (fun j : s => j.val) (fun j : s => j.val)).det := by
  classical
  let A := (labelMatrix N T).submatrix (fun j : s => j.val) (fun j : s => j.val)
  have h : 0 ≤ A.det.re ∧ A.det.im = 0 := RCLike.nonneg_iff.mp
    (((labelMatrix_positive N T).submatrix (fun j : s => j.val)).det_nonneg)
  exact ⟨h.1, Complex.ext rfl (show (0 : ℝ) = A.det.im from h.2.symm)⟩

def labelNormalizer (N : ℕ) (T : ℝ) : ℝ := ∑ s : Finset (Copies T), labelWeight N T s

theorem one_le_labelNormalizer (N : ℕ) (T : ℝ) : 1 ≤ labelNormalizer N T := by
  classical
  have h := Finset.single_le_sum (f := labelWeight N T) (fun s _ => (labelWeight_spec N T s).1)
    (Finset.mem_univ (∅ : Finset (Copies T)))
  simpa [labelWeight, labelNormalizer] using h

/-- Probability mass assigned to a subset of the actual labelled zeros. -/
def labelProbability (N : ℕ) (T : ℝ) (s : Finset (Copies T)) : ℝ :=
  labelWeight N T s / labelNormalizer N T

theorem labelProbability_nonneg (N : ℕ) (T : ℝ) (s : Finset (Copies T)) :
    0 ≤ labelProbability N T s := div_nonneg (labelWeight_spec N T s).1
      (zero_le_one.trans (one_le_labelNormalizer N T))

theorem sum_labelProbability (N : ℕ) (T : ℝ) : ∑ s : Finset (Copies T), labelProbability N T s = 1 := by
  have hn := (zero_lt_one.trans_le (one_le_labelNormalizer N T)).ne'
  simp only [labelProbability, ← Finset.sum_div]
  exact div_self hn

/-- The finite L-ensemble is an actual probability mass function on subsets. -/
def occurrenceSubsetLaw (N : ℕ) (T : ℝ) : PMF (Finset (Copies T)) :=
  PMF.ofFintype (fun s => ENNReal.ofReal (labelProbability N T s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => labelProbability_nonneg N T s),
      sum_labelProbability, ENNReal.ofReal_one])

private theorem determinant_eq_label_sum (N : ℕ) (T : ℝ) (z : ℂ) :
    occurrenceDet N T z 1 =
      ∑ s : Finset (Copies T), z ^ s.card * (labelWeight N T s : ℂ) := by
  classical
  rw [occurrenceDet, ← design_gram]
  calc
    _ = (1 + (z • (design N T)ᴴ) * design N T).det := by rw [Matrix.smul_mul]
    _ = (1 + design N T * (z • (design N T)ᴴ)).det := Matrix.det_one_add_mul_comm _ _
    _ = (1 + z • labelMatrix N T).det := by rw [Matrix.mul_smul]; rfl
    _ = _ := by
      rw [OccupationLaw.all_minors]
      exact Finset.sum_congr rfl fun s _ => congrArg (fun q : ℂ => z ^ s.card * q)
        (labelWeight_spec N T s).2.symm

private theorem determinant_one (N : ℕ) (T : ℝ) :
    occurrenceDet N T 1 1 = (labelNormalizer N T : ℂ) := by
  rw [determinant_eq_label_sum]
  simp [labelNormalizer]

/-- Count generating function of the selected actual labels. -/
def subsetCountPGF (N : ℕ) (T : ℝ) (z : ℂ) : ℂ :=
  ∑ s : Finset (Copies T), z ^ s.card * (((occurrenceSubsetLaw N T s).toReal : ℝ) : ℂ)

theorem subsetCountPGF_eq (N : ℕ) (T : ℝ) (z : ℂ) :
    subsetCountPGF N T z = occurrenceDet N T z 1 / occurrenceDet N T 1 1 := by
  rw [determinant_one, determinant_eq_label_sum, subsetCountPGF, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  have hp : (occurrenceSubsetLaw N T s).toReal = labelProbability N T s := by
    change (ENNReal.ofReal (labelProbability N T s)).toReal = _
    exact ENNReal.toReal_ofReal (labelProbability_nonneg N T s)
  rw [hp, labelProbability, Complex.ofReal_div, mul_div_assoc]

/-- A genuine randomized zero count has a nonlinear Fredholm law at every
complex parameter. At z = 0 this is the empty-selection probability. -/
theorem subsetCountPGF_tendsto {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop) (z : ℂ) :
    Tendsto (fun T => subsetCountPGF (rank T) T z) atTop
      (𝓝 (localFredholm (Set.Ioc 0 1) z / localFredholm (Set.Ioc 0 1) 1)) := by
  have h1 := occurrenceDet_tendsto_fredholm hr 1
  have hpos : (1 : ℝ) ≤ (localFredholm (Set.Ioc 0 1) 1).re := by
    apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp h1)
    filter_upwards [] with T
    simpa only [Function.comp_def, determinant_one, Complex.ofReal_re] using one_le_labelNormalizer (rank T) T
  have hn : localFredholm (Set.Ioc 0 1) 1 ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hpos
    exact (by norm_num : ¬(1 : ℝ) ≤ 0) hpos
  apply ((occurrenceDet_tendsto_fredholm hr z).div h1 hn).congr'
  exact Filter.Eventually.of_forall fun T => (subsetCountPGF_eq (rank T) T z).symm

/-- Expected signed count parity on the actual labels converges to the
quotient of the hole and positive-parameter Fredholm series. -/
theorem signedParity_tendsto {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop) :
    Tendsto (fun T => ∑ s : Finset (Copies T),
      (-1 : ℂ) ^ s.card * (((occurrenceSubsetLaw (rank T) T s).toReal : ℝ) : ℂ))
      atTop (𝓝 (localFredholm (Set.Ioc 0 1) (-1) / localFredholm (Set.Ioc 0 1) 1)) :=
  subsetCountPGF_tendsto hr (-1)

/-- The empty event is a probability concerning a subset of actual labelled
zeros and has an explicit limiting Fredholm value. -/
theorem emptySelection_tendsto {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop) :
    Tendsto (fun T => ((occurrenceSubsetLaw (rank T) T ∅).toReal : ℂ)) atTop
      (𝓝 (localFredholm (Set.Ioc 0 1) 1)⁻¹) := by
  classical
  have hzero (N : ℕ) (T : ℝ) : subsetCountPGF N T 0 = ((occurrenceSubsetLaw N T ∅).toReal : ℂ) := by
    unfold subsetCountPGF
    rw [Finset.sum_eq_single (∅ : Finset (Copies T))]
    · simp
    · intro s _ hs
      simp [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs))]
    · simp
  have hF : localFredholm (Set.Ioc 0 1) 0 = 1 := tendsto_nhds_unique
    (occurrenceDet_tendsto_fredholm hr 0) (by simpa [occurrenceDet] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℂ)) atTop (𝓝 1)))
  simpa only [hzero, hF, one_div] using subsetCountPGF_tendsto hr (0 : ℂ)

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
