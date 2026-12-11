import RiemannResearch.Probability.MarkedSelectionBounds
import RiemannResearch.RH.SparseParetoZeroSelection
import RiemannResearch.RH.SparseParetoZeroMarks
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Horizontal multiplicative marks on the actual occurrence L-ensemble

Source: user-provided argument for the empty-selection criterion.
Keep the analytic copies distinct. Multiplying the weight of a subset by
the product of its marks is diagonal scaling of its principal minor.
At positive parameter one this gives an exact partition function. The
singleton terms in the increment give precisely the trace increment.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators ComplexConjugate ComplexOrder Matrix

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.ActualZeroCoshMass
open RiemannResearch.Probability.FiniteSelection

/-- The fixed real mark is independent of the mode cutoff. -/
def horizontalMark (u : ℝ) (ρ : ℂ) : ℝ := Real.cosh (u * (ρ.re - 1/2))

theorem one_le_horizontalMark (u : ℝ) (ρ : ℂ) : 1 ≤ horizontalMark u ρ :=
  Real.one_le_cosh _

theorem weighted_gram (N : ℕ) (T : ℝ) (a : ℂ → ℝ) :
    occurrenceGram N T a = (design N T)ᴴ *
      Matrix.diagonal (fun c : Copies T => (a c.1.val : ℂ)) * design N T := by
  classical
  have hd : 0 ≤ sampleScale T := by unfold sampleScale; positivity
  have hs : (Real.sqrt (sampleScale T) : ℂ) * (Real.sqrt (sampleScale T) : ℂ) =
      (sampleScale T : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hd
  have term (a b w : ℂ) : star ((Real.sqrt (sampleScale T) : ℂ) * a) * w *
      ((Real.sqrt (sampleScale T) : ℂ) * b) = (sampleScale T : ℂ) * (w * (conj a * b)) := by
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [← hs]
    ring
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, design, occurrenceGram]
  simp_rw [term]
  rw [← Finset.mul_sum]
  simp only [Complex.real_smul, sampleScale, Complex.ofReal_mul, mul_assoc]

/-- Both the initial matrix and the added matrix are positive semidefinite. -/
theorem marked_gram_order (N : ℕ) (T u : ℝ) :
    (occurrenceGram N T 1).PosSemidef ∧
      (occurrenceGram N T (horizontalMark u) - occurrenceGram N T 1).PosSemidef := by
  classical
  constructor
  · rw [weighted_gram]
    apply Matrix.PosSemidef.conjTranspose_mul_mul_same
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro c
    simp
  · rw [weighted_gram, weighted_gram, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.conjTranspose_mul_mul_same
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro c
    simp only [Pi.one_apply, Complex.ofReal_one, sub_nonneg]
    exact_mod_cast one_le_horizontalMark u c.1.val

/-- Squared norm of a scaled occurrence row, including the angular factor. -/
def labelDiagonal (N : ℕ) (T : ℝ) (c : Copies T) : ℝ := (labelMatrix N T c c).re

theorem trace_weighted_gram (N : ℕ) (T : ℝ) (a : ℂ → ℝ) :
    (occurrenceGram N T a).trace.re =
      ∑ c : Copies T, a c.1.val * labelDiagonal N T c := by
  classical
  rw [weighted_gram, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum, labelDiagonal, labelMatrix]

theorem labelDiagonal_eq (N : ℕ) (T : ℝ) (c : Copies T) :
    labelDiagonal N T c = sampleScale T *
      ∑ j : Fin N, ‖feature j.val (copyOrdinate T c / T)‖ ^ 2 := by
  have hd : 0 ≤ sampleScale T := by unfold sampleScale; positivity
  simp only [labelDiagonal, labelMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [design, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hd]

private theorem labelDiagonal_nonneg (N : ℕ) (T : ℝ) (c : Copies T) :
    0 ≤ labelDiagonal N T c := by
  rw [labelDiagonal_eq, sampleScale]
  positivity

private theorem singleton_labelWeight (N : ℕ) (T : ℝ) (c : Copies T) :
    labelWeight N T {c} = labelDiagonal N T c := by
  classical
  rw [labelWeight, Matrix.det_eq_elem_of_card_eq_one (by simp) ⟨c, by simp⟩]
  rfl

theorem labelWeight_hadamard (N : ℕ) (T : ℝ) (s : Finset (Copies T)) :
    labelWeight N T s ≤ ∏ i ∈ s, labelDiagonal N T i := by
  classical
  let v (i : s) : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun j => star (design N T i.val j))
  have he (i j : s) : inner ℂ (v i) (v j) = labelMatrix N T i.val j.val := by
    rw [PiLp.inner_apply, labelMatrix, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    change star (design N T j.val k) * conj (star (design N T i.val k)) =
      design N T i.val k * star (design N T j.val k)
    simp [mul_comm]
  have hG : (labelMatrix N T).submatrix (fun j : s => j.val) (fun j : s => j.val) =
      Matrix.gram ℂ v := by
    ext i j
    exact (he i j).symm
  rw [labelWeight, hG, ← Finset.prod_coe_sort]
  refine (Complex.re_le_norm _).trans ((gram_det_bound v).trans_eq ?_)
  exact Finset.prod_congr rfl fun i _ => by rw [norm_sq_eq_re_inner (𝕜 := ℂ), he]; rfl

/-- Products of marks tilt the original principal-minor weights. -/
def markedWeight (N : ℕ) (T u : ℝ) (s : Finset (Copies T)) : ℝ :=
  (∏ c ∈ s, horizontalMark u c.1.val) * labelWeight N T s

def markedNormalizer (N : ℕ) (T u : ℝ) : ℝ :=
  ∑ s : Finset (Copies T), markedWeight N T u s

theorem markedWeight_ge (N : ℕ) (T u : ℝ) (s : Finset (Copies T)) :
    labelWeight N T s ≤ markedWeight N T u s :=
  le_mul_of_one_le_left (labelWeight_spec N T s).1
    (Finset.one_le_prod fun c _ => one_le_horizontalMark u c.1.val)

theorem labelNormalizer_le_marked (N : ℕ) (T u : ℝ) :
    labelNormalizer N T ≤ markedNormalizer N T u :=
  Finset.sum_le_sum fun s _ => markedWeight_ge N T u s

theorem marked_determinant (N : ℕ) (T u : ℝ) :
    occurrenceDet N T 1 (horizontalMark u) = (markedNormalizer N T u : ℂ) := by
  classical
  let b (c : Copies T) : ℂ := (horizontalMark u c.1.val : ℂ)
  have h (s : Finset (Copies T)) :
      ((Matrix.diagonal b * labelMatrix N T).submatrix
        (fun i : s => i.val) (fun j : s => j.val)).det = (markedWeight N T u s : ℂ) := by
    have hm : (Matrix.diagonal b * labelMatrix N T).submatrix
        (fun i : s => i.val) (fun j : s => j.val) =
        Matrix.of (fun i j : s => b i.val * labelMatrix N T i.val j.val) := by
      ext i j
      exact Matrix.diagonal_mul _ _ _ _
    rw [hm]
    change (Matrix.of fun i j : s => b i.val * ((labelMatrix N T).submatrix
      (fun i : s => i.val) (fun j : s => j.val)) i j).det = _
    rw [Matrix.det_mul_column (fun i : s => b i.val)
      ((labelMatrix N T).submatrix (fun i : s => i.val) (fun j : s => j.val)),
      Finset.prod_coe_sort, markedWeight, Complex.ofReal_mul, Complex.ofReal_prod,
      (labelWeight_spec N T s).2]
  rw [occurrenceDet, one_smul, weighted_gram, Matrix.mul_assoc,
    Matrix.det_one_add_mul_comm, Matrix.mul_assoc]
  change (1 + Matrix.diagonal b * labelMatrix N T).det = _
  have he := OccupationLaw.all_minors (Matrix.diagonal b * labelMatrix N T) 1
  simpa only [one_smul, one_pow, one_mul, h, markedNormalizer, Complex.ofReal_sum] using he

/-- Exact increment, retaining the contribution of every nonempty subset. -/
theorem marked_increment (N : ℕ) (T u : ℝ) :
    markedNormalizer N T u - labelNormalizer N T =
      ∑ s : Finset (Copies T), ((∏ c ∈ s, horizontalMark u c.1.val) - 1) * labelWeight N T s := by
  simp only [markedNormalizer, labelNormalizer, markedWeight, sub_mul, one_mul,
    Finset.sum_sub_distrib]

/-- Determinant sandwich with no dimensional constant. -/
theorem marked_determinant_bounds (N : ℕ) (T u : ℝ) :
    let A := occurrenceGram N T 1
    let B := occurrenceGram N T (horizontalMark u)
    (1 + B).det.re ≤ Real.exp B.trace.re ∧
      (B - A).trace.re ≤ (1 + B).det.re - (1 + A).det.re ∧
      (1 + B).det.re - (1 + A).det.re ≤ Real.exp B.trace.re * (B - A).trace.re := by
  classical
  have h := marked_weight_bounds (labelWeight N T) (labelDiagonal N T)
    (fun c => horizontalMark u c.1.val) (fun s => (labelWeight_spec N T s).1)
    (labelDiagonal_nonneg N T) (fun c => one_le_horizontalMark u c.1.val)
    (singleton_labelWeight N T) (labelWeight_hadamard N T)
  have ha := determinant_one N T
  have hb := marked_determinant N T u
  simp only [occurrenceDet, one_smul] at ha hb
  simp only [ha, hb, Complex.ofReal_re, Matrix.trace_sub, Complex.sub_re, trace_weighted_gram,
    Pi.one_apply, one_mul, markedNormalizer, markedWeight, labelNormalizer]
  simpa only [sub_mul, one_mul, Finset.sum_sub_distrib] using h

/-- The marked weights are the principal minors of a single positive
semidefinite matrix on the original labels. This also handles zero rows
and coincident ordinates without an invertibility requirement. -/
theorem marked_label_ensemble (N : ℕ) (T u : ℝ) :
    ∃ L : Matrix (Copies T) (Copies T) ℂ, L.PosSemidef ∧
      ∀ s : Finset (Copies T), (L.submatrix (fun i : s => i.val)
        (fun j : s => j.val)).det = (markedWeight N T u s : ℂ) := by
  classical
  let d (c : Copies T) : ℂ := (Real.sqrt (horizontalMark u c.1.val) : ℂ)
  let D := Matrix.diagonal d
  have hd : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [D, d]
    · simp [D, Matrix.diagonal, h, Ne.symm h]
  have hp : (labelMatrix N T).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  refine ⟨D * labelMatrix N T * D, ?_, ?_⟩
  · simpa only [hd] using hp.conjTranspose_mul_mul_same D
  intro s
  let E := Matrix.diagonal (fun i : s => d i.val)
  let A := (labelMatrix N T).submatrix (fun i : s => i.val) (fun j : s => j.val)
  have he : (D * labelMatrix N T * D).submatrix (fun i : s => i.val) (fun j : s => j.val) =
      E * A * E := by
    ext i j
    simp only [Matrix.submatrix_apply, D, E, A, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hs (c : Copies T) : d c * d c = (horizontalMark u c.1.val : ℂ) := by
    unfold d
    exact_mod_cast Real.mul_self_sqrt (zero_le_one.trans (one_le_horizontalMark u c.1.val))
  rw [he, Matrix.det_mul, Matrix.det_mul, mul_right_comm, markedWeight, Complex.ofReal_mul,
    Complex.ofReal_prod, (labelWeight_spec N T s).2]
  have hE : E.det * E.det = ∏ c ∈ s, (horizontalMark u c.1.val : ℂ) := by
    unfold E
    rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    simp_rw [hs]
    exact Finset.prod_coe_sort s (fun c => (horizontalMark u c.1.val : ℂ))
  exact congrArg (fun z : ℂ => z * A.det) hE

/-- Probability law on subsets of actual labelled zeros for the marked design. -/
def markedSubsetLaw (N : ℕ) (T u : ℝ) : PMF (Finset (Copies T)) :=
  PMF.ofFintype (fun s => ENNReal.ofReal (markedWeight N T u s / markedNormalizer N T u)) (by
    have hp := zero_lt_one.trans_le ((one_le_labelNormalizer N T).trans
      (labelNormalizer_le_marked N T u))
    have hn (s) : 0 ≤ markedWeight N T u s / markedNormalizer N T u :=
      div_nonneg ((labelWeight_spec N T s).1.trans (markedWeight_ge N T u s)) hp.le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hn s), ← Finset.sum_div]
    exact (congrArg ENNReal.ofReal (div_self hp.ne')).trans ENNReal.ofReal_one)

theorem marked_empty (N : ℕ) (T u : ℝ) :
    (markedSubsetLaw N T u ∅).toReal = (markedNormalizer N T u)⁻¹ := by
  classical
  have hp := (one_le_labelNormalizer N T).trans (labelNormalizer_le_marked N T u)
  change (ENNReal.ofReal (markedWeight N T u ∅ / markedNormalizer N T u)).toReal = _
  have hw : markedWeight N T u ∅ = 1 := by simp [markedWeight, labelWeight]
  rw [hw, one_div, ENNReal.toReal_ofReal (inv_nonneg.mpr (zero_le_one.trans hp))]

/-- Difference of genuine empty-selection probabilities, in decreasing order. -/
def emptyGap (N : ℕ) (T u : ℝ) : ℝ :=
  (occurrenceSubsetLaw N T ∅).toReal - (markedSubsetLaw N T u ∅).toReal

theorem emptyGap_eq (N : ℕ) (T u : ℝ) :
    emptyGap N T u = (markedNormalizer N T u - labelNormalizer N T) /
      (labelNormalizer N T * markedNormalizer N T u) := by
  classical
  have ha := zero_lt_one.trans_le (one_le_labelNormalizer N T)
  have hb := ha.trans_le (labelNormalizer_le_marked N T u)
  rw [emptyGap, marked_empty]
  change (ENNReal.ofReal (labelProbability N T ∅)).toReal - _ = _
  have hw : labelWeight N T ∅ = 1 := by simp [labelWeight]
  rw [ENNReal.toReal_ofReal (labelProbability_nonneg N T ∅), labelProbability, hw]
  field_simp

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
