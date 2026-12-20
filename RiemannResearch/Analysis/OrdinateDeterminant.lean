import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.AbsoluteSlopeSimplicity
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Trace determinant on the positive zero occurrences

This is the exact finite sampling criterion on the GUE and Zeta Ordinates
site. The right endpoint is allowed, and zero is excluded. Every copy of a
root occupies its own column, irrespective of multiplicity.
-/
noncomputable section
open Matrix Complex Zeta23 Filter
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.OrdinateDeterminant
open ActualZeroOrdinate

def node (T x : ℝ) := Complex.exp (((2 * Real.pi * x / T : ℝ) : ℂ) * Complex.I)

theorem node_inj {T x y : ℝ} (ht : 0 < T) (hx : 0 < x) (hxt : x ≤ T)
    (hy : 0 < y) (hyt : y ≤ T) (he : node T x = node T y) : x = y := by
  let z (u : ℝ) := ((2 * Real.pi * u / T : ℝ) : ℂ) * Complex.I
  have hr (u : ℝ) (hp : 0 < u) (hu : u ≤ T) :
      -Real.pi < (z u - (Real.pi : ℂ)*Complex.I).im ∧
        (z u - (Real.pi : ℂ)*Complex.I).im ≤ Real.pi := by
    have h₁ : 0 < 2 * Real.pi * u / T := by positivity
    have h₂ : 2 * Real.pi * u / T ≤ 2 * Real.pi := by
      rw [div_le_iff₀ ht]
      gcongr
    simp [z]
    constructor <;> linarith
  have hz := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hr x hx hxt).1 (hr x hx hxt).2
    (hr y hy hyt).1 (hr y hy hyt).2
    (by rw [Complex.exp_sub, Complex.exp_sub]; exact congrArg (fun c : ℂ =>
      c / Complex.exp ((Real.pi : ℂ) * Complex.I)) he)
  have hi := congrArg Complex.im (sub_left_inj.mp hz)
  have hpi := Real.pi_pos
  simp [z] at hi
  field_simp at hi
  exact hi

variable {n : ℕ}

def ordinateTrace (x : Fin n → ℝ) (u : ℝ) : ℂ :=
  ∑ i, Complex.exp (((u * x i : ℝ) : ℂ) * Complex.I)

def samples (T : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => ordinateTrace x (2 * Real.pi * ((j.val : ℝ) - k.val) / T)

theorem node_pow (T x : ℝ) (j : ℕ) :
    node T x ^ j = Complex.exp (((2 * Real.pi * j / T * x : ℝ) : ℂ) * Complex.I) := by
  unfold node
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem samples_eq (T : ℝ) (x : Fin n → ℝ) :
    samples T x = (Matrix.vandermonde (node T ∘ x))ᵀ *
      ((Matrix.vandermonde (node T ∘ x))ᵀ)ᴴ := by
  apply Matrix.ext
  intro j k
  simp only [samples, Matrix.of_apply, ordinateTrace, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Matrix.vandermonde_apply, Function.comp_apply, node_pow,
    Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem det_exact (T : ℝ) (x : Fin n → ℝ) :
    (samples T x).det =
      (↑(Complex.normSq (∏ i, ∏ j > i, (node T (x j) - node T (x i)))) : ℂ) := by
  rw [samples_eq, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_transpose,
    Matrix.det_vandermonde, Complex.star_def, Complex.mul_conj]
  rfl

theorem det_positive_iff {T : ℝ} (ht : 0 < T) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i ∧ x i ≤ T) :
    0 < (samples T x).det.re ↔ Function.Injective x := by
  rw [samples_eq, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_transpose,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_pos,
    Matrix.det_vandermonde_ne_zero_iff]
  exact ⟨fun h i j e => h (congrArg (node T) e), fun h i j e =>
    h (node_inj ht (hx i).1 (hx i).2 (hx j).1 (hx j).2 e)⟩

def heights (T : ℝ) (i : Fin (Ncount 0 T)) : ℝ :=
  copyOrdinate T ((Fintype.equivFinOfCardEq (card_copies T)).symm i)

theorem heights_bounds (T : ℝ) (i : Fin (Ncount 0 T)) :
    0 < heights T i ∧ heights T i ≤ T :=
  (mem_cutoff.mp ((Fintype.equivFinOfCardEq (card_copies T)).symm i).1.2).2

theorem actual_det_iff {T : ℝ} (ht : 0 < T) :
    0 < (samples T (heights T)).det.re ↔
      ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 := by
  rw [det_positive_iff ht _ (heights_bounds T), ← copyOrdinate_injective_iff]
  let e := Fintype.equivFinOfCardEq (card_copies T)
  constructor
  · intro h i j he
    apply e.injective
    apply h
    change copyOrdinate T (e.symm (e i)) = copyOrdinate T (e.symm (e j))
    simpa only [Equiv.symm_apply_apply] using he
  · exact fun h => h.comp e.symm.injective

open scoped ComplexOrder in
/-- The rank counts distinct ordinates, with no separation hypothesis. -/
theorem samples_rank {T : ℝ} (ht : 0 < T) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i ∧ x i ≤ T) :
    (samples T x).rank = Fintype.card (Set.range x) := by
  classical
  rw [samples_eq, Matrix.rank_self_mul_conjTranspose, Matrix.rank_transpose]
  let U := Set.range x
  let r := Fintype.card U
  let e : Fin r ≃ U := (Fintype.equivFin U).symm
  let j : Fin n → U := fun i => ⟨x i, i, rfl⟩
  have hj : Function.Surjective j := by
    rintro ⟨z,i,rfl⟩
    exact ⟨i,rfl⟩
  have hr : r ≤ n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective j hj
  let A : Matrix U (Fin n) ℂ := Matrix.of fun u k => node T u.val ^ k.val
  let v : Fin r → ℂ := fun i => node T (e i).val
  let l : Fin r → Fin n := fun i => (e i).property.choose
  have hl (i : Fin r) : x (l i) = (e i).val := (e i).property.choose_spec
  have hv : Function.Injective v := by
    intro i k he
    apply e.injective
    apply Subtype.ext
    have hi := hx (l i)
    have hk := hx (l k)
    rw [hl] at hi hk
    exact node_inj ht hi.1 hi.2 hk.1 hk.2 he
  have hdet := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hvsub : Matrix.vandermonde v =
      (Matrix.vandermonde (node T ∘ x)).submatrix l (Fin.castLE hr) := by
    apply Matrix.ext
    intro i k
    simp [Matrix.vandermonde_apply, v, hl]
  apply le_antisymm
  · have hsub : Matrix.vandermonde (node T ∘ x) = A.submatrix j id := by
      apply Matrix.ext
      intro i k
      rfl
    rw [hsub]
    exact (Matrix.rank_submatrix_le A j id).trans (Matrix.rank_le_card_height A)
  · have hbound := Matrix.rank_mul_le_left (Matrix.vandermonde v) (Matrix.vandermonde v)⁻¹
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.rank_one, Fintype.card_fin] at hbound
    refine hbound.trans ?_
    rw [hvsub]
    exact Matrix.rank_submatrix_le _ _ _

theorem actual_simple_iff {T : ℝ} (ht : 0 < T) (rh : RiemannHypothesis) :
    0 < (samples T (heights T)).det.re ↔ ∀ ρ ∈ cutoff T, zeroMult ρ = 1 := by
  rw [actual_det_iff ht]
  refine ⟨fun h ρ hρ => (h ρ hρ).2, fun h ρ hρ => ⟨?_, h ρ hρ⟩⟩
  have hz := (mem_cutoff.mp hρ).1
  apply rh ρ hz.1
  · rintro ⟨m, he⟩
    have hpos := hz.2.1
    rw [he] at hpos
    simp at hpos
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · intro he
    have hlt := hz.2.2
    simp [he] at hlt


/-- The site's normalized matrix when at least one occurrence is present. -/
def normalized (T : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((n : ℂ)⁻¹) • samples T x

theorem normalized_det (T : ℝ) (x : Fin n → ℝ) :
    (normalized T x).det = (n : ℂ)⁻¹ ^ n *
      (↑(Complex.normSq (∏ i, ∏ j > i, (node T (x j) - node T (x i)))) : ℂ) := by
  rw [normalized, Matrix.det_smul, Fintype.card_fin, det_exact]

theorem normalized_simple_iff {T : ℝ} (ht : 0 < T) (rh : RiemannHypothesis)
    (hn : 0 < Ncount 0 T) :
    0 < (normalized T (heights T)).det.re ↔ ∀ ρ ∈ cutoff T, zeroMult ρ = 1 := by
  rw [← actual_simple_iff ht rh, normalized, Matrix.det_smul, Fintype.card_fin]
  have hp : 0 < ((Ncount 0 T : ℝ)⁻¹ ^ Ncount 0 T) := by positivity
  have he : ((Ncount 0 T : ℂ)⁻¹ ^ Ncount 0 T) =
      (↑((Ncount 0 T : ℝ)⁻¹ ^ Ncount 0 T) : ℂ) := by simp
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos_iff_of_pos_left hp

/-- A fixed multiple zero invalidates every later determinant test. -/
theorem allSimple_iff_cofinal (rh : RiemannHypothesis) :
    CriticalSignDetector.AllSimple ↔
      ∃ᶠ T : ℝ in Filter.atTop, 0 < (samples T (heights T)).det.re := by
  constructor
  · intro h
    exact Filter.Eventually.frequently ((Filter.eventually_gt_atTop (0:ℝ)).mono
      fun T hT => (actual_simple_iff hT rh).mpr (h T))
  · intro h T z hz
    obtain ⟨U, hU, hu, ht⟩ := (h.and_eventually
      ((Filter.eventually_gt_atTop (0:ℝ)).and (Filter.eventually_ge_atTop T))).exists
    obtain ⟨hρ, hp, hT⟩ := mem_cutoff.mp hz
    exact (actual_simple_iff hu rh).mp hU z (mem_cutoff.mpr ⟨hρ, hp, hT.trans ht⟩)

end RiemannResearch.Analysis.OrdinateDeterminant
