import RiemannResearch.Analysis.GramDeletion
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Projection minors and factorial statistics from a common Gram law

Source: user-provided argument extending GramDeletion. The two count generating
functions follow from the ordered minor law and Sylvester's determinant identity.
The loss and transfer results use only finite incidence and a moment bound.
See PROJECTION_MINOR_TRANSFER.md for the analytic application and open comparison.
-/

noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped Matrix
namespace RiemannResearch.Analysis.VandermondeParity
variable {n r : ℕ}

/-- Ordered column law. Its pushforward by image is the unordered law. -/
def gramProb (f : Fin r → Fin n → ℂ) (x : Fin r → Fin n) : ℝ :=
  minorMass f x / totalMass f

theorem gramProb_nonneg (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (x : Fin r → Fin n) : 0 ≤ gramProb f x :=
  div_nonneg (sq_nonneg _) hf.le

theorem sum_gramProb (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f) :
    ∑ x, gramProb f x = 1 := by
  unfold gramProb
  rw [← sum_div]
  exact div_self hf.ne'

def gramProjection (f : Fin r → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.of f)ᴴ * (atomGram f 1)⁻¹ * Matrix.of f

def gramBlock (f : Fin r → Fin n → ℂ) (A : Finset (Fin n)) : Matrix A A ℂ :=
  (gramProjection f).submatrix Subtype.val Subtype.val

private theorem baseGram_det (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f) :
    (atomGram f 1).det ≠ 0 := by
  have h : (totalMass f : ℂ) = (r.factorial : ℂ) * (atomGram f 1).det := by
    simpa only [totalMass, Pi.one_apply, prod_const_one, one_mul] using ordered_minors f 1
  intro hz
  rw [hz, mul_zero] at h
  exact hf.ne' (Complex.ofReal_eq_zero.mp h)

private theorem atomGram_entry (f : Fin r → Fin n → ℂ) (w : Fin n → ℝ)
    (a b : Fin r) :
    atomGram f w a b = ∑ j, f a j * (w j : ℂ) * star (f b j) := by
  unfold atomGram weightedGram
  rw [Matrix.of_apply, integral_fintype Integrable.of_finite]
  simp [Measure.real]

theorem atomGram_matrix (f : Fin r → Fin n → ℂ) :
    atomGram f 1 = Matrix.of f * (Matrix.of f)ᴴ := by
  ext i j
  simp [atomGram_entry, Matrix.mul_apply]

private def restrictColumns (f : Fin r → Fin n → ℂ) (A : Finset (Fin n)) :
    Matrix (Fin r) A ℂ := Matrix.of fun i j => f i j.val

private theorem atomGram_update (f : Fin r → Fin n → ℂ) (A : Finset (Fin n)) (z : ℝ) :
    atomGram f (fun j => if j ∈ A then z else 1) =
      atomGram f 1 + ((z : ℂ) - 1) • (restrictColumns f A * (restrictColumns f A)ᴴ) := by
  ext i j
  simp only [atomGram_entry, Pi.one_apply, Complex.ofReal_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, conjTranspose_apply, restrictColumns, Matrix.of_apply, smul_eq_mul]
  have hu : (∑ a : A, f i a.val * star (f j a.val)) =
      ∑ a ∈ A, f i a * star (f j a) := A.sum_attach (fun a => f i a * star (f j a))
  rw [hu, Finset.mul_sum]
  have he : (∑ a ∈ A, ((z : ℂ) - 1) * (f i a * star (f j a))) =
      ∑ a : Fin n, if a ∈ A then ((z : ℂ) - 1) * (f i a * star (f j a)) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ A <;> simp [ha]
  ring

private theorem block_mul (f : Fin r → Fin n → ℂ) (A : Finset (Fin n)) :
    (restrictColumns f A)ᴴ * ((atomGram f 1)⁻¹ * restrictColumns f A) = gramBlock f A := by
  rw [← Matrix.mul_assoc]
  ext i j
  simp [gramBlock, gramProjection, restrictColumns, Matrix.mul_apply]

theorem gramProjection_hermitian (f : Fin r → Fin n → ℂ) :
    (gramProjection f)ᴴ = gramProjection f := by
  simp [gramProjection, atomGram_matrix, Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc]

theorem gramProjection_idempotent (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f) :
    gramProjection f * gramProjection f = gramProjection f := by
  have hinv := Matrix.mul_nonsing_inv (atomGram f 1)
    (isUnit_iff_ne_zero.mpr (baseGram_det f hf))
  let B := Matrix.of f
  have he : B * (Bᴴ * ((atomGram f 1)⁻¹ * B)) = B := by
    rw [← Matrix.mul_assoc, show B * Bᴴ = atomGram f 1 from (atomGram_matrix f).symm,
      ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  change (Bᴴ * (atomGram f 1)⁻¹ * B) * (Bᴴ * (atomGram f 1)⁻¹ * B) =
    Bᴴ * (atomGram f 1)⁻¹ * B
  simp only [Matrix.mul_assoc, he]

/-- Probability generating function for the retained count in an arbitrary label set. -/
theorem retained_pgf (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (A : Finset (Fin n)) (z : ℝ) :
    (1 + ((z : ℂ) - 1) • gramBlock f A).det =
      ∑ x : Fin r → Fin n, (gramProb f x : ℂ) * (z : ℂ) ^ (A ∩ univ.image x).card := by
  let G := atomGram f 1
  let B := restrictColumns f A
  let c := (z : ℂ) - 1
  have hd : G.det ≠ 0 := baseGram_det f hf
  have hinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hd)
  have he : G * (1 + (c • (G⁻¹ * B)) * Bᴴ) = G + c • (B * Bᴴ) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_smul,
      ← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.smul_mul]
  calc
    _ = (1 + (c • (G⁻¹ * B)) * Bᴴ).det := by
      rw [Matrix.det_one_add_mul_comm (c • (G⁻¹ * B)) Bᴴ, Matrix.mul_smul]
      exact congrArg (fun M => (1 + c • M).det) (block_mul f A).symm
    _ = (G + c • (B * Bᴴ)).det / G.det := by
      rw [← he, Matrix.det_mul, mul_div_cancel_left₀ _ hd]
    _ = _ := by
      change (atomGram f 1 + ((z : ℂ) - 1) •
        (restrictColumns f A * (restrictColumns f A)ᴴ)).det / (atomGram f 1).det = _
      rw [← atomGram_update, minor_law, Complex.ofReal_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_mul, Finset.prod_ite_mem, Finset.prod_const,
        Complex.ofReal_pow, Finset.inter_comm]
      rfl

/-- Reversing the polynomial gives the generating function of missing labels. -/
theorem omitted_pgf (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (A : Finset (Fin n)) (t : ℝ) :
    ((t : ℂ) • (1 : Matrix A A ℂ) + (1 - (t : ℂ)) • gramBlock f A).det =
      ∑ x : Fin r → Fin n, (gramProb f x : ℂ) * (t : ℂ) ^ (A \ univ.image x).card := by
  have h (z : ℝ) (hz : z ≠ 0) :
      ((z : ℂ) • (1 : Matrix A A ℂ) + (1 - (z : ℂ)) • gramBlock f A).det =
        ∑ x : Fin r → Fin n, (gramProb f x : ℂ) * (z : ℂ) ^ (A \ univ.image x).card := by
    have hn : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    have hz' : (z : ℂ) * (((z⁻¹ : ℝ) : ℂ) - 1) = 1 - (z : ℂ) := by
      rw [Complex.ofReal_inv, mul_sub, mul_inv_cancel₀ hn, mul_one]
    rw [← hz', mul_smul, ← smul_add, Matrix.det_smul, retained_pgf f hf,
      Fintype.card_coe, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_inv, inv_pow, ← Finset.card_sdiff_add_card_inter A (univ.image x),
      pow_add]
    generalize (A \ univ.image x).card = b
    generalize (A ∩ univ.image x).card = a
    field_simp
  by_cases ht : t = 0
  · subst t
    have hd : Continuous (fun z : ℝ =>
        ((z : ℂ) • (1 : Matrix A A ℂ) + (1 - (z : ℂ)) • gramBlock f A).det) := by
      apply Continuous.matrix_det
      fun_prop
    have hs : Continuous (fun z : ℝ => ∑ x : Fin r → Fin n,
        (gramProb f x : ℂ) * (z : ℂ) ^ (A \ univ.image x).card) := by fun_prop
    exact tendsto_nhds_unique_of_eventuallyEq
      (hd.continuousAt.continuousWithinAt (s := Set.Ioi (0 : ℝ)))
      (hs.continuousAt.continuousWithinAt (s := Set.Ioi (0 : ℝ)))
      (eventually_mem_nhdsWithin.mono fun z hz => h z (ne_of_gt hz))
  exact h t ht

def retainedProb (f : Fin r → Fin n → ℂ) (A : Finset (Fin n)) : ℝ :=
  ∑ x : Fin r → Fin n, if A ⊆ univ.image x then gramProb f x else 0

theorem projection_inclusion (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (A : Finset (Fin n)) : (gramBlock f A).det = (retainedProb f A : ℂ) := by
  have h := omitted_pgf f hf A 0
  simp only [Complex.ofReal_zero, zero_smul, sub_zero, one_smul, zero_add] at h
  rw [h, retainedProb, Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : A ⊆ univ.image x
  · simp [hx, Finset.sdiff_eq_empty_iff_subset.mpr hx]
  have he : (A \ univ.image x).card ≠ 0 := by
    simpa only [Ne, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] using hx
  simp [hx, zero_pow he]

theorem projection_avoidance (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (A : Finset (Fin n)) :
    (1 - gramBlock f A).det =
      ((∑ x : Fin r → Fin n, if Disjoint A (univ.image x) then gramProb f x else 0 : ℝ) : ℂ) := by
  have h := retained_pgf f hf A 0
  simp only [Complex.ofReal_zero, zero_sub, neg_smul, one_smul, ← sub_eq_add_neg] at h
  rw [h, Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : Disjoint A (univ.image x)
  · simp [hx, Finset.disjoint_iff_inter_eq_empty.mp hx]
  have he : (A ∩ univ.image x).card ≠ 0 := by
    simpa only [Ne, Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty] using hx
  simp [hx, zero_pow he]

/-- Defect of a label, defined as an omission probability. -/
def gramDefect (f : Fin r → Fin n → ℂ) (i : Fin n) : ℝ :=
  ∑ x : Fin r → Fin n, if i ∈ univ.image x then 0 else gramProb f x

theorem gramDefect_bounds (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (i : Fin n) : 0 ≤ gramDefect f i ∧ gramDefect f i ≤ 1 := by
  constructor
  · exact sum_nonneg fun x _ => by split <;> first | exact le_rfl | exact gramProb_nonneg f hf x
  · rw [← sum_gramProb f hf]
    exact sum_le_sum fun x _ => by split <;> first | exact le_rfl | exact gramProb_nonneg f hf x

theorem sum_gramDefect (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f) :
    ∑ i, gramDefect f i = ((n - r : ℕ) : ℝ) := by
  unfold gramDefect
  rw [sum_comm]
  calc
    _ = ∑ x : Fin r → Fin n, ((n - r : ℕ) : ℝ) * gramProb f x := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : gramProb f x = 0
      · simp [hx]
      have he : (univ.image x).card = r := by
        rw [card_image_of_injective _ (minor_injective f x hx), card_univ, Fintype.card_fin]
      have hh : (univ.filter fun i => i ∉ univ.image x) = univ \ univ.image x := by
        ext; simp
      have e (i : Fin n) : (if i ∈ univ.image x then 0 else gramProb f x) =
          if i ∉ univ.image x then gramProb f x else 0 := by
        by_cases h : i ∈ univ.image x <;> simp [h]
      simp_rw [e]
      rw [← sum_filter, hh, sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ _),
        he, card_univ, Fintype.card_fin]
    _ = _ := by rw [← mul_sum, sum_gramProb f hf, mul_one]

theorem lost_eq (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (A : Finset (Fin n)) :
    1 - retainedProb f A =
      ∑ x : Fin r → Fin n, if A ⊆ univ.image x then 0 else gramProb f x := by
  rw [← sum_gramProb f hf, retainedProb, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp

theorem gramDefect_diagonal (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (i : Fin n) : (gramDefect f i : ℂ) = 1 - gramProjection f i i := by
  have he : 1 - retainedProb f {i} = gramDefect f i := by
    simp only [lost_eq f hf, singleton_subset_iff, gramDefect]
  rw [← he, Complex.ofReal_sub, Complex.ofReal_one, ← projection_inclusion f hf]
  congr 1
  rw [Matrix.det_unique]
  simp [gramBlock]

theorem lost_bounds (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (A : Finset (Fin n)) :
    0 ≤ 1 - retainedProb f A ∧ 1 - retainedProb f A ≤ ∑ i ∈ A, gramDefect f i := by
  rw [lost_eq f hf]
  constructor
  · exact sum_nonneg fun x _ => by split <;> first | exact le_rfl | exact gramProb_nonneg f hf x
  unfold gramDefect
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hnn (i : Fin n) (_ : i ∈ A) :
      0 ≤ if i ∈ univ.image x then 0 else gramProb f x := by
    split <;> first | exact le_rfl | exact gramProb_nonneg f hf x
  split
  · exact sum_nonneg hnn
  · rename_i hx
    obtain ⟨i,hi,ho⟩ := Finset.not_subset.mp hx
    simpa only [if_neg ho] using Finset.single_le_sum hnn hi

/-- Integrated probability of a mismatch. Events seen by each label can overlap. -/
theorem gram_local_coupling {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) [IsFiniteMeasure μ] (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (A : ι → Finset (Fin n)) (hm : ∀ i, MeasurableSet {t | i ∈ A t})
    {q : ℝ} (hq : ∀ i, μ.real {t | i ∈ A t} ≤ q) :
    (∫ t, 1 - retainedProb f (A t) ∂μ) ≤ ((n - r : ℕ) : ℝ) * q := by
  let b := fun i : Fin n => {t | i ∈ A t}.indicator (fun _ => gramDefect f i)
  have hi (i : Fin n) : Integrable (b i) μ := (integrable_const _).indicator (hm i)
  calc
    _ ≤ ∫ t, ∑ i, b i t ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun t => (lost_bounds f hf (A t)).1)
        (integrable_finsetSum _ fun i _ => hi i)
      refine ae_of_all _ fun t => (lost_bounds f hf (A t)).2.trans_eq ?_
      simp only [b, Set.indicator, Set.mem_setOf_eq]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ ∑ i, gramDefect f i * q := by
      rw [integral_finsetSum _ fun i _ => hi i]
      refine sum_le_sum fun i _ => ?_
      unfold b
      rw [integral_indicator (hm i), setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hq i) (gramDefect_bounds f hf i).1
    _ = _ := by rw [← sum_mul, sum_gramDefect f hf]

variable {α : Type*}

/-- Absolute incident mass. For ordered injective tuples use their image as A. -/
def incidentMass (s : Finset α) (A : α → Finset (Fin n)) (w : α → ℂ) (i : Fin n) : ℝ :=
  ∑ a ∈ s, if i ∈ A a then ‖w a‖ else 0

theorem factorial_identity (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (s : Finset α) (A : α → Finset (Fin n)) (w : α → ℂ) :
    ∑ a ∈ s, w a * (gramBlock f (A a)).det =
      ∑ x : Fin r → Fin n, (gramProb f x : ℂ) *
        ∑ a ∈ s, if A a ⊆ univ.image x then w a else 0 := by
  simp only [projection_inclusion f hf, retainedProb, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  by_cases hx : A a ⊆ univ.image x <;> simp [hx, mul_comm]

theorem factorial_charge (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (s : Finset α) (A : α → Finset (Fin n)) (w : α → ℂ) :
    ‖(∑ a ∈ s, w a) - ∑ a ∈ s, w a * (gramBlock f (A a)).det‖ ≤
      ∑ i, gramDefect f i * incidentMass s A w i := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  simp only [incidentMass, Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  have h := lost_bounds f hf (A a)
  rw [projection_inclusion f hf, ← mul_one_sub, norm_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
  apply (mul_le_mul_of_nonneg_left h.2 (norm_nonneg (w a))).trans_eq
  simp only [mul_ite, mul_zero, ← sum_filter]
  rw [mul_comm, sum_mul]
  simp

/-- General conjugate-exponent deletion bound. Divide by n on both sides to
put both factors on the uniform label measure. -/
theorem factorial_holder (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (s : Finset α) (A : α → Finset (Fin n)) (w : α → ℂ)
    {p : ℝ} (hp : 1 < p) :
    ‖(∑ a ∈ s, w a) - ∑ a ∈ s, w a * (gramBlock f (A a)).det‖ ≤
      ((n - r : ℕ) : ℝ) ^ (1 - 1/p) *
        (∑ i, incidentMass s A w i ^ p) ^ (1 / p) := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq := (Real.holderConjugate_iff.mp hpq.symm).1.le
  have hb (i : Fin n) (_ : i ∈ univ) : 0 ≤ incidentMass s A w i :=
    sum_nonneg fun a _ => by split <;> first | exact norm_nonneg _ | exact le_rfl
  apply (factorial_charge f hf s A w).trans
  apply (Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq.symm
    (fun i _ => (gramDefect_bounds f hf i).1) hb).trans
  have he : 1 - 1/p = 1/q := by
    rw [one_div, one_div]
    linarith [hpq.inv_add_inv_eq_one]
  rw [he, ← sum_gramDefect f hf]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg
    (sum_nonneg fun i hi => Real.rpow_nonneg (hb i hi) _) _)
  refine Real.rpow_le_rpow (sum_nonneg fun i _ =>
    Real.rpow_nonneg (gramDefect_bounds f hf i).1 _) (sum_le_sum fun i _ => ?_)
      (one_div_nonneg.mpr (zero_le_one.trans hq))
  obtain ⟨h0,h1⟩ := gramDefect_bounds f hf i
  exact Real.rpow_le_self_of_le_one h0 h1 hq

/-- An arbitrary finite family of weighted tests at one height. The index
type may change with the number of labels, as it does for injective tuples. -/
structure GramTest where
  sites : ℕ
  rows : ℕ
  f : Fin rows → Fin sites → ℂ
  positive : 0 < totalMass f
  indices : Type
  terms : Finset indices
  labels : indices → Finset (Fin sites)
  weight : indices → ℂ

namespace GramTest

def full (X : GramTest) : ℂ := (∑ a ∈ X.terms, X.weight a) / X.sites

def retained (X : GramTest) : ℂ :=
  (∑ a ∈ X.terms, X.weight a * (gramBlock X.f (X.labels a)).det) / X.sites

def fraction (X : GramTest) : ℝ := ((X.sites - X.rows : ℕ) : ℝ) / X.sites

def incidentMoment (X : GramTest) (p : ℝ) : ℝ :=
  (∑ i, incidentMass X.terms X.labels X.weight i ^ p) / X.sites

theorem normalized_bound (X : GramTest) {p : ℝ} (hp : 1 < p) :
    ‖X.full - X.retained‖ ≤ X.fraction ^ (1 - 1/p) * (X.incidentMoment p) ^ (1/p) := by
  unfold full retained fraction incidentMoment
  rw [← sub_div, norm_div, Complex.norm_natCast]
  have hb (i : Fin X.sites) : 0 ≤ incidentMass X.terms X.labels X.weight i :=
    sum_nonneg fun a _ => by split <;> first | exact norm_nonneg _ | exact le_rfl
  have he : 0 < 1 - 1/p := sub_pos.mpr (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp)
  apply (div_le_div_of_nonneg_right
    (factorial_holder X.f X.positive X.terms X.labels X.weight hp) (Nat.cast_nonneg _)).trans_eq
  rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Real.div_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hb i) _) (Nat.cast_nonneg _),
    div_mul_div_comm, ← Real.rpow_add_of_nonneg (Nat.cast_nonneg _) he.le (by positivity),
    sub_add_cancel, Real.rpow_one]

/-- Conditional transfer along any filter. The analytic input is only
a bounded moment of the absolute incident mass and a vanishing deleted fraction. -/
theorem growing_rank_iff {ι : Type*} {l : Filter ι} (X : ι → GramTest)
    {p : ℝ} (hp : 1 < p)
    (hδ : Tendsto (fun t => (X t).fraction) l (𝓝 0))
    {C : ℝ} (hm : ∀ᶠ t in l, (X t).incidentMoment p ≤ C) (z : ℂ) :
    Tendsto (fun t => (X t).full) l (𝓝 z) ↔ Tendsto (fun t => (X t).retained) l (𝓝 z) := by
  have he : 0 < 1 - 1/p := sub_pos.mpr (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp)
  have hb : Tendsto (fun t => (X t).fraction ^ (1 - 1/p) * C ^ (1/p)) l (𝓝 0) := by
    simpa using (hδ.rpow_const_nhds_zero he).mul_const (C ^ (1 / p))
  have hd : Tendsto (fun t => (X t).full - (X t).retained) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hm] with t ht
    refine ((X t).normalized_bound hp).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ?_ ht (by positivity)) ?_)
    · unfold incidentMoment
      refine div_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg ?_ _) (Nat.cast_nonneg _)
      exact sum_nonneg fun a _ => by split <;> first | exact norm_nonneg _ | exact le_rfl
    · unfold fraction
      positivity
  constructor
  · intro h
    simpa using h.sub hd
  · intro h
    simpa using hd.add h

end GramTest

end RiemannResearch.Analysis.VandermondeParity
