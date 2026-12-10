import RiemannResearch.RH.ParetoOccupationLaw
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Count PGF and absolute principal-minor expansion

The determinant on the right of `pgf_principal_minors` has the original mode
labels. The infinite series is explicitly defined and absolutely convergent.
Finite determinant expansion follows the alternating-row argument in
`SparseParetoMellinFredholm`, with arbitrary selected mode sets.
-/

noncomputable section
open MeasureTheory Matrix Filter
open scoped BigOperators ENNReal ComplexConjugate Topology

namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency
open RiemannResearch.Probability.FiniteSelection
open ProbabilityTheory.ContinuousProjectionDPP

def labelledGram (B : Set ℝ) (s : Finset ℕ) : Matrix s s ℂ :=
  fun i j => ∫ t in B, conj (modeFeature i.val t) * modeFeature j.val t ∂frequencyMeasure

def minor (B : Set ℝ) (s : Finset ℕ) : ℂ := (labelledGram B s).det

theorem gram_det (B : Set ℝ) (s : Finset ℕ) : (gram B s).det = minor B s :=
  Matrix.det_submatrix_equiv_self (s.orderIsoOfFin rfl).toEquiv (labelledGram B s)

theorem minor_norm_le_one {B : Set ℝ} (hB : MeasurableSet B) (s : Finset ℕ) :
    ‖minor B s‖ ≤ 1 := by
  let hG := windowCompression_isHermitian frequencyMeasure (family s) B
  have hEig := windowCompression_eigenvalues_mem_Icc frequencyMeasure (family s)
    (family_memLp s) (family_gram s) hB
  rw [← gram_det, gram, hG.det_eq_prod_eigenvalues, norm_prod]
  calc
    _ ≤ ∏ _i : Fin s.card, (1 : ℝ) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      simpa [hG, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hEig i).1] using (hEig i).2
    _ = _ := by simp

private theorem all_minors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (w : ℂ) :
    (1 + w • A).det =
      ∑ s : Finset ι, w ^ s.card * (A.submatrix (fun j : s => j.val) (fun j : s => j.val)).det := by
  let D := (Matrix.detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ)
  rw [add_comm]
  change D ((fun i => (w • A) i) + (fun i => (1 : Matrix ι ι ℂ) i)) = _
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = ((w • A).submatrix (fun j : s => j.val) (fun j : s => j.val)).det :=
      Matrix.det_piecewise_one_eq_submatrix_det _ s
    _ = _ := by
      change (w • A.submatrix (fun j : s => j.val) (fun j : s => j.val)).det = _
      simp

/-- Principal minors indexed by their original labels after an injective column selection. -/
theorem det_labelled_minors {n : ℕ} (L : ℕ → ℕ → ℂ) (e : Fin n ↪ ℕ)
    (J : Finset ℕ) (hJ : Finset.univ.map e = J) (w : ℂ) :
    (1 + w • (Matrix.of fun i j => L (e i) (e j))).det =
      ∑ s ∈ J.powerset, w ^ s.card * (Matrix.of (fun i j : s => L i.val j.val)).det := by
  rw [all_minors]
  apply Finset.sum_bij (fun s _ => s.map e)
  · intro s _
    apply Finset.mem_powerset.mpr
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact hJ ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · intro s _ t _ h
    exact Finset.map_injective e h
  · intro s hs
    let t := Finset.univ.filter (fun i : Fin n => e i ∈ s)
    refine ⟨t, Finset.mem_univ _, ?_⟩
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact (Finset.mem_filter.mp hi).2
    · intro hj
      have hjJ := Finset.mem_powerset.mp hs hj
      rw [← hJ] at hjJ
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hjJ
      exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hj⟩, hi⟩
  · intro s _
    rw [Finset.card_map]
    apply congrArg (fun d : ℂ => w ^ s.card * d)
    exact Matrix.det_submatrix_equiv_self (Finset.equivMap e s)
      (Matrix.of (fun i j : s.map e => L i.val j.val))

theorem selected_det (B : Set ℝ) (J : Finset ℕ) (w : ℂ) :
    (1 + w • gram B J).det = ∑ s ∈ J.powerset, w ^ s.card * minor B s :=
  det_labelled_minors
    (fun i j => ∫ t in B, conj (modeFeature i t) * modeFeature j t ∂frequencyMeasure)
    (J.orderEmbOfFin rfl).toEmbedding J (J.map_orderEmbOfFin_univ rfl) w

def term (b : Schedule) (B : Set ℝ) (w : ℂ) (s : Finset ℕ) : ℂ :=
  (∏ j ∈ s, b.weight j) • (w ^ s.card * minor B s)

def fredholm (b : Schedule) (B : Set ℝ) (w : ℂ) : ℂ := ∑' s : Finset ℕ, term b B w s

private theorem majorant (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B)
    (w : ℂ) (s : Finset ℕ) :
    (∏ j ∈ s, b.weight j) * ‖w ^ s.card * minor B s‖ ≤
      ∏ j ∈ s, (b.weight j * ‖w‖) := by
  have hp := Finset.prod_nonneg (s := s) (fun j _ => (b.bounds j).1)
  rw [norm_mul, norm_pow, Finset.prod_mul_distrib, Finset.prod_const]
  exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (minor_norm_le_one hB s) (by positivity)).trans_eq (mul_one _)) hp

theorem fredholm_absolute (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) (w : ℂ) :
    Summable (fun s : Finset ℕ => ‖term b B w s‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (f := fun s : Finset ℕ => ∏ j ∈ s, b.weight j * ‖w‖)
  · intro s
    have hp : 0 ≤ ∏ j ∈ s, b.weight j := Finset.prod_nonneg fun j _ => (b.bounds j).1
    simpa only [term, norm_smul, Real.norm_of_nonneg hp] using majorant b hB w s
  · exact summable_products _ (fun j => mul_nonneg (b.bounds j).1 (norm_nonneg _))
      (b.summable.mul_right ‖w‖)

private theorem pgf_as_integral (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) (z : ℂ) :
    (∫ c, z ^ count B c ∂continuum b) = ∫ J, (1 + (z - 1) • gram B J).det ∂modes b := by
  have h := integral_components b (fun c => z ^ count B c)
    ((measurable_of_countable (fun n : ℕ => z ^ n)).comp (measurable_count hB))
    ((norm_nonneg z).trans (le_max_right _ _)) (component_rank_bound hB z)
  simpa only [component_pgf hB z] using h

theorem pgf_principal_minors (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) (z : ℂ) :
    (∫ c, z ^ count B c ∂continuum b) = fredholm b B (z - 1) := by
  rw [pgf_as_integral b hB z]
  simp_rw [selected_det]
  apply integral_subsets
  apply Summable.of_nonneg_of_le (fun s => mul_nonneg
    (Finset.prod_nonneg fun j _ => (b.bounds j).1) (norm_nonneg _)) (majorant b hB (z - 1))
  exact summable_products _ (fun j => mul_nonneg (b.bounds j).1 (norm_nonneg _))
    (b.summable.mul_right ‖z - 1‖)

end RiemannResearch.RH.Pareto.OccupationLaw
