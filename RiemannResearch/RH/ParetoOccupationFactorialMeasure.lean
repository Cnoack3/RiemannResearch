import RiemannResearch.Probability.DistinctTupleDetermination
import RiemannResearch.RH.ParetoOccupationVariance
import Mathlib.Data.Fintype.CardEmbedding

/-!
# All factorial moment measures of the continuum Pareto occupation law

Both sides below are actual measures on tuples. The first counts ordered
tuples of distinct particle labels in the same random configuration used
to construct the continuum law. The second has the measurable determinant
density of the weighted Mellin kernel. Equality of measures includes
unbounded nonnegative Borel tests.
-/

noncomputable section

open MeasureTheory Filter Function Set Matrix
open scoped BigOperators ENNReal
namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency RiemannResearch.Probability.FiniteSelection
open RiemannResearch.Probability.DistinctTuple
open ProbabilityTheory.ContinuousProjectionDPP

def takeLabels {n k : ℕ} (e : Fin k ↪ Fin n) (x : Fin n → ℝ) : Fin k → ℝ := x ∘ e

private theorem measurable_takeLabels {n k : ℕ} (e : Fin k ↪ Fin n) : Measurable (takeLabels e) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (e i)

private def tupleComponent (J : Finset ℕ) (k : ℕ) : Measure (Fin k → ℝ) :=
  ∑ e : Fin k ↪ Fin J.card, (labelled J).map (takeLabels e)

/-- Expected ordered factorial measure of the continuum Bernoulli mixture. -/
def factorialMeasure (b : Schedule) (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.sum fun J : Finset ℕ => (modes b) {J} • tupleComponent J k

/-- The determinant candidate on the whole frequency line uses the jointly measurable
version of the kernel and the original angular reference measure. -/
def factorialKernelMeasure (b : Schedule) (k : ℕ) : Measure (Fin k → ℝ) :=
  (Measure.pi fun _ : Fin k => frequencyMeasure).withDensity
    (fun x => ENNReal.ofReal (densityAt b k x).re)

private theorem measurable_rect {k : ℕ} {A : Fin k → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (rectangle A) := MeasurableSet.univ_pi hA

private theorem mem_rect {k : ℕ} {A : Fin k → Set ℝ} {x : Fin k → ℝ} :
    x ∈ rectangle A ↔ ∀ i, x i ∈ A i := by simp [rectangle,Set.mem_pi]

private theorem injective_measurable (k : ℕ) : MeasurableSet {x : Fin k → ℝ | Injective x} := by
  have he : {x : Fin k → ℝ | Injective x} = ⋂ i, ⋂ j, (if i = j then Set.univ else {x | x i = x j}ᶜ) := by
    ext x
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · intro h i j
      by_cases hij : i = j
      · simp [hij]
      · simpa only [if_neg hij,Set.mem_compl_iff,Set.mem_ofPred_eq] using
          (show x i ≠ x j from fun he => hij (h he))
    · intro h i j he
      by_contra hij
      simpa [hij,he] using h i j
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases h : i = j
  · simp [h]
  · simpa [h] using (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

private theorem tuple_integral (J : Finset ℕ) (k : ℕ) (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y ∂tupleComponent J k) =
      ∫⁻ x, ∑ e : Fin k ↪ Fin J.card, f (takeLabels e x) ∂labelled J := by
  have hm (e : Fin k ↪ Fin J.card) : Measurable (fun x : Fin J.card → ℝ => f (takeLabels e x)) :=
    hf.comp (measurable_takeLabels e)
  rw [tupleComponent,lintegral_finsetSum_measure,lintegral_finsetSum
    (Finset.univ : Finset (Fin k ↪ Fin J.card)) (fun e _ => hm e)]
  exact Finset.sum_congr rfl fun e _ => lintegral_map hf (measurable_takeLabels e)

/-- The mixture expectation sums each ordered tuple of distinct particles once. -/
theorem factorialMeasure_integral (b : Schedule) (k : ℕ)
    (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y ∂factorialMeasure b k) =
      ∑' J : Finset ℕ, (modes b) {J} *
        ∫⁻ x, ∑ e : Fin k ↪ Fin J.card, f (takeLabels e x) ∂labelled J := by
  rw [factorialMeasure,lintegral_sum_measure]
  apply tsum_congr
  intro J
  rw [lintegral_smul_measure,tuple_integral J k f hf]
  rfl

private theorem tuple_count {n k : ℕ} (B : Set ℝ) (x : Fin n → ℝ) :
    (∑ e : Fin k ↪ Fin n, (diagonalBox k B).indicator (fun _ => (1 : ℝ≥0∞)) (takeLabels e x)) =
      (k.factorial : ℝ≥0∞) * ((windowCount B x).choose k : ℝ≥0∞) := by
  classical
  let H : Finset (Fin n) := Finset.univ.filter (fun i => x i ∈ B)
  let T : Finset (Fin k ↪ Fin n) := Finset.univ.filter fun e => ∀ i, e i ∈ H
  let E : (Fin k ↪ ↥H) ≃ ↥T :=
    { toFun := fun e => ⟨e.trans (Function.Embedding.subtype _), by
        simp [T]⟩
      invFun := fun e => ⟨fun i => ⟨e.val i,(Finset.mem_filter.mp e.property).2 i⟩,
        fun i j hij => e.val.injective (congrArg Subtype.val hij)⟩
      left_inv := fun e => by ext i; rfl
      right_inv := fun e => by ext i; rfl }
  have ht : T.card = k.factorial * (windowCount B x).choose k := by
    rw [← Fintype.card_coe,← Fintype.card_congr E,Fintype.card_embedding_eq,Fintype.card_coe,
      Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose]
    rfl
  calc
    _ = ∑ e ∈ T, (1 : ℝ≥0∞) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      have he : takeLabels e x ∈ diagonalBox k B ↔ ∀ i, e i ∈ H := by
        simp [diagonalBox,mem_rect,H,takeLabels]
      simp only [Set.indicator_apply,he]
    _ = _ := by simp [ht,Nat.cast_mul]

private theorem factorial_box (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) (k : ℕ) :
    factorialMeasure b k (diagonalBox k B) = ENNReal.ofReal (integratedCorrelation b B k) := by
  let Q := diagonalBox k B
  let f := Q.indicator (fun _ => (1 : ℝ≥0∞))
  have hm : MeasurableSet Q := measurable_rect fun _ => hB
  let g := fun c : Measure ℝ => (k.factorial : ℝ≥0∞)*((count B c).choose k : ℝ≥0∞)
  have hg : Measurable g := measurable_const.mul ((measurable_of_countable
    (fun n : ℕ => (n.choose k : ℝ≥0∞))).comp (measurable_count hB))
  have he : (∫⁻ x, f x ∂factorialMeasure b k) = ∫⁻ c, g c ∂continuum b := by
    rw [factorialMeasure_integral b k f (measurable_const.indicator hm),continuum,mix_eq_sum,
      lintegral_sum_measure]
    apply tsum_congr
    intro J
    rw [lintegral_smul_measure,component,lintegral_map hg measurable_atoms]
    congr 1
    apply lintegral_congr
    intro x
    simpa only [g,count_atoms hB] using (tuple_count B x (k := k))
  have hli : (∫⁻ c, g c ∂continuum b) =
      ENNReal.ofReal (∫ c, (k.factorial : ℝ)*((count B c).choose k : ℝ) ∂continuum b) := by
    rw [ofReal_integral_eq_lintegral_ofReal ((choose_integrable b hB k).const_mul _)
      (ae_of_all _ fun _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    apply lintegral_congr
    intro c
    simp [g,ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hli,integral_const_mul,mean_choose_window b hB k] at he
  have hc : (k.factorial : ℝ)*(integratedCorrelation b B k / (k.factorial : ℝ)) =
      integratedCorrelation b B k := by field_simp
  simpa [f,lintegral_indicator hm,Q,hc] using he

private theorem kernel_box (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) (k : ℕ) :
    factorialKernelMeasure b k (diagonalBox k B) = ENNReal.ofReal (integratedCorrelation b B k) := by
  have hm : MeasurableSet (diagonalBox k B) := measurable_rect fun _ => hB
  rw [factorialKernelMeasure,withDensity_apply _ hm]
  change (∫⁻ x, ENNReal.ofReal (densityAt b k x).re
    ∂(Measure.pi fun _ : Fin k => frequencyMeasure).restrict (Set.univ.pi fun _ => B)) = _
  rw [Measure.restrict_pi_pi]
  change (∫⁻ x, ENNReal.ofReal (RCLike.re (densityAt b k x))
    ∂(Measure.pi fun _ : Fin k => frequencyMeasure.restrict B)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (densityAt_integrable b B k).re
    (densityAt_re_nonneg_ae b B k), integral_re (densityAt_integrable b B k)]
  rfl

private theorem box_univ (k : ℕ) : diagonalBox k Set.univ = Set.univ := by
  ext x
  simp [diagonalBox,mem_rect]

instance factorialMeasure_finite (b : Schedule) (k : ℕ) : IsFiniteMeasure (factorialMeasure b k) where
  measure_univ_lt_top := by
    rw [← box_univ k,factorial_box b MeasurableSet.univ k]
    exact ENNReal.ofReal_lt_top

instance factorialKernelMeasure_finite (b : Schedule) (k : ℕ) :
    IsFiniteMeasure (factorialKernelMeasure b k) where
  measure_univ_lt_top := by
    rw [← box_univ k,kernel_box b MeasurableSet.univ k]
    exact ENNReal.ofReal_lt_top

private theorem tuple_rect (J : Finset ℕ) {k : ℕ} (A : Fin k → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    tupleComponent J k (rectangle A) =
      ∑ e : Fin k ↪ Fin J.card, labelled J {x | ∀ i, x (e i) ∈ A i} := by
  rw [tupleComponent,Measure.finsetSum_apply Finset.univ _ (rectangle A)]
  apply Finset.sum_congr rfl
  intro e _
  rw [Measure.map_apply (measurable_takeLabels e) (measurable_rect hA)]
  congr 1
  ext x
  exact mem_rect

private theorem factorial_symmetric (b : Schedule) (k : ℕ) : RectangleSymmetric (factorialMeasure b k) := by
  intro A hA σ
  have hσ : MeasurableSet (rectangle (A ∘ σ)) := measurable_rect fun i => hA (σ i)
  rw [factorialMeasure,Measure.sum_apply _ hσ,
    Measure.sum_apply _ (measurable_rect hA)]
  apply tsum_congr
  intro J
  simp only [Measure.smul_apply,smul_eq_mul]
  congr 1
  rw [tuple_rect J (A ∘ σ) (fun i => hA (σ i)),tuple_rect J A hA]
  let E := Equiv.embeddingCongr σ (Equiv.refl (Fin J.card))
  calc
    _ = ∑ e : Fin k ↪ Fin J.card, labelled J {x | ∀ i, x ((E e) i) ∈ A i} := by
      apply Finset.sum_congr rfl
      intro e _
      congr 1
      ext x
      change (∀ i, x (e i) ∈ A (σ i)) ↔ ∀ i, x (e (σ.symm i)) ∈ A i
      exact ⟨fun h i => by simpa using h (σ.symm i),fun h i => by simpa using h (σ i)⟩
    _ = _ := E.sum_comp (fun e => labelled J {x | ∀ i, x (e i) ∈ A i})

private theorem factorial_injective (b : Schedule) (k : ℕ) : ∀ᵐ x ∂factorialMeasure b k, Injective x := by
  let I := {x : Fin k → ℝ | Injective x}
  have hm : MeasurableSet I := injective_measurable k
  change factorialMeasure b k Iᶜ = 0
  rw [factorialMeasure,Measure.sum_apply _ hm.compl]
  apply ENNReal.tsum_eq_zero.mpr
  intro J
  rw [Measure.smul_apply,tupleComponent,Measure.finsetSum_apply Finset.univ _ Iᶜ]
  simp only [smul_eq_mul]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro e _
  rw [Measure.map_apply (measurable_takeLabels e) hm.compl]
  have hj := ae_injective_law (integrable_squaredDet (family J) (family_memLp J))
  exact hj.mono (fun x hx => hx.comp e.injective)

private theorem measurable_factorial_weight (b : Schedule) (k : ℕ) :
    Measurable (fun x => ENNReal.ofReal (densityAt b k x).re) :=
  ENNReal.measurable_ofReal.comp (Complex.continuous_re.measurable.comp (measurable_densityAt b k))

private theorem kernel_injective (b : Schedule) (k : ℕ) : ∀ᵐ x ∂factorialKernelMeasure b k, Injective x := by
  rw [factorialKernelMeasure,ae_withDensity_iff (measurable_factorial_weight b k)]
  apply ae_of_all
  intro x h
  by_contra hn
  unfold Injective at hn
  push_neg at hn
  obtain ⟨i,j,hij,hne⟩ := hn
  have hz : densityAt b k x = 0 := by
    apply Matrix.det_zero_of_row_eq hne
    ext l
    simp [hij]
  exact h (by simp [hz])

private theorem kernel_symmetric (b : Schedule) (k : ℕ) : RectangleSymmetric (factorialKernelMeasure b k) := by
  intro A hA σ
  let μ := Measure.pi fun _ : Fin k => frequencyMeasure
  let T := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) σ
  have hT : MeasurePreserving T μ μ := measurePreserving_piCongrLeft (fun _ : Fin k => frequencyMeasure) σ
  have hfun (x : Fin k → ℝ) : T x = x ∘ σ.symm := by
    ext i
    simp [T,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft',eq_rec_constant]
  have hd (x : Fin k → ℝ) : densityAt b k (T x) = densityAt b k x := by
    rw [hfun]
    exact Matrix.det_submatrix_equiv_self σ.symm (Matrix.of fun i j => kernelVersion b (x i) (x j))
  have hp : T ⁻¹' rectangle A = rectangle (A ∘ σ) := by
    ext x
    change T x ∈ rectangle A ↔ _
    rw [hfun,mem_rect,mem_rect]
    exact ⟨fun h i => by simpa [Function.comp_apply] using h (σ i),
      fun h i => by simpa [Function.comp_apply] using h (σ.symm i)⟩
  have hσ : MeasurableSet (rectangle (A ∘ σ)) := measurable_rect fun i => hA (σ i)
  rw [factorialKernelMeasure,withDensity_apply _ hσ,
    withDensity_apply _ (measurable_rect hA),← hp]
  change (∫⁻ x in T ⁻¹' rectangle A, ENNReal.ofReal (densityAt b k x).re ∂μ) = _
  calc
    _ = ∫⁻ x in T ⁻¹' rectangle A, ENNReal.ofReal (densityAt b k (T x)).re ∂μ :=
      lintegral_congr fun x => congrArg (fun z : ℂ => ENNReal.ofReal z.re) (hd x).symm
    _ = _ := hT.setLIntegral_comp_preimage_emb T.measurableEmbedding
      (fun x => ENNReal.ofReal (densityAt b k x).re) (rectangle A)

/-- Every ordered factorial moment measure of the actual continuum mixture is the
measure with density det[K(xᵢ,xⱼ)] relative to the original product angular measure. -/
theorem factorialMeasure_eq_kernel (b : Schedule) (k : ℕ) :
    factorialMeasure b k = factorialKernelMeasure b k :=
  eq_of_diagonal_boxes (factorial_symmetric b k) (kernel_symmetric b k)
    (factorial_injective b k) (kernel_injective b k)
    (fun _ hB => (factorial_box b hB k).trans (kernel_box b hB k).symm)

/-- Arbitrary nonnegative tuple tests, including unbounded ones, in the genuine continuum law. -/
theorem continuum_factorial_tuple_integral (b : Schedule) (k : ℕ)
    (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∑' J : Finset ℕ, (modes b) {J} *
        ∫⁻ x, ∑ e : Fin k ↪ Fin J.card, f (takeLabels e x) ∂labelled J) =
      ∫⁻ x, (ENNReal.ofReal (densityAt b k x).re) * f x ∂(Measure.pi fun _ : Fin k => frequencyMeasure) := by
  rw [← factorialMeasure_integral b k f hf,factorialMeasure_eq_kernel,factorialKernelMeasure]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_factorial_weight b k) hf

end RiemannResearch.RH.Pareto.OccupationLaw
