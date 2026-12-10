import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Recovering a symmetric factorial measure from equal-window tests

A finite symmetric measure on distinct real tuples is determined by its mass
on every diagonal Borel box. Avoiding each complement detects an unordered
transversal of pairwise disjoint cells. Exchangeability then recovers the mass
of an ordered rectangular cell. A countable collection of rational cuts covers
every distinct tuple, without a minimum-spacing requirement.
-/

noncomputable section

open MeasureTheory MeasurableSpace Set Function
open scoped ENNReal BigOperators

namespace RiemannResearch.Probability.DistinctTuple

variable {k : ℕ}

def rectangle (A : Fin k → Set ℝ) : Set (Fin k → ℝ) := Set.univ.pi A

def diagonalBox (k : ℕ) (B : Set ℝ) : Set (Fin k → ℝ) := rectangle fun _ => B

private theorem mem_rectangle {A : Fin k → Set ℝ} {x : Fin k → ℝ} :
    x ∈ rectangle A ↔ ∀ i, x i ∈ A i := by simp [rectangle,Set.mem_pi]

private theorem rectangle_measurable {A : Fin k → Set ℝ} (h : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (rectangle A) := MeasurableSet.univ_pi h

private theorem rectangle_inter (A B : Fin k → Set ℝ) :
    rectangle A ∩ rectangle B = rectangle fun i => A i ∩ B i := by
  ext x
  simp only [Set.mem_inter_iff,mem_rectangle]
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩, fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

/-- Permuting the coordinates of an ordered Borel rectangle leaves its mass unchanged. -/
def RectangleSymmetric (μ : Measure (Fin k → ℝ)) : Prop :=
  ∀ (A : Fin k → Set ℝ), (∀ i, MeasurableSet (A i)) →
    ∀ σ : Equiv.Perm (Fin k), μ (rectangle (A ∘ σ)) = μ (rectangle A)

private def boxClass (k : ℕ) : Set (Set (Fin k → ℝ)) :=
  {s | ∃ B : Set ℝ, MeasurableSet B ∧ s = diagonalBox k B}

private theorem box_class_pi : IsPiSystem (boxClass k) := by
  rintro _ ⟨B,hB,rfl⟩ _ ⟨C,hC,rfl⟩ _
  exact ⟨B ∩ C,hB.inter hC, rectangle_inter _ _⟩

private theorem box_comparison {μ ν : Measure (Fin k → ℝ)} [IsFiniteMeasure μ]
    (hbox : ∀ B : Set ℝ, MeasurableSet B → μ (diagonalBox k B) = ν (diagonalBox k B))
    {s : Set (Fin k → ℝ)} (hs : MeasurableSet[generateFrom (boxClass k)] s) :
    μ s = ν s := by
  have hu : diagonalBox k Set.univ = Set.univ := by ext x; simp [diagonalBox,mem_rectangle]
  apply ext_on_measurableSpace_of_generate_finite inferInstance (boxClass k) _ _ rfl box_class_pi _ hs
  · rintro _ ⟨B,hB,rfl⟩
    exact hbox B hB
  · apply generateFrom_le
    rintro _ ⟨B,hB,rfl⟩
    exact rectangle_measurable fun _ => hB
  · simpa only [hu] using hbox Set.univ MeasurableSet.univ

private theorem transversal (A : Fin k → Set ℝ) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    (⋂ i, (diagonalBox k (A i)ᶜ)ᶜ) = ⋃ σ : Equiv.Perm (Fin k), rectangle (A ∘ σ) := by
  classical
  ext x
  simp only [Set.mem_iInter,Set.mem_compl_iff,diagonalBox,mem_rectangle,
    Set.mem_iUnion,Function.comp_apply,not_forall,not_not]
  constructor
  · intro h
    choose g hg using h
    have hinj : Injective g := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.mp (hd hne) (hg i) (by simpa only [hij] using hg j)
    let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hinj,rfl⟩)
    refine ⟨e.symm, fun j => ?_⟩
    simpa only [show g (e.symm j) = j from e.apply_symm_apply j] using hg (e.symm j)
  · rintro ⟨σ,hσ⟩ i
    exact ⟨σ.symm i, by simpa only [σ.apply_symm_apply] using hσ (σ.symm i)⟩

private theorem transversal_mass (μ : Measure (Fin k → ℝ)) (hm : RectangleSymmetric μ)
    (A : Fin k → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    μ (⋂ i, (diagonalBox k (A i)ᶜ)ᶜ) =
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ≥0∞) * μ (rectangle A) := by
  classical
  have hdis : Pairwise (Disjoint on fun σ : Equiv.Perm (Fin k) => rectangle (A ∘ σ)) := by
    intro σ τ hστ
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra! he
      exact hστ (Equiv.ext he)
    exact Set.disjoint_left.mp (hd hi) (mem_rectangle.mp hx i) (mem_rectangle.mp hy i)
  rw [transversal A hd,measure_iUnion hdis (fun σ => rectangle_measurable (fun i => hA (σ i)))]
  simp [hm A hA,tsum_fintype,nsmul_eq_mul]

theorem disjoint_rectangle_eq {μ ν : Measure (Fin k → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : RectangleSymmetric μ) (hν : RectangleSymmetric ν)
    (hbox : ∀ B : Set ℝ, MeasurableSet B → μ (diagonalBox k B) = ν (diagonalBox k B))
    (A : Fin k → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    μ (rectangle A) = ν (rectangle A) := by
  have hmeas : MeasurableSet[generateFrom (boxClass k)] (⋂ i, (diagonalBox k (A i)ᶜ)ᶜ) :=
    by
      let : MeasurableSpace (Fin k → ℝ) := generateFrom (boxClass k)
      exact MeasurableSet.iInter fun i =>
        (measurableSet_generateFrom (show diagonalBox k (A i)ᶜ ∈ boxClass k from
          ⟨(A i)ᶜ,(hA i).compl,rfl⟩)).compl
  have he := box_comparison hbox hmeas
  rw [transversal_mass μ hμ A hA hd,transversal_mass ν hν A hA hd] at he
  have hr := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hr
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (Equiv.Perm (Fin k)) : ℝ) ≠ 0) hr

private theorem restrict_rectangle_eq {μ ν : Measure (Fin k → ℝ)} [IsFiniteMeasure μ]
    (he : ∀ (A : Fin k → Set ℝ), (∀ i, MeasurableSet (A i)) →
        (Pairwise fun i j => Disjoint (A i) (A j)) → μ (rectangle A) = ν (rectangle A))
    (B : Fin k → Set ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) :
    μ.restrict (rectangle B) = ν.restrict (rectangle B) := by
  let C := fun _ : Fin k => {s : Set ℝ | MeasurableSet s}
  have hgen := generateFrom_eq_pi (C := C) (fun _ => generateFrom_measurableSet)
    (fun _ => (Measure.dirac (0 : ℝ)).toFiniteSpanningSetsIn.isCountablySpanning)
  apply ext_of_generate_finite _ hgen.symm (IsPiSystem.pi fun _ => isPiSystem_measurableSet)
  · rintro _ ⟨A,hA,rfl⟩
    change μ.restrict (rectangle B) (rectangle A) = ν.restrict (rectangle B) (rectangle A)
    have hm (i : Fin k) : MeasurableSet (A i) := hA i (Set.mem_univ _)
    rw [Measure.restrict_apply (rectangle_measurable hm),Measure.restrict_apply (rectangle_measurable hm),
      rectangle_inter]
    exact he _ (fun i => (hm i).inter (hB i)) (fun i j hij =>
      (hd hij).mono Set.inter_subset_right Set.inter_subset_right)
  · simpa using he B hB hd

/-- A finite family of rational comparisons separates every finite tuple of distinct reals. -/
private def cutCell (q : Fin k × Fin k → ℚ) (code : Fin k × Fin k → Bool) : Set ℝ :=
  {t | ∀ p, decide (t < (q p : ℝ)) = code p}

private theorem cut_measurable (q : Fin k × Fin k → ℚ) (code : Fin k × Fin k → Bool) :
    MeasurableSet (cutCell q code) := by
  have he : cutCell q code = ⋂ p, (if code p then Set.Iio (q p : ℝ) else (Set.Iio (q p : ℝ))ᶜ) := by
    ext t
    simp only [cutCell,Set.mem_ofPred_eq,Set.mem_iInter]
    apply forall_congr'
    intro p
    cases h : code p <;> simp [h]
  rw [he]
  exact MeasurableSet.iInter fun p => by cases h : code p <;> simp [h,measurableSet_Iio]

private abbrev Cuts (k : ℕ) :=
  {qc : (Fin k × Fin k → ℚ) × (Fin k → Fin k × Fin k → Bool) // Injective qc.2}

private def cells (c : Cuts k) (i : Fin k) := cutCell c.val.1 (c.val.2 i)

private theorem cells_disjoint (c : Cuts k) : Pairwise fun i j => Disjoint (cells c i) (cells c j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t ht hu
  exact hij (c.property (funext fun p => (ht p).symm.trans (hu p)))

private theorem injective_union : {x : Fin k → ℝ | Injective x} =
    ⋃ c : Cuts k, rectangle (cells c) := by
  classical
  ext x
  simp only [Set.mem_ofPred_eq,Set.mem_iUnion,mem_rectangle]
  constructor
  · intro hx
    have hsep (i j : Fin k) (hij : i ≠ j) : ∃ q : ℚ, decide (x i < (q : ℝ)) ≠ decide (x j < (q : ℝ)) := by
      have hne : x i ≠ x j := fun h => hij (hx h)
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
        exact ⟨q,by simp [hq,not_lt.mpr hq'.le]⟩
      · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
        exact ⟨q,by simp [hq,not_lt.mpr hq'.le]⟩
    let q := fun p : Fin k × Fin k => if h : p.1 ≠ p.2 then (hsep _ _ h).choose else 0
    let code := fun (i : Fin k) (p : Fin k × Fin k) => decide (x i < (q p : ℝ))
    have hi : Injective code := by
      intro i j he
      by_contra hij
      have h := congrFun he (i,j)
      exact (hsep i j hij).choose_spec (by simpa [code,q,hij] using h)
    exact ⟨⟨(q,code),hi⟩, fun _ _ => rfl⟩
  · rintro ⟨c,hc⟩ i j he
    by_contra hij
    exact Set.disjoint_left.mp (cells_disjoint c hij) (hc i) (by simpa only [he] using hc j)

/-- Equal-window tests determine the full finite symmetric factorial measure, hence its
integrals against arbitrary nonnegative Borel functions. -/
theorem eq_of_diagonal_boxes {μ ν : Measure (Fin k → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : RectangleSymmetric μ) (hν : RectangleSymmetric ν)
    (hiμ : ∀ᵐ x ∂μ, Injective x) (hiν : ∀ᵐ x ∂ν, Injective x)
    (hbox : ∀ B : Set ℝ, MeasurableSet B → μ (diagonalBox k B) = ν (diagonalBox k B)) :
    μ = ν := by
  let S := {x : Fin k → ℝ | Injective x}
  have hs : μ.restrict S = ν.restrict S := by
    rw [show S = ⋃ c : Cuts k, rectangle (cells c) from injective_union]
    apply Measure.restrict_iUnion_congr.mpr
    intro c
    exact restrict_rectangle_eq (disjoint_rectangle_eq hμ hν hbox) (cells c)
      (fun i => cut_measurable _ _) (cells_disjoint c)
  simpa only [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂μ, x ∈ S from hiμ),
    Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂ν, x ∈ S from hiν)] using hs

end RiemannResearch.Probability.DistinctTuple
