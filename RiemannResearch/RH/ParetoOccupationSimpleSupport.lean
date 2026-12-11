import RiemannResearch.RH.ParetoOccupationGlobalWindows
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.Finset.Sort

/-!
# Finite simple configurations form a measurable event

Sorting removes the permutation ambiguity of the labels. Rational
half-line evaluations distinguish finite measures, so Lusin–Souslin
applies to each sorted tuple space in a countably separated target.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RiemannResearch.RH.Pareto.OccupationLaw

theorem restrict_atoms_sorted (W : Set ℝ) {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) :
    ∃ k : ℕ, ∃ y : Fin k → ℝ, StrictMono y ∧ (atoms x).restrict W = atoms y := by
  classical
  let s := Finset.univ.image x
  let r := s.filter (fun t => t ∈ W)
  refine ⟨r.card, r.orderEmbOfFin rfl, (r.orderEmbOfFin rfl).strictMono, ?_⟩
  have hx' : atoms x = ∑ t ∈ s, Measure.dirac t := by
    unfold s atoms
    rw [Finset.sum_image hx.injOn]
  have hy : atoms (r.orderEmbOfFin rfl) = ∑ t ∈ r, Measure.dirac t := by
    calc
      _ = ∑ t ∈ Finset.univ.image (r.orderEmbOfFin rfl), Measure.dirac t := by
        unfold atoms
        rw [Finset.sum_image (r.orderEmbOfFin rfl).injective.injOn]
      _ = _ := by rw [Finset.image_orderEmbOfFin_univ]
  rw [hx', hy, ← Measure.restrictₗ_apply, map_sum]
  simp only [Measure.restrictₗ_apply, restrict_dirac, r, Finset.sum_filter]

private theorem mem_range_iff_atom {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    t ∈ range x ↔ atoms x {t} ≠ 0 := by
  classical
  rw [atoms_apply (measurableSet_singleton t)]
  simp only [ProbabilityTheory.ContinuousProjectionDPP.windowCount, Nat.cast_ne_zero,
    Finset.card_ne_zero, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_singleton_iff, mem_range]

private theorem measurableSet_sorted (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | StrictMono x} := by
  have he : {x : Fin n → ℝ | StrictMono x} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {x : Fin n → ℝ | x i < x j} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i j hij => h hij, fun h _ _ hij => h _ _ hij⟩
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

/-- The event is measurable in the full space of measures, including measures
of infinite total mass. The empty tuple represents the zero measure. -/
theorem measurableSet_finite_simple :
    MeasurableSet {m : Measure ℝ |
      ∃ n : ℕ, ∃ x : Fin n → ℝ, Function.Injective x ∧ m = atoms x} := by
  let code (m : Measure ℝ) (q : ℚ) := m (Iic (q : ℝ))
  have hc : Measurable code := measurable_pi_lambda _ fun _ =>
    Measure.measurable_coe measurableSet_Iic
  let B := ⋃ n : ℕ, (code ∘ atoms) '' {x : Fin n → ℝ | StrictMono x}
  have hB : MeasurableSet B := by
    apply MeasurableSet.iUnion
    intro n
    apply (measurableSet_sorted n).image_of_measurable_injOn (hc.comp measurable_atoms)
    intro x hx y hy he
    change StrictMono x at hx
    change StrictMono y at hy
    have hm : atoms x = atoms y := by
      apply finite_ext_rat
      · rw [atoms_apply MeasurableSet.univ]
        finiteness
      · exact fun q => congrFun he q
    classical
    let s := Finset.univ.image x
    have hs : s.card = n := by
      simp only [s, Finset.card_image_of_injective _ hx.injective,
        Finset.card_univ, Fintype.card_fin]
    have hxs (i : Fin n) : x i ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hys (i : Fin n) : y i ∈ s := by
      have hmem : y i ∈ range x := by
        rw [mem_range_iff_atom, hm, ← mem_range_iff_atom]
        exact ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    exact (Finset.orderEmbOfFin_unique hs hxs hx).trans
      (Finset.orderEmbOfFin_unique hs hys hy).symm
  have he : {m : Measure ℝ |
      ∃ n : ℕ, ∃ x : Fin n → ℝ, Function.Injective x ∧ m = atoms x} =
      {m : Measure ℝ | m univ < ⊤} ∩ code ⁻¹' B := by
    ext m
    constructor
    · rintro ⟨n, x, hx, rfl⟩
      obtain ⟨k, y, hy, he⟩ := restrict_atoms_sorted univ x hx
      rw [Measure.restrict_univ] at he
      refine ⟨?_, mem_iUnion.mpr ⟨k, y, hy, congrArg code he.symm⟩⟩
      change atoms x univ < ⊤
      rw [atoms_apply MeasurableSet.univ]
      finiteness
    · rintro ⟨hfin, hcode⟩
      change code m ∈ B at hcode
      obtain ⟨n, x, hx, he⟩ := mem_iUnion.mp hcode
      change StrictMono x at hx
      exact ⟨n, x, hx.injective, finite_ext_rat hfin (fun q => congrFun he.symm q)⟩
  rw [he]
  exact (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ)
    measurable_const).inter (hc hB)

theorem ae_finite_simple_of_support {P : Measure (Measure ℝ)} {W : Set ℝ}
    (hs : ∀ A : Set (Measure ℝ), MeasurableSet A →
      (∀ (n : ℕ) (x : Fin n → ℝ), Function.Injective x → (atoms x).restrict W ∈ A) →
        P A = 1) :
    ∀ᵐ m ∂P, ∃ k : ℕ, ∃ x : Fin k → ℝ, Function.Injective x ∧ m = atoms x := by
  let _ : IsProbabilityMeasure P := ⟨hs univ MeasurableSet.univ (fun _ _ _ => mem_univ _)⟩
  apply (mem_ae_iff_prob_eq_one measurableSet_finite_simple).mpr
  apply hs _ measurableSet_finite_simple
  intro n x hx
  obtain ⟨k, y, hy, he⟩ := restrict_atoms_sorted W x hx
  exact ⟨k, y, hy.injective, he⟩

theorem WindowLaws.ae_finite_simple {ι : Type*} {p : ℕ → ℝ}
    {hp : ∀ j, p j ∈ Icc (0 : ℝ) 1} {W : ι → Set ℝ} {P : ι → Measure (Measure ℝ)}
    (h : WindowLaws p hp W P) (i : ι) :
    ∀ᵐ m ∂P i, ∃ k : ℕ, ∃ x : Fin k → ℝ, Function.Injective x ∧ m = atoms x :=
  ae_finite_simple_of_support (h.support i)

end RiemannResearch.RH.Pareto.OccupationLaw
