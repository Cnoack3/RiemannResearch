import RiemannResearch.Probability.DeterminantalDiagonal
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset

/-!
# Bernoulli selection on the discrete space of finite subsets

The countable Boolean law is the project's diagonal DPP. Total variation below
uses the event convention (half the variation norm on probability measures).
The countable mixture admits atoms of occupation zero and one.

Source: HKPV, Probability Surveys 3 (2006), Theorem 7, for mode selection.
The measurable selection and event comparison below implement the coupling
specified in the accompanying note.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators

namespace RiemannResearch.Probability.FiniteSelection
open RiemannResearch.Probability.DPP

abbrev Bits := ℕ → Bool

def support (x : Bits) : Set ℕ := {j | x j = true}
def code (s : Finset ℕ) (j : ℕ) : Bool := decide (j ∈ s)

@[simp] theorem support_code (s : Finset ℕ) : support (code s) = (s : Set ℕ) := by
  ext j
  simp [support, code]

theorem finiteEvent_measurable : MeasurableSet {x : Bits | (support x).Finite} := by
  have he : {x : Bits | (support x).Finite} = ⋃ s : Finset ℕ, {code s} := by
    ext x
    constructor
    · intro hx
      change (support x).Finite at hx
      refine Set.mem_iUnion.mpr ⟨hx.toFinset, ?_⟩
      change x = code hx.toFinset
      funext j
      cases hj : x j <;> simp [code, Set.Finite.mem_toFinset, support, hj]
    · intro hx
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
      change x = code s at hs
      subst x
      simp
  rw [he]
  exact MeasurableSet.iUnion fun s => measurableSet_singleton (code s)

open Classical in
def selected (x : Bits) : Finset ℕ :=
  if h : (support x).Finite then h.toFinset else ∅

theorem mem_selected (x : Bits) (j : ℕ) :
    j ∈ selected x ↔ (support x).Finite ∧ x j = true := by
  by_cases h : (support x).Finite
  · rw [selected, dif_pos h, Set.Finite.mem_toFinset]
    exact ⟨fun hj => ⟨h, hj⟩, fun hj => hj.2⟩
  · rw [selected, dif_neg h]
    simp [h]

theorem measurable_selected : Measurable selected := by
  apply measurable_finset_iff.mpr
  intro j
  apply measurableSet_setOfPred.mp
  have hj := (measurableSet_singleton true).preimage
    (measurable_pi_apply j : Measurable fun x : Bits => x j)
  convert finiteEvent_measurable.inter hj using 1
  ext x
  simp [mem_selected]

def prefixSelection (N : ℕ) (x : Bits) : Finset ℕ := (Finset.range N).filter fun j => x j = true

theorem measurable_prefix (N : ℕ) : Measurable (prefixSelection N) := by
  apply measurable_finset_iff.mpr
  intro j
  apply measurableSet_setOfPred.mp
  by_cases hj : j < N
  · convert (measurableSet_singleton true).preimage
      (measurable_pi_apply j : Measurable fun x : Bits => x j) using 1
    ext x
    simp [prefixSelection, hj]
  · simp [prefixSelection, hj]

def tailHit (N : ℕ) : Set Bits := ⋃ k : ℕ, {x | x (k + N) = true}

theorem measurable_tailHit (N : ℕ) : MeasurableSet (tailHit N) :=
  MeasurableSet.iUnion fun k =>
    (measurableSet_singleton true).preimage (measurable_pi_apply (k + N))

theorem selected_eq_prefix {x : Bits} {N : ℕ} (hx : x ∉ tailHit N) :
    selected x = prefixSelection N x := by
  have hsub : support x ⊆ (Finset.range N : Set ℕ) := by
    intro j hj
    apply Finset.mem_range.mpr
    by_contra! h
    apply hx
    refine Set.mem_iUnion.mpr ⟨j - N, ?_⟩
    simpa [Nat.sub_add_cancel h] using (show x j = true from hj)
  have hf := (Finset.range N).finite_toSet.subset hsub
  ext j
  simp only [mem_selected, hf, true_and, prefixSelection, Finset.mem_filter]
  exact ⟨fun h => ⟨hsub h, h⟩, And.right⟩

structure Schedule where
  weight : ℕ → ℝ
  bounds : ∀ j, weight j ∈ Set.Icc (0 : ℝ) 1
  summable : Summable weight

def modes (b : Schedule) : Measure (Finset ℕ) :=
  (diagonalLaw b.weight b.bounds).map selected

instance modes_probability (b : Schedule) : IsProbabilityMeasure (modes b) :=
  Measure.isProbabilityMeasure_map measurable_selected.aemeasurable

theorem inclusion (b : Schedule) (s : Finset ℕ) :
    (modes b).real {J | s ⊆ J} = ∏ j ∈ s, b.weight j := by
  have hm : MeasurableSet {J : Finset ℕ | s ⊆ J} := (Set.to_countable _).measurableSet
  rw [modes, map_measureReal_apply measurable_selected hm]
  let e : s ↪ ℕ := Function.Embedding.subtype _
  calc
    _ = (diagonalLaw b.weight b.bounds).real {x | ∀ i : s, x (e i) = true} := by
      apply measureReal_congr
      filter_upwards [diagonalLaw_finite_ae b.weight b.bounds b.summable] with x hx
      apply propext
      change (s ⊆ selected x) ↔ ∀ i : s, x i.val = true
      constructor
      · intro h i
        exact ((mem_selected x i).mp (h i.property)).2
      · intro h i hi
        exact (mem_selected x i).mpr ⟨hx, h ⟨i, hi⟩⟩
    _ = _ := by
      simpa [e, Finset.prod_coe_sort, Finset.prod_attach] using
        (diagonalLaw_configuration b.weight b.bounds e (Finset.univ : Finset s))

theorem atom_le (b : Schedule) (s : Finset ℕ) :
    (modes b).real {s} ≤ ∏ j ∈ s, b.weight j := by
  rw [← inclusion]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro t ht
  have : t = s := ht
  subst t
  exact fun _ h => h

/-- Integrate every subminor of the selected set by its inclusion probability.
All coefficients are nonnegative and may be infinite. -/
theorem lintegral_subsets (b : Schedule) (a : Finset ℕ → ℝ≥0∞) :
    (∫⁻ J, ∑ s ∈ J.powerset, a s ∂modes b) =
      ∑' s, a s * ENNReal.ofReal (∏ j ∈ s, b.weight j) := by
  classical
  let f (s J : Finset ℕ) := ({t : Finset ℕ | s ⊆ t}).indicator (fun _ => a s) J
  have he (J : Finset ℕ) : (∑ s ∈ J.powerset, a s) = ∑' s, f s J := by
    rw [tsum_eq_sum (s := J.powerset)]
    · exact Finset.sum_congr rfl fun s hs => by
        simp [f, Finset.mem_powerset.mp hs]
    · intro s hs
      have hn : ¬s ⊆ J := fun h => hs (Finset.mem_powerset.mpr h)
      simp [f, hn]
  simp_rw [he]
  rw [lintegral_tsum (fun s => (measurable_of_countable (f s)).aemeasurable)]
  apply tsum_congr
  intro s
  have hm : MeasurableSet {t : Finset ℕ | s ⊆ t} := (Set.to_countable _).measurableSet
  rw [← inclusion, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp [f, lintegral_indicator hm]

/-- A countable product estimate for the absolute convergence of the complex PGF. -/
theorem summable_products (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) (hs : Summable g) :
    Summable (fun s : Finset ℕ => ∏ j ∈ s, g j) := by
  apply summable_of_sum_le (fun s => Finset.prod_nonneg fun j _ => hg j)
    (c := Real.exp (∑' j, g j))
  intro T
  let U := T.biUnion id
  have hT : T ⊆ U.powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr fun j hj => Finset.mem_biUnion.mpr ⟨s, hs, hj⟩
  calc
    _ ≤ ∑ s ∈ U.powerset, ∏ j ∈ s, g j :=
      Finset.sum_le_sum_of_subset_of_nonneg hT fun s _ _ => Finset.prod_nonneg fun j _ => hg j
    _ = ∏ j ∈ U, (1 + g j) := (Finset.prod_one_add U).symm
    _ ≤ ∏ j ∈ U, Real.exp (g j) := by
      apply Finset.prod_le_prod
      · intro j _; exact add_nonneg zero_le_one (hg j)
      · intro j _; simpa [add_comm] using Real.add_one_le_exp (g j)
    _ = Real.exp (∑ j ∈ U, g j) := by rw [Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (hs.sum_le_tsum U (fun j _ => hg j))

theorem summable_rank_majorant (b : Schedule) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun J : Finset ℕ => (modes b).real {J} * r ^ J.card) := by
  apply Summable.of_nonneg_of_le
    (fun J => mul_nonneg measureReal_nonneg (pow_nonneg hr _))
    (f := fun s : Finset ℕ => ∏ j ∈ s, b.weight j * r)
  · intro J
    simpa [Finset.prod_mul_distrib] using
      mul_le_mul_of_nonneg_right (atom_le b J) (pow_nonneg hr J.card)
  · exact summable_products _ (fun j => mul_nonneg (b.bounds j).1 hr)
      (b.summable.mul_right r)

theorem rank_integrable (b : Schedule) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun s : Finset ℕ => r ^ s.card) (modes b) := by
  have hi : Integrable (fun s : Finset ℕ => r ^ s.card)
      (Measure.sum fun s : Finset ℕ => modes b {s} • Measure.dirac s) := by
    apply integrable_sum_dirac (fun _ => measure_ne_top _ _)
    simpa only [Real.norm_eq_abs, abs_pow, abs_of_nonneg hr, Measure.real] using
      summable_rank_majorant b hr
  simpa only [Measure.sum_smul_dirac] using hi

theorem integral_subsets (b : Schedule) (a : Finset ℕ → ℂ)
    (ha : Summable (fun s : Finset ℕ => (∏ j ∈ s, b.weight j) * ‖a s‖)) :
    (∫ J, ∑ s ∈ J.powerset, a s ∂modes b) =
      ∑' s : Finset ℕ, (∏ j ∈ s, b.weight j) • a s := by
  classical
  let f (s : Finset ℕ) := ({J : Finset ℕ | s ⊆ J}).indicator (fun _ => a s)
  have hm (s : Finset ℕ) : MeasurableSet {J : Finset ℕ | s ⊆ J} :=
    (Set.to_countable _).measurableSet
  have hi (s : Finset ℕ) : Integrable (f s) (modes b) := (integrable_const _).indicator (hm s)
  have hn (s : Finset ℕ) :
      (∫ J, ‖f s J‖ ∂modes b) = (∏ j ∈ s, b.weight j) * ‖a s‖ := by
    have he : (fun J => ‖f s J‖) =
        ({J : Finset ℕ | s ⊆ J}).indicator (fun _ => ‖a s‖) := by
      funext J
      by_cases h : s ⊆ J <;> simp [f, h]
    rw [he, integral_indicator_const _ (hm s), inclusion, smul_eq_mul]
  have hs : Summable (fun s => ∫ J, ‖f s J‖ ∂modes b) := by simpa only [hn] using ha
  have he (J : Finset ℕ) : (∑ s ∈ J.powerset, a s) = ∑' s, f s J := by
    rw [tsum_eq_sum (s := J.powerset)]
    · exact Finset.sum_congr rfl fun s hs => by simp [f, Finset.mem_powerset.mp hs]
    · intro s hs
      have hx : ¬s ⊆ J := fun h => hs (Finset.mem_powerset.mpr h)
      simp [f, hx]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  apply tsum_congr
  intro s
  simpa [f, inclusion] using integral_indicator_const (μ := modes b) (a s) (hm s)

variable {Y : Type*} [MeasurableSpace Y]

def mix (m : Measure (Finset ℕ)) (Q : Finset ℕ → Measure Y) : Measure Y := m.bind Q

theorem mix_eq_sum (m : Measure (Finset ℕ)) (Q : Finset ℕ → Measure Y) :
    mix m Q = Measure.sum (fun s : Finset ℕ => m {s} • Q s) := by
  ext A hA
  rw [mix, Measure.bind_apply hA (measurable_of_countable Q).aemeasurable,
    lintegral_countable', Measure.sum_apply _ hA]
  apply tsum_congr
  intro s
  simp [Measure.smul_apply, mul_comm]

theorem mix_probability (m : Measure (Finset ℕ)) [IsProbabilityMeasure m]
    (Q : Finset ℕ → Measure Y) [∀ s, IsProbabilityMeasure (Q s)] :
    IsProbabilityMeasure (mix m Q) := by
  constructor
  simp [mix, Measure.bind_apply MeasurableSet.univ (measurable_of_countable Q).aemeasurable]

theorem mix_map_apply (m : Measure Bits) (a : Bits → Finset ℕ) (ha : Measurable a)
    (Q : Finset ℕ → Measure Y) {A : Set Y} (hA : MeasurableSet A) :
    mix (m.map a) Q A = ∫⁻ ω, Q (a ω) A ∂m := by
  rw [mix, Measure.bind_apply hA (measurable_of_countable Q).aemeasurable,
    lintegral_map (measurable_of_countable (fun J => Q J A)) ha]

def eventTV (P Q : Measure Y) : ℝ≥0∞ :=
  ⨆ A : {A : Set Y // MeasurableSet A}, max (P A.val - Q A.val) (Q A.val - P A.val)

private theorem mix_le_add_exception (m : Measure Bits)
    (a d : Bits → Finset ℕ) (ha : Measurable a) (hd : Measurable d)
    (Q : Finset ℕ → Measure Y) [∀ s, IsProbabilityMeasure (Q s)]
    {E : Set Bits} (hE : MeasurableSet E) (heq : ∀ ω ∉ E, a ω = d ω)
    {A : Set Y} (hA : MeasurableSet A) :
    mix (m.map a) Q A ≤ mix (m.map d) Q A + m E := by
  rw [mix_map_apply m a ha Q hA, mix_map_apply m d hd Q hA,
    ← lintegral_indicator_one (μ := m) hE,
    ← lintegral_add_right _ (measurable_one.indicator hE)]
  apply lintegral_mono
  intro ω
  by_cases h : ω ∈ E
  · have hu : Q (a ω) A ≤ 1 := prob_le_one
    have hsum : (1 : ℝ≥0∞) ≤ Q (d ω) A + 1 := le_add_self
    simpa [h] using hu.trans hsum
  · simp [h, heq ω h]

theorem mix_tv_le_tailHit (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (Q : Finset ℕ → Measure Y) [∀ s, IsProbabilityMeasure (Q s)] (N : ℕ) :
    eventTV (mix ((diagonalLaw p hp).map selected) Q)
      (mix ((diagonalLaw p hp).map (prefixSelection N)) Q) ≤ diagonalLaw p hp (tailHit N) := by
  apply iSup_le
  intro A
  apply max_le
  · apply tsub_le_iff_right.mpr
    simpa [add_comm] using mix_le_add_exception (diagonalLaw p hp) selected (prefixSelection N)
      measurable_selected (measurable_prefix N) Q (measurable_tailHit N)
      (fun _ h => selected_eq_prefix h) A.property
  · apply tsub_le_iff_right.mpr
    simpa [add_comm] using mix_le_add_exception (diagonalLaw p hp) (prefixSelection N) selected
      (measurable_prefix N) measurable_selected Q (measurable_tailHit N)
      (fun _ h => (selected_eq_prefix h).symm) A.property

theorem tailHit_le (b : Schedule) (N : ℕ) :
    diagonalLaw b.weight b.bounds (tailHit N) ≤ ENNReal.ofReal (∑' k, b.weight (k + N)) := by
  have hone (j : ℕ) :
      diagonalLaw b.weight b.bounds {x | x j = true} = ENNReal.ofReal (b.weight j) := by
    have ho := (diagonalLaw_isDPP b.weight b.bounds).occupation j
    simp only [Set.mem_ofPred_eq, diagonalKernel_self] at ho
    rw [← ho, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => (b.bounds (k + N)).1)
    ((summable_nat_add_iff N).mpr b.summable)]
  exact (measure_iUnion_le _).trans (le_of_eq (tsum_congr fun k => hone (k + N)))

end RiemannResearch.Probability.FiniteSelection
