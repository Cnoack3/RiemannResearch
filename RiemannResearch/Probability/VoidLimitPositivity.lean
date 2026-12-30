import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Positivity from a generating family of events

A pointwise limit on a generating intersection-stable family is sufficient
when the proposed limit is already the difference of two finite measures.
We first take Boolean combinations, then approximate for the sum measure.
-/
open Set MeasureTheory Filter
open scoped ENNReal Topology symmDiff
namespace RiemannResearch.Probability

variable {X : Type*} [m : MeasurableSpace X]

theorem le_of_limit_on_generator (H G : Measure X) [IsFiniteMeasure H] [IsFiniteMeasure G]
    (Q : ℕ → Measure X) [∀ n, IsFiniteMeasure (Q n)] (C : Set (Set X))
    (gen : m = MeasurableSpace.generateFrom C) (hu : univ ∈ C)
    (hi : ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C)
    (h : ∀ A ∈ C, Tendsto (fun n => (Q n).real A) atTop (𝓝 (H.real A - G.real A))) :
    G ≤ H := by
  let L (A : Set X) := Tendsto (fun n => (Q n).real A) atTop (𝓝 (H.real A - G.real A))
  let D (A : Set X) := MeasurableSet A ∧ ∀ B ∈ C, L (A ∩ B)
  have meas (A) (ha : A ∈ C) : MeasurableSet A := by
    rw [gen]
    exact MeasurableSpace.measurableSet_generateFrom ha
  have du : D univ := ⟨MeasurableSet.univ,fun B hb => by rw [univ_inter]; exact h B hb⟩
  have sd {A B : Set X} (ha : D A) (hb : D B) (hs : B ⊆ A) : D (A \ B) := by
    refine ⟨ha.1.diff hb.1,fun E he => ?_⟩
    have heq : (A \ B) ∩ E = (A ∩ E) \ (B ∩ E) := by ext; simp; tauto
    have sub : B ∩ E ⊆ A ∩ E := fun _ hx => ⟨hs hx.1,hx.2⟩
    have mb := hb.1.inter (meas E he)
    unfold L
    rw [heq]
    have eq (M : Measure X) [IsFiniteMeasure M] : M.real ((A ∩ E) \ (B ∩ E)) =
        M.real (A ∩ E) - M.real (B ∩ E) := measureReal_sdiff sub mb
    simp_rw [eq]
    convert ((ha.2 E he).sub (hb.2 E he)) using 2
    ring
  have un {A B : Set X} (ha : D A) (hb : D B) (hc : D (A ∩ B)) : D (A ∪ B) := by
    refine ⟨ha.1.union hb.1,fun E he => ?_⟩
    have heq : (A ∩ B) ∩ E = (A ∩ E) ∩ (B ∩ E) := by ext; simp; tauto
    have lc := hc.2 E he
    rw [heq] at lc
    have eq (M : Measure X) [IsFiniteMeasure M] :
        M.real ((A ∪ B) ∩ E) = M.real (A ∩ E) + M.real (B ∩ E) -
          M.real ((A ∩ E) ∩ (B ∩ E)) := by
      rw [union_inter_distrib_right]
      exact eq_sub_iff_add_eq.mpr (measureReal_union_add_inter (hb.1.inter (meas E he)))
    unfold L at lc ⊢
    simp_rw [eq]
    convert (((ha.2 E he).add (hb.2 E he)).sub lc) using 2
    ring
  have preserve (A : Set X) (ha : A ∈ generateSetAlgebra C) : ∀ B, D B → D (B ∩ A) := by
    change generateSetAlgebra C A at ha
    induction ha with
    | base A ha =>
      intro B hb
      refine ⟨hb.1.inter (meas A ha),fun E he => ?_⟩
      rw [inter_assoc]
      exact hb.2 _ (hi A ha E he)
    | empty =>
      intro B hb
      simp only [inter_empty]
      exact ⟨MeasurableSet.empty,fun E _ => by simp [L]⟩
    | compl A _ ih =>
      intro B hb
      rw [show B ∩ Aᶜ = B \ (B ∩ A) by ext; simp]
      exact sd hb (ih B hb) inter_subset_left
    | union A T _ _ ia it =>
      intro B hb
      rw [inter_union_distrib_left]
      apply un (ia B hb) (it B hb)
      rw [show (B ∩ A) ∩ (B ∩ T) = (B ∩ A) ∩ T by ext; simp; tauto]
      exact it _ (ia B hb)
  have pos (A : Set X) (ha : A ∈ generateSetAlgebra C) : G.real A ≤ H.real A := by
    have hl := (preserve A ha univ du).2 univ hu
    rw [univ_inter,inter_univ] at hl
    exact sub_nonneg.mp (ge_of_tendsto' hl fun _ => measureReal_nonneg)
  have dense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (G + H)
    (isSetAlgebra_generateSetAlgebra (𝒜 := C)) (by rwa [generateFrom_generateSetAlgebra_eq])
  apply Measure.le_iff.2
  intro A ha
  apply (ENNReal.toReal_le_toReal (measure_ne_top G A) (measure_ne_top H A)).mp
  change G.real A ≤ H.real A
  by_contra! hbad
  obtain ⟨B,hb,hclose⟩ := dense.approx A ha (measure_ne_top _ _) _ (sub_pos.mpr hbad)
  have hm : G.real (A ∆ B) + H.real (A ∆ B) < G.real A - H.real A := by
    have hc := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hclose
    rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_ofReal (sub_pos.mpr hbad).le] at hc
    exact hc
  have hg : G.real A - G.real B ≤ G.real (A ∆ B) :=
    (le_measureReal_sdiff (measure_ne_top _ _)).trans
      (measureReal_mono (show A \ B ⊆ A ∆ B from subset_union_left))
  have hh : H.real B - H.real A ≤ H.real (A ∆ B) :=
    (le_measureReal_sdiff (measure_ne_top _ _)).trans
      (measureReal_mono (show B \ A ⊆ A ∆ B from subset_union_right))
  linarith [pos B hb]

end RiemannResearch.Probability
