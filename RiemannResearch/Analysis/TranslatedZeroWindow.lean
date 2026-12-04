/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.InghamMovingBandVoid
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Translated local windows on one unfolded scale

All configurations use the same center, uniformly distributed on [0,V].
A label at p i can affect a translated window [s+a,s+b] for starts in
[p i-b,p i-a] only. Clipping at the sampling endpoints can only reduce
this mass. The estimates retain all distinctions between occurrence labels.
See Arias de Reyna and Rodgers, *On convergence of points to limiting
processes, with an application to zeta zeros*, for the translated-process
convention (doi:10.1016/j.exmath.2024.125588).
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.TranslatedZeroWindow

variable {ι : Type*}

/-- Occurrence labels in a translated closed interval. -/
def windowLabels (p : ι → ℝ) (K : Finset ι) (a b s : ℝ) : Finset ι :=
  K.filter fun i => s ∈ Icc (p i-b) (p i-a)

/-- A center belongs to the start interval exactly when the point belongs
to the translated observation interval. -/
theorem mem_windowLabels_iff (p : ι → ℝ) (K : Finset ι) (a b s : ℝ) (i : ι) :
    i ∈ windowLabels p K a b s ↔ i ∈ K ∧ p i ∈ Icc (s+a) (s+b) := by
  simp only [windowLabels, Finset.mem_filter, Set.mem_Icc]
  constructor
  · rintro ⟨hi,hl,hr⟩
    exact ⟨hi,by linarith,by linarith⟩
  · rintro ⟨hi,hl,hr⟩
    exact ⟨hi,by linarith,by linarith⟩

/-- Number of occurrences in the translated interval, as a real number. -/
def windowCount (p : ι → ℝ) (K : Finset ι) (a b s : ℝ) : ℝ :=
  ∑ i ∈ K, (Icc (p i-b) (p i-a)).indicator (fun _ : ℝ => (1 : ℝ)) s

theorem windowCount_eq_card (p : ι → ℝ) (K : Finset ι) (a b s : ℝ) :
    windowCount p K a b s = (windowLabels p K a b s).card := by
  classical
  simp [windowCount, windowLabels, Set.indicator_apply]

/-- Normalized integral over the full sampling interval. -/
def centerMean (V : ℝ) (f : ℝ → ℝ) : ℝ := (∫ s in Icc 0 V, f s) / V

theorem measurable_windowCount (p : ι → ℝ) (K : Finset ι) (a b : ℝ) :
    Measurable (windowCount p K a b) := by
  unfold windowCount
  apply Finset.measurable_sum
  intro i hi
  exact measurable_const.indicator measurableSet_Icc

theorem windowCount_integrableOn (p : ι → ℝ) (K : Finset ι) (a b V : ℝ) :
    IntegrableOn (windowCount p K a b) (Icc 0 V) := by
  unfold windowCount IntegrableOn
  apply integrable_finsetSum
  intro i hi
  exact (integrableOn_const (by simp : volume (Icc 0 V) ≠ ⊤)).indicator measurableSet_Icc

/-- Exact clipped center mass before bounding each intersection by its width. -/
theorem translatedWindow_count_exact (p : ι → ℝ) (K : Finset ι) (a b V : ℝ) :
    centerMean V (windowCount p K a b) =
      (∑ i ∈ K, volume.real (Icc (p i-b) (p i-a) ∩ Icc 0 V)) / V := by
  unfold centerMean windowCount
  rw [integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    change (∫ s, (Icc (p i-b) (p i-a)).indicator 1 s ∂volume.restrict (Icc 0 V)) = _
    rw [integral_indicator_one measurableSet_Icc, measureReal_restrict_apply measurableSet_Icc]
  · intro i hi
    exact (integrableOn_const (by simp : volume (Icc 0 V) ≠ ⊤)).indicator measurableSet_Icc

/-- The full mean count is bounded by the number of labels times the window
length, divided by the sampling length. This includes points on the boundary. -/
theorem translatedWindow_integral_count_le (p : ι → ℝ) (K : Finset ι) {a b V : ℝ}
    (hab : a ≤ b) (hV : 0 < V) :
    centerMean V (windowCount p K a b) ≤ (K.card : ℝ) * (b-a) / V := by
  rw [translatedWindow_count_exact]
  apply div_le_div_of_nonneg_right _ hV.le
  calc
    _ ≤ ∑ _i ∈ K, (b-a) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (measureReal_mono inter_subset_left (by simp)).trans
      simp [Real.volume_real_Icc, sub_nonneg.mpr hab]
    _ = _ := by simp [nsmul_eq_mul, mul_sub]

/-- Capping the count before taking expectations needs no moment assumption. -/
theorem translatedWindow_clipped_count_le (p : ι → ℝ) (K : Finset ι) {a b V : ℝ}
    (hab : a ≤ b) (hV : 0 < V) (k : ℝ) :
    centerMean V (fun s => min (windowCount p K a b s) k) ≤ (K.card : ℝ) * (b-a) / V := by
  apply le_trans _ (translatedWindow_integral_count_le p K hab hV)
  apply div_le_div_of_nonneg_right _ hV.le
  have hc := windowCount_integrableOn p K a b V
  exact integral_mono (hc.inf (integrableOn_const (by simp))) hc (fun s => min_le_left _ _)

variable [DecidableEq ι]

private theorem disagreement_mark (p : ι → ℝ) {A B C : Finset ι}
    (hA : A ⊆ C) (hB : B ⊆ C) {a b s : ℝ}
    (hne : windowLabels p A a b s ≠ windowLabels p B a b s) :
    ∃ i ∈ (C \ A) ∪ (C \ B), s ∈ Icc (p i-b) (p i-a) := by
  classical
  by_contra! h
  apply hne
  ext i
  simp only [windowLabels, Finset.mem_filter]
  constructor
  · rintro ⟨hi,hs⟩
    refine ⟨?_,hs⟩
    by_contra hnot
    exact h i (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hA hi,hnot⟩)) hs
  · rintro ⟨hi,hs⟩
    refine ⟨?_,hs⟩
    by_contra hnot
    exact h i (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hB hi,hnot⟩)) hs

/-- Finite coupling of two retained configurations sampled at the same center. -/
theorem translatedWindow_disagreement_le (p : ι → ℝ) {A B C : Finset ι}
    (hA : A ⊆ C) (hB : B ⊆ C) {a b V : ℝ} (hab : a ≤ b) (hV : 0 < V) :
    volume.real (Icc 0 V ∩ {s | windowLabels p A a b s ≠ windowLabels p B a b s}) / V ≤
      (((C \ A).card : ℝ) + (C \ B).card) * (b-a) / V := by
  classical
  let D := (C \ A) ∪ (C \ B)
  let starts (i : ι) := Icc 0 V ∩ Icc (p i-b) (p i-a)
  have hsub : Icc 0 V ∩ {s | windowLabels p A a b s ≠ windowLabels p B a b s} ⊆
      ⋃ i ∈ D, starts i := by
    rintro s ⟨hfit,hne⟩
    obtain ⟨i,hi,hs⟩ := disagreement_mark p hA hB hne
    exact mem_iUnion₂.mpr ⟨i,hi,hfit,hs⟩
  have hfit : (⋃ i ∈ D, starts i) ⊆ Icc 0 V := by
    intro s hs
    obtain ⟨i,_,hs⟩ := mem_iUnion₂.mp hs
    exact hs.1
  have hfin := ne_top_of_le_ne_top (by simp : volume (Icc 0 V) ≠ ⊤) (measure_mono hfit)
  apply div_le_div_of_nonneg_right _ hV.le
  calc
    _ ≤ volume.real (⋃ i ∈ D, starts i) := measureReal_mono hsub hfin
    _ ≤ ∑ i ∈ D, volume.real (starts i) := measureReal_biUnion_finset_le D starts
    _ ≤ ∑ _i ∈ D, (b-a) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (measureReal_mono (inter_subset_right : starts i ⊆ Icc (p i-b) (p i-a)) (by simp)).trans
      simp [Real.volume_real_Icc, sub_nonneg.mpr hab]
    _ = (D.card : ℝ) * (b-a) := by simp [nsmul_eq_mul, mul_sub]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_union_le (C \ A) (C \ B)) (sub_nonneg.mpr hab)

/-- A pair of [0,1]-valued local observables that agree whenever the retained
labels agree obeys the same finite deletion bound. -/
theorem translatedWindow_centerMean_sub_le (p : ι → ℝ) {A B C : Finset ι}
    (hA : A ⊆ C) (hB : B ⊆ C) {a b V : ℝ} (hab : a ≤ b) (hV : 0 < V)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 V)) (hg : IntegrableOn g (Icc 0 V))
    (hfval : ∀ s, f s ∈ Icc (0:ℝ) 1) (hgval : ∀ s, g s ∈ Icc (0:ℝ) 1)
    (hsame : ∀ s, windowLabels p A a b s = windowLabels p B a b s → f s = g s) :
    |centerMean V f - centerMean V g| ≤ (((C \ A).card : ℝ) + (C \ B).card) * (b-a) / V := by
  classical
  let D := (C \ A) ∪ (C \ B)
  have hp (s : ℝ) : |f s-g s| ≤ windowCount p D a b s := by
    rw [windowCount_eq_card]
    by_cases h : windowLabels p A a b s = windowLabels p B a b s
    · simp [hsame s h]
    · obtain ⟨i,hi,hs⟩ := disagreement_mark p hA hB h
      have hn : 1 ≤ (windowLabels p D a b s).card :=
        Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hs⟩⟩
      apply le_trans _ (by exact_mod_cast hn : (1 : ℝ) ≤ (windowLabels p D a b s).card)
      obtain ⟨h0,h1⟩ := hfval s
      obtain ⟨k0,k1⟩ := hgval s
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hc := windowCount_integrableOn p D a b V
  have hbounds : |centerMean V f-centerMean V g| ≤ centerMean V (windowCount p D a b) := by
    unfold centerMean
    rw [← sub_div, ← integral_sub hf hg, abs_div, abs_of_pos hV]
    apply div_le_div_of_nonneg_right _ hV.le
    apply abs_le.mpr
    constructor
    · have h := integral_mono (hf.sub hg).neg hc (fun s => (neg_le_abs (f s-g s)).trans (hp s))
      simp only [Pi.neg_apply, Pi.sub_apply, integral_neg] at h
      linarith
    · exact integral_mono (hf.sub hg) hc (fun s => (le_abs_self (f s-g s)).trans (hp s))
  apply hbounds.trans ((translatedWindow_integral_count_le p D hab hV).trans ?_)
  apply div_le_div_of_nonneg_right _ hV.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_union_le (C \ A) (C \ B)) (sub_nonneg.mpr hab)

/--
info: 'RiemannResearch.Analysis.TranslatedZeroWindow.translatedWindow_count_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms translatedWindow_count_exact

/--
info: 'RiemannResearch.Analysis.TranslatedZeroWindow.translatedWindow_integral_count_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms translatedWindow_integral_count_le

/--
info: 'RiemannResearch.Analysis.TranslatedZeroWindow.translatedWindow_clipped_count_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms translatedWindow_clipped_count_le

/--
info: 'RiemannResearch.Analysis.TranslatedZeroWindow.translatedWindow_disagreement_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms translatedWindow_disagreement_le

/--
info: 'RiemannResearch.Analysis.TranslatedZeroWindow.translatedWindow_centerMean_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms translatedWindow_centerMean_sub_le

end RiemannResearch.Analysis.TranslatedZeroWindow
