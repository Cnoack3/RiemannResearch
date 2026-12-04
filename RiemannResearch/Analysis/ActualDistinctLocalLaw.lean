/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualDistinctWindowDensity
import RiemannResearch.Analysis.TranslatedZeroWindow

/-!
# Local count laws for retained distinct heights and critical-line occurrences

Sample the center uniformly from the full unfolded interval [0,V(T)], clipping
all test windows at its endpoints by integration. The support may retain any
subset of the actual positive-height zeta-zero occurrence labels. A bounded
continuous unit-count law with limiting first moment one forces density one.
Its local joint count probabilities and bounded local count observables then
agree in the limit with those of the critical-line occurrence process.

See Arias de Reyna and Rodgers, *On convergence of points to limiting
processes, with an application to zeta zeros*, doi:10.1016/j.exmath.2024.125588.
-/

noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualDistinctWindowDensity
open ActualZeroOrdinate ActualZeroCollisionCertificate TranslatedZeroWindow

/-- Unfolded position of an occurrence. Counts keep their occurrence label. -/
def position (u : ℝ → ℝ) (T : ℝ) (c : Copies T) : ℝ := u (copyOrdinate T c)

/-- Forgetting the chosen labels gives exactly the ordinary finite count on the
set of retained ordinates, at every sampling center and window. -/
theorem windowCount_representatives_eq_distinct (u : ℝ → ℝ) (T : ℝ) (s : Finset (Copies T))
    (a b z : ℝ) :
    windowCount (position u T) (representatives T s) a b z =
      windowCount u (s.image (copyOrdinate T)) a b z := by
  classical
  unfold representatives windowCount
  rw [Finset.sum_image]
  · simp only [position, ordinate_representative]
    exact Finset.sum_coe_sort (s.image (copyOrdinate T)) (fun y =>
      (Icc (u y - b) (u y - a)).indicator (fun _ : ℝ => (1 : ℝ)) z)
  · intro x _ y _ h
    exact Subtype.ext ((ordinate_representative T s x).symm.trans
      ((congrArg (copyOrdinate T) h).trans (ordinate_representative T s y)))

/-- The unit-count convergence assumption is weak convergence tested against
bounded continuous real functions. Its limit is the law of a nonnegative
integer count. -/
def DistinctUnitCountConverges (s : (T : ℝ) → Finset (Copies T)) (u V : ℝ → ℝ)
    (μ : Measure ℕ) : Prop :=
  ∀ φ : ℝ → ℝ, Continuous φ → (∃ K : ℝ, ∀ x, |φ x| ≤ K) →
    Tendsto (fun T => centerMean (V T) (fun z =>
      φ (windowCount (position u T) (representatives T (s T)) 0 1 z)))
      atTop (𝓝 (∫ n : ℕ, φ (n : ℝ) ∂μ))

theorem density_of_distinct_unit_count_law
    (s : (T : ℝ) → Finset (Copies T)) (u V : ℝ → ℝ) (μ : Measure ℕ)
    (hV : ∀ᶠ T : ℝ in atTop, 0 < V T)
    (hn : Tendsto (fun T => (Ncount 0 T : ℝ) / V T) atTop (𝓝 1))
    (hweak : DistinctUnitCountConverges s u V μ)
    (hmean : (∫ n : ℕ, (n : ℝ) ∂μ) = 1) : DensityLimits s V := by
  let clip (k : ℕ) (T : ℝ) := centerMean (V T) (fun z =>
    min (windowCount (position u T) (representatives T (s T)) 0 1 z) (k : ℝ))
  refine density_of_clipped_lower_bounds s V hV hn clip
    (fun k => ∫ n : ℕ, min (n : ℝ) (k : ℝ) ∂μ) ?_ (clipped_unit_moment_tendsto μ hmean) ?_
  · intro k
    let φ (x : ℝ) := min (max 0 x) (k : ℝ)
    have cont : Continuous φ := by dsimp [φ]; fun_prop
    have bounded : ∀ x, |φ x| ≤ (k : ℝ) := by
      intro x
      rw [abs_of_nonneg (le_min (le_max_left 0 x) (Nat.cast_nonneg k))]
      exact min_le_right _ _
    have h := hweak φ cont ⟨k,bounded⟩
    have hc (T z : ℝ) : 0 ≤ windowCount (position u T) (representatives T (s T)) 0 1 z := by
      rw [windowCount_eq_card]
      positivity
    simpa only [φ, clip, max_eq_right (hc _ _), max_eq_right (Nat.cast_nonneg _)] using h
  · intro k
    filter_upwards [hV] with T hv
    simpa only [clip, sub_zero, mul_one] using translatedWindow_clipped_count_le
      (position u T) (representatives T (s T)) (by norm_num : (0 : ℝ) ≤ 1) hv (k : ℝ)

/-- A convergent order-one coefficient on the unit window already supplies
the density input for sparse deletion, independently of higher count laws. -/
theorem density_of_distinct_unit_mean_with_unfolding
    (s : (T : ℝ) → Finset (Copies T)) (u : ℝ → ℝ → ℝ) (V : ℝ → ℝ)
    (hV : ∀ᶠ T : ℝ in atTop, 0 < V T)
    (hn : Tendsto (fun T => (Ncount 0 T : ℝ) / V T) atTop (𝓝 1))
    (hu : Tendsto (fun T => centerMean (V T)
      (windowCount (position (u T) T) (representatives T (s T)) 0 1)) atTop (𝓝 1)) :
    DensityLimits s V := by
  apply density_of_clipped_lower_bounds s V hV hn
    (fun _ T => centerMean (V T) (windowCount (position (u T) T) (representatives T (s T)) 0 1))
    (fun _ => 1) (fun _ => hu) tendsto_const_nhds
  intro _
  filter_upwards [hV] with T hv
  simpa only [sub_zero, mul_one] using translatedWindow_integral_count_le
    (position (u T) T) (representatives T (s T)) (by norm_num : (0 : ℝ) ≤ 1) hv

/-- Specialization to one unfolding map for all observation heights. -/
theorem density_of_distinct_unit_mean
    (s : (T : ℝ) → Finset (Copies T)) (u V : ℝ → ℝ)
    (hV : ∀ᶠ T : ℝ in atTop, 0 < V T)
    (hn : Tendsto (fun T => (Ncount 0 T : ℝ) / V T) atTop (𝓝 1))
    (hu : Tendsto (fun T => centerMean (V T)
      (windowCount (position u T) (representatives T (s T)) 0 1)) atTop (𝓝 1)) :
    DensityLimits s V :=
  density_of_distinct_unit_mean_with_unfolding s (fun _ => u) V hV hn hu

/-- Mean of a bounded test of a vector of local counts, with a shared random
center for every component. Endpoints may coincide or overlap. -/
def boxMean {m : ℕ} (u : ℝ → ℝ) (T V : ℝ) (K : Finset (Copies T))
    (a b : Fin m → ℝ) (test : (Fin m → ℝ) → ℝ) : ℝ :=
  centerMean V (fun z => test (fun i => windowCount (position u T) K (a i) (b i) z))

private theorem subwindow_labels {ι : Type*} (p : ι → ℝ) (A B : Finset ι)
    {l a b r z : ℝ} (hla : l ≤ a) (hbr : b ≤ r)
    (h : windowLabels p A l r z = windowLabels p B l r z) :
    windowLabels p A a b z = windowLabels p B a b z := by
  classical
  have reduce (K : Finset ι) : windowLabels p K a b z =
      (windowLabels p K l r z).filter (fun i => z ∈ Icc (p i-b) (p i-a)) := by
    ext i
    simp only [windowLabels, Finset.mem_filter, Set.mem_Icc]
    constructor
    · rintro ⟨hi,h1,h2⟩
      exact ⟨⟨hi,by linarith,by linarith⟩,h1,h2⟩
    · rintro ⟨⟨hi,_⟩,h1,h2⟩
      exact ⟨hi,h1,h2⟩
  rw [reduce A, reduce B, h]

private theorem box_test_integrable {m : ℕ} (u : ℝ → ℝ) (T V : ℝ)
    (K : Finset (Copies T)) (a b : Fin m → ℝ) (test : (Fin m → ℝ) → ℝ)
    (hmeas : Measurable test) (hrange : ∀ x, test x ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun z => test (fun i => windowCount (position u T) K (a i) (b i) z))
      (Icc 0 V) := by
  have hm : Measurable (fun z => test (fun i => windowCount (position u T) K (a i) (b i) z)) :=
    hmeas.comp (measurable_pi_iff.mpr (fun i => measurable_windowCount _ _ _ _))
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 V) := integrableOn_const (by simp)
  apply hc.mono' hm.aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  have h := hrange (fun i => windowCount (position u T) K (a i) (b i) z)
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

open scoped Classical in
/-- Difference of the bounded count-vector means at one height. The only
loss comes from labels omitted by one of the two configurations. -/
theorem boxMean_sub_le {m : ℕ} (u : ℝ → ℝ) (T : ℝ) {V : ℝ} (hV : 0 < V)
    (A B : Finset (Copies T)) (a b : Fin m → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (hla : ∀ i, l ≤ a i) (hbr : ∀ i, b i ≤ r) (test : (Fin m → ℝ) → ℝ)
    (hmeas : Measurable test) (hrange : ∀ x, test x ∈ Icc (0 : ℝ) 1) :
    |boxMean u T V A a b test - boxMean u T V B a b test| ≤
      ((((Finset.univ \ A).card : ℝ) + (Finset.univ \ B).card) / V) * (r-l) := by
  have h := translatedWindow_centerMean_sub_le (position u T)
    (Finset.subset_univ A) (Finset.subset_univ B) hlr hV
    (box_test_integrable u T V A a b test hmeas hrange)
    (box_test_integrable u T V B a b test hmeas hrange)
    (fun _ => hrange _) (fun _ => hrange _) (fun z hz => by
      apply congrArg test
      funext i
      rw [windowCount_eq_card, windowCount_eq_card, subwindow_labels _ A B (hla i) (hbr i) hz])
  simpa only [boxMean, div_mul_eq_mul_div] using h

/-- Every bounded Borel test of a fixed finite vector of translated closed
interval counts has the same limiting expectation on critical-line occurrences
as on the retained distinct-height process. -/
theorem critical_boxMean_tendsto_with_unfolding {m : ℕ}
    (s : (T : ℝ) → Finset (Copies T)) (u : ℝ → ℝ → ℝ) (V : ℝ → ℝ)
    (hV : ∀ᶠ T : ℝ in atTop, 0 < V T)
    (hn : Tendsto (fun T => (Ncount 0 T : ℝ) / V T) atTop (𝓝 1))
    (hd : DensityLimits s V) (a b : Fin m → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (hla : ∀ i, l ≤ a i) (hbr : ∀ i, b i ≤ r) (test : (Fin m → ℝ) → ℝ)
    (hmeas : Measurable test) (hrange : ∀ x, test x ∈ Icc (0 : ℝ) 1)
    {y : ℝ} (hy : Tendsto (fun T => boxMean (u T) T (V T) (representatives T (s T)) a b test)
      atTop (𝓝 y)) :
    Tendsto (fun T => boxMean (u T) T (V T) (lineLabels T) a b test) atTop (𝓝 y) := by
  classical
  have deleted (A : (T : ℝ) → Finset (Copies T))
      (hA : Tendsto (fun T => ((A T).card : ℝ) / V T) atTop (𝓝 1)) :
      Tendsto (fun T => ((Finset.univ \ A T).card : ℝ) / V T) atTop (𝓝 0) := by
    have h := hn.sub hA
    rw [sub_self] at h
    apply h.congr' (Filter.Eventually.of_forall fun T => ?_)
    rw [← sub_div]
    congr 1
    have ht := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A T))
    rw [Finset.card_univ, card_copies] at ht
    have hc : ((Finset.univ \ A T).card : ℝ) + (A T).card = Ncount 0 T := by exact_mod_cast ht
    linarith
  have hline := deleted lineLabels (by simpa only [lineLabels_card] using hd.linePerLength)
  have hrep := deleted (fun T => representatives T (s T)) hd.representatives
  have hb := (hline.add hrep).mul_const (r-l)
  simp only [add_zero, zero_mul] at hb
  have he := hV.mono fun T hv => boxMean_sub_le (u T) T hv (lineLabels T) (representatives T (s T))
    a b hlr hla hbr test hmeas hrange
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hy.sub hb) (by simpa using hy.add hb)
  · filter_upwards [he] with T ht
    have hh := (abs_le.mp ht).1
    simp only [← add_div]
    linarith
  · filter_upwards [he] with T ht
    have hh := (abs_le.mp ht).2
    simp only [← add_div]
    linarith

/-- Specialization to one unfolding map for all observation heights. -/
theorem critical_boxMean_tendsto {m : ℕ}
    (s : (T : ℝ) → Finset (Copies T)) (u V : ℝ → ℝ)
    (hV : ∀ᶠ T : ℝ in atTop, 0 < V T)
    (hn : Tendsto (fun T => (Ncount 0 T : ℝ) / V T) atTop (𝓝 1))
    (hd : DensityLimits s V) (a b : Fin m → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (hla : ∀ i, l ≤ a i) (hbr : ∀ i, b i ≤ r) (test : (Fin m → ℝ) → ℝ)
    (hmeas : Measurable test) (hrange : ∀ x, test x ∈ Icc (0 : ℝ) 1)
    {y : ℝ} (hy : Tendsto (fun T => boxMean u T (V T) (representatives T (s T)) a b test)
      atTop (𝓝 y)) :
    Tendsto (fun T => boxMean u T (V T) (lineLabels T) a b test) atTop (𝓝 y) :=
  critical_boxMean_tendsto_with_unfolding s (fun _ => u) V hV hn hd a b hlr hla hbr test hmeas hrange hy

/-- Joint probability of prescribed counts in a finite family of closed
windows. Overlaps are allowed, and all components use the same center. -/
def jointCountMass {m : ℕ} (u : ℝ → ℝ) (T V : ℝ) (K : Finset (Copies T))
    (a b : Fin m → ℝ) (n : Fin m → ℕ) : ℝ :=
  boxMean u T V K a b (({fun i => (n i : ℝ)} : Set (Fin m → ℝ)).indicator (fun _ => 1))

/-- The combined local-law criterion for the actual zeta zeros. Convergence
of the unit-window count law to a law of mean one supplies all the global
density conclusions. Each joint count probability then transfers to the
line process, including rational test windows. -/
theorem density_and_critical_jointCount_limit {m : ℕ}
    (s : (T : ℝ) → Finset (Copies T)) (u V : ℝ → ℝ) (μ : Measure ℕ)
    (hV : ∀ᶠ T : ℝ in atTop, 0 < V T)
    (hn : Tendsto (fun T => (Ncount 0 T : ℝ) / V T) atTop (𝓝 1))
    (hweak : DistinctUnitCountConverges s u V μ)
    (hmean : (∫ n : ℕ, (n : ℝ) ∂μ) = 1) (a b : Fin m → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (hla : ∀ i, l ≤ a i) (hbr : ∀ i, b i ≤ r) (n : Fin m → ℕ)
    {y : ℝ} (hy : Tendsto (fun T => jointCountMass u T (V T) (representatives T (s T)) a b n)
      atTop (𝓝 y)) :
    DensityLimits s V ∧ Tendsto (fun T => jointCountMass u T (V T) (lineLabels T) a b n)
      atTop (𝓝 y) := by
  have hd := density_of_distinct_unit_count_law s u V μ hV hn hweak hmean
  refine ⟨hd, critical_boxMean_tendsto s u V hV hn hd a b hlr hla hbr _
    (measurable_const.indicator (measurableSet_singleton _)) ?_ hy⟩
  intro x
  by_cases hx : x ∈ ({fun i => (n i : ℝ)} : Set (Fin m → ℝ))
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.density_of_distinct_unit_count_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_of_distinct_unit_count_law

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.critical_boxMean_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms critical_boxMean_tendsto

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.density_and_critical_jointCount_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_and_critical_jointCount_limit

end RiemannResearch.Analysis.ActualDistinctWindowDensity
