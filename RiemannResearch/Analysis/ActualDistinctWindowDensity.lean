/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualFirstGapMarginal

/-!
# Density one from distinct unfolded heights in a typical unit interval

A transversal of occurrence labels can keep one copy of each of any collection
of ordinates. Its cardinality saturates the global occurrence count if bounded
truncations of the typical unit-window count have limiting mean tending to one.
The argument only uses a lower first-moment bound for the truncated counts.
-/

noncomputable section
open Filter Set Zeta23 MeasureTheory
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ActualDistinctWindowDensity
open ActualZeroOrdinate ActualZeroCollisionCertificate

open scoped Classical in
/-- Select one occurrence label at each height represented by the given finset. -/
def representative (T : ℝ) (s : Finset (Copies T))
    (v : {x // x ∈ s.image (copyOrdinate T)}) : Copies T :=
  Classical.choose (Finset.mem_image.mp v.property)

open scoped Classical in
theorem ordinate_representative (T : ℝ) (s : Finset (Copies T))
    (v : {x // x ∈ s.image (copyOrdinate T)}) :
    copyOrdinate T (representative T s v) = v.val :=
  (Classical.choose_spec (Finset.mem_image.mp v.property)).2

open scoped Classical in
theorem representative_mem (T : ℝ) (s : Finset (Copies T))
    (v : {x // x ∈ s.image (copyOrdinate T)}) : representative T s v ∈ s :=
  (Classical.choose_spec (Finset.mem_image.mp v.property)).1

open scoped Classical in
def representatives (T : ℝ) (s : Finset (Copies T)) : Finset (Copies T) :=
  Finset.univ.image (representative T s)

open scoped Classical in
theorem representatives_card (T : ℝ) (s : Finset (Copies T)) :
    (representatives T s).card = (s.image (copyOrdinate T)).card := by
  have hinj : Function.Injective (representative T s) := by
    intro a b hab
    exact Subtype.ext ((ordinate_representative T s a).symm.trans
      ((congrArg (copyOrdinate T) hab).trans (ordinate_representative T s b)))
  rw [representatives, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_coe]

open scoped Classical in
/-- Critical-line occurrences, keeping the analytic multiplicities. -/
def lineLabels (T : ℝ) : Finset (Copies T) :=
  Finset.univ.filter (fun c => c.1.1.re = 1 / 2)

theorem lineLabels_card (T : ℝ) : (lineLabels T).card = criticalLineCount T := rfl

/-- The finite cardinalities which saturate simultaneously. -/
structure DensityLimits (s : (T : ℝ) → Finset (Copies T)) (V : ℝ → ℝ) : Prop where
  representatives : Tendsto (fun T => ((representatives T (s T)).card : ℝ) / V T) atTop (𝓝 1)
  distinct : Tendsto (fun T => ((actualOrdinateSupport T).card : ℝ) / (Ncount 0 T : ℝ))
    atTop (𝓝 1)
  simpleCritical : Tendsto (fun T => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))
    atTop (𝓝 1)
  critical : Tendsto (fun T => (criticalLineCount T : ℝ) / (Ncount 0 T : ℝ))
    atTop (𝓝 1)
  linePerLength : Tendsto (fun T => (criticalLineCount T : ℝ) / V T) atTop (𝓝 1)

/-- The cardinality bottleneck. A sequence of clipped local means below the
available distinct mass per unit length can approach unit intensity only if
the representatives, all distinct heights, and the simple critical zeros
all exhaust the occurrence density. -/
theorem density_of_clipped_lower_bounds
    (s : (T : ℝ) → Finset (Copies T)) (V : ℝ → ℝ)
    (hV : ∀ᶠ T : ℝ in atTop, 0 < V T)
    (hn : Tendsto (fun T => (Ncount 0 T : ℝ) / V T) atTop (𝓝 1))
    (clip : ℕ → ℝ → ℝ) (m : ℕ → ℝ)
    (hclip : ∀ k, Tendsto (clip k) atTop (𝓝 (m k)))
    (hm : Tendsto m atTop (𝓝 1))
    (hbound : ∀ k, ∀ᶠ T : ℝ in atTop, clip k T ≤ ((representatives T (s T)).card : ℝ) / V T) :
    DensityLimits s V := by
  classical
  have hrep (T : ℝ) : (representatives T (s T)).card ≤ (actualOrdinateSupport T).card := by
    rw [representatives_card]
    apply Finset.card_le_card
    exact Finset.image_subset_image (Finset.subset_univ _)
  have hsupport (T : ℝ) : (actualOrdinateSupport T).card ≤ Ncount 0 T := by
    have h := zeroInteriorGapCount_add_support T
    omega
  have hreplim : Tendsto (fun T => ((representatives T (s T)).card : ℝ) / V T) atTop (𝓝 1) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      obtain ⟨k, hk⟩ := (hm.eventually (lt_mem_nhds ha)).exists
      filter_upwards [(hclip k).eventually (lt_mem_nhds hk), hbound k] with T h1 h2
      exact h1.trans_le h2
    · intro a ha
      filter_upwards [hn.eventually (gt_mem_nhds ha), hV] with T h1 h2
      exact (div_le_div_of_nonneg_right
        (by exact_mod_cast (hrep T).trans (hsupport T)) h2.le).trans_lt h1
  have hD : Tendsto (fun T => ((actualOrdinateSupport T).card : ℝ) / V T) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hreplim hn
      (hV.mono fun T hv => div_le_div_of_nonneg_right (by exact_mod_cast hrep T) hv.le)
      (hV.mono fun T hv => div_le_div_of_nonneg_right (by exact_mod_cast hsupport T) hv.le)
  have hz : Tendsto (fun T => (zeroInteriorGapCount T : ℝ) / V T) atTop (𝓝 0) := by
    have h := hn.sub hD
    rw [sub_self] at h
    apply h.congr' (Filter.Eventually.of_forall fun T => ?_)
    rw [← sub_div]
    congr 1
    have ht : (zeroInteriorGapCount T : ℝ) + (actualOrdinateSupport T).card = Ncount 0 T :=
      by exact_mod_cast zeroInteriorGapCount_add_support T
    linarith
  have hlo := hn.sub (hz.const_mul 2)
  simp only [mul_zero, sub_zero] at hlo
  have hslo : ∀ᶠ T : ℝ in atTop,
      (Ncount 0 T : ℝ) / V T - 2 * ((zeroInteriorGapCount T : ℝ) / V T) ≤
      (simpleCriticalCount T : ℝ) / V T := by
    filter_upwards [hV] with T hv
    have h1 : (Ncount 0 T : ℝ) ≤ singletonOrdinateCount T + 2 * (zeroInteriorGapCount T : ℝ) :=
      by exact_mod_cast count_le_singletons_add_twice_zeroGaps T
    have h2 : (singletonOrdinateCount T : ℝ) ≤ simpleCriticalCount T :=
      by exact_mod_cast singletonOrdinateCount_le_simpleCriticalCount T
    rw [← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h1,h2]) hv.le
  have hsle : ∀ᶠ T : ℝ in atTop,
      (simpleCriticalCount T : ℝ) / V T ≤ (criticalLineCount T : ℝ) / V T :=
    hV.mono fun T hv => div_le_div_of_nonneg_right
      (by exact_mod_cast simpleCriticalCount_le_criticalLineCount T) hv.le
  have hcle : ∀ᶠ T : ℝ in atTop,
      (criticalLineCount T : ℝ) / V T ≤ (Ncount 0 T : ℝ) / V T :=
    hV.mono fun T hv => div_le_div_of_nonneg_right
      (by exact_mod_cast criticalLineCount_le_count T) hv.le
  have hS := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hn hslo (hsle.and hcle |>.mono
    fun T h => h.1.trans h.2)
  have hC := tendsto_of_tendsto_of_tendsto_of_le_of_le' hS hn hsle hcle
  have ratio (f : ℝ → ℝ) (hf : Tendsto (fun T => f T / V T) atTop (𝓝 1)) :
      Tendsto (fun T => f T / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
    have h := hf.div hn (by norm_num : (1 : ℝ) ≠ 0)
    rw [div_one] at h
    apply h.congr'
    filter_upwards [hV, eventually_count_pos] with T hv hc
    have hcn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    change (f T / V T) / ((Ncount 0 T : ℝ) / V T) = _
    field_simp [hv.ne', hcn]
  exact ⟨hreplim, ratio _ hD, ratio _ hS, ratio _ hC, hC⟩

/-- Unit intensity of a limiting count law implies that its bounded truncations
have means increasing to one. The finite first moment follows from the stated
value of the Bochner integral. -/
theorem clipped_unit_moment_tendsto (μ : Measure ℕ)
    (hmean : (∫ n : ℕ, (n : ℝ) ∂μ) = 1) :
    Tendsto (fun k : ℕ => ∫ n : ℕ, min (n : ℝ) (k : ℝ) ∂μ) atTop (𝓝 1) := by
  have hi : Integrable (fun n : ℕ => (n : ℝ)) μ := by
    by_contra h
    rw [integral_undef h] at hmean
    norm_num at hmean
  rw [← hmean]
  apply tendsto_integral_of_dominated_convergence (fun n : ℕ => (n : ℝ))
  · intro k
    have hm : Measurable (fun n : ℕ => min (n : ℝ) (k : ℝ)) := by fun_prop
    exact hm.aestronglyMeasurable
  · exact hi
  · intro k
    refine ae_of_all _ fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_left _ _
  · refine ae_of_all _ fun n => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (min_eq_left (by exact_mod_cast hk : (n : ℝ) ≤ (k : ℝ))).symm

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.density_of_clipped_lower_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_of_clipped_lower_bounds

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.clipped_unit_moment_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clipped_unit_moment_tendsto

end RiemannResearch.Analysis.ActualDistinctWindowDensity
