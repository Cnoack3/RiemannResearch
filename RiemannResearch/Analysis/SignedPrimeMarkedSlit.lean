import RiemannResearch.Analysis.SinePalmWindowModulus
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Nat.Choose.Basic
import RiemannResearch.Analysis.TranslatedSlitPairs

/-!
# The translated one-point window test for two neighboring zeta gaps

A start t passes when both (t,t+h] and (t-a,t+h+b] contain exactly one
occurrence. Sorting by the rank of that occurrence partitions the passing
starts into disjoint half-open intervals. This gives a bounded signed-contour
test on ordinary heights. The comparison with the sine one-point Janossy
density remains an arithmetic obligation, including at the unit rectangle.

For the interpretation of a one-point Janossy density, see Borodin and
Soshnikov, *Janossy Densities I*, https://arxiv.org/abs/math-ph/0212063.
For the Palm interpretation see Arias de Reyna and Rodgers, §4,
https://arxiv.org/abs/2311.13441.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryPositiveGap

/-- A translated slit and its enclosing window each contain exactly one occurrence.
The signed prefixes are clipped to the same finite observation height. -/
def primeSingletonStarts (A T a b h : ℝ) : Set ℝ :=
  let F (t : ℝ) := primePrefix A (min T t)
  {t | F (t+h) - F t = 1 ∧ F (t+h+b) - F (t-a) = 1}

private def rankAt (T t : ℝ) := Ncount 0 (min T t)

private theorem rankAt_mono (T : ℝ) : Monotone (rankAt T) := by
  intro u v huv
  exact Ncount_mono le_rfl (min_le_min_left T huv)

private theorem rankAt_le_count (T u : ℝ) : rankAt T u ≤ Ncount 0 T :=
  Ncount_mono le_rfl (min_le_left _ _)

private theorem rankAt_lower {T u : ℝ} {j : ℕ} (hj : j ≤ Ncount 0 T) :
    j ≤ rankAt T u ↔ j = 0 ∨ cutoffOrdinate T (j-1) ≤ u := by
  cases j with
  | zero => simp
  | succ i =>
    simp only [Nat.succ_ne_zero, false_or, Nat.succ_sub_one]
    exact (cutoffOrdinate_le_iff_lt_Ncount (Nat.lt_of_succ_le hj)).symm

private theorem rankAt_upper {T u : ℝ} {j : ℕ} (hj : j ≤ Ncount 0 T) :
    rankAt T u ≤ j ↔ j = Ncount 0 T ∨ u < cutoffOrdinate T j := by
  rcases eq_or_lt_of_le hj with he | hlt
  · simp [he, rankAt_le_count]
  · simp only [hlt.ne, false_or]
    simpa only [rankAt, not_lt, not_le] using
      not_congr (cutoffOrdinate_le_iff_lt_Ncount (b := u) hlt).symm


/-- The exact three-way split of an empty-flank test. Counts are occurrence
counts, so no simplicity or distinct-ordinate premise is present. -/
theorem singleton_indicator_eq_void_sub_collision (C F : ℕ) :
    (if C = 1 ∧ F = 0 then (1 : ℝ) else 0) =
      (if F = 0 then (1 : ℝ) else 0) -
      (if C + F = 0 then (1 : ℝ) else 0) -
      (if 2 ≤ C ∧ F = 0 then (1 : ℝ) else 0) := by
  by_cases hF : F = 0
  · subst F
    by_cases hC : C = 0
    · simp [hC]
    · by_cases hC1 : C = 1
      · simp [hC1]
      · have hC2 : 2 ≤ C := by omega
        simp [hC, hC1, hC2]
  · simp [hF]

/-- A multiple central occurrence is bounded by its number of unordered
distinct-label pairs, including pairs at the same ordinate. -/
theorem collision_indicator_le_choose_two (C F : ℕ) :
    (if 2 ≤ C ∧ F = 0 then (1 : ℝ) else 0) ≤ (C.choose 2 : ℝ) := by
  split_ifs with h
  · exact_mod_cast (Nat.succ_le_of_lt (Nat.choose_pos h.1))
  · exact Nat.cast_nonneg _

/-- Exact central occurrence count for the same clipped prefix as the signed
prime test. The half-open slit is (t,t+h]. -/
def centralSlitCount (T h t : ℝ) : ℕ := rankAt T (t+h) - rankAt T t

/-- The two disjoint flanks (t-a,t] and (t+h,t+h+b]. -/
def flankSlitCount (T a b h t : ℝ) : ℕ :=
  (rankAt T t - rankAt T (t-a)) + (rankAt T (t+h+b) - rankAt T (t+h))

theorem central_add_flankSlitCount {T a b h t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    centralSlitCount T h t + flankSlitCount T a b h t =
      rankAt T (t+h+b) - rankAt T (t-a) := by
  have h₁ := rankAt_mono T (by linarith : t-a ≤ t)
  have h₂ := rankAt_mono T (by linarith : t ≤ t+h)
  have h₃ := rankAt_mono T (by linarith : t+h ≤ t+h+b)
  unfold centralSlitCount flankSlitCount
  omega

theorem primeSingletonStarts_iff_counts {A T a b h t : ℝ}
    (hA : 0 < A) (hbase : cutoff A = ∅)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    t ∈ primeSingletonStarts A T a b h ↔
      centralSlitCount T h t = 1 ∧ flankSlitCount T a b h t = 0 := by
  have h₁ := rankAt_mono T (by linarith : t-a ≤ t)
  have h₂ := rankAt_mono T (by linarith : t ≤ t+h)
  have h₃ := rankAt_mono T (by linarith : t+h ≤ t+h+b)
  have h₄ : rankAt T (t-a) ≤ rankAt T (t+h+b) := h₁.trans (h₂.trans h₃)
  simp only [primeSingletonStarts, Set.mem_ofPred_eq, primePrefix_eq_count hA hbase]
  change ((rankAt T (t+h) : ℝ) - rankAt T t = 1 ∧
    (rankAt T (t+h+b) : ℝ) - rankAt T (t-a) = 1) ↔ _
  rw [← Nat.cast_sub h₂, ← Nat.cast_sub h₄]
  have e₁ : ((rankAt T (t+h) - rankAt T t : ℕ) : ℝ) = 1 ↔
      rankAt T (t+h) - rankAt T t = 1 := by norm_cast
  have e₂ : ((rankAt T (t+h+b) - rankAt T (t-a) : ℕ) : ℝ) = 1 ↔
      rankAt T (t+h+b) - rankAt T (t-a) = 1 := by norm_cast
  rw [e₁, e₂]
  unfold centralSlitCount flankSlitCount
  omega

/-- The requested signed-prime indicator identity, before integration.
The two void indicators must be subtracted pointwise on the whole line. -/
theorem primeSingleton_indicator_eq {A T a b h t : ℝ}
    (hA : 0 < A) (hbase : cutoff A = ∅)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    (primeSingletonStarts A T a b h).indicator (fun _ => (1 : ℝ)) t =
      (if flankSlitCount T a b h t = 0 then (1 : ℝ) else 0) -
      (if centralSlitCount T h t + flankSlitCount T a b h t = 0 then (1 : ℝ) else 0) -
      (if 2 ≤ centralSlitCount T h t ∧ flankSlitCount T a b h t = 0 then (1 : ℝ) else 0) := by
  classical
  simp only [Set.indicator_apply]
  rw [primeSingletonStarts_iff_counts hA hbase ha hb hh]
  convert singleton_indicator_eq_void_sub_collision
    (centralSlitCount T h t) (flankSlitCount T a b h t) using 1
  split_ifs <;> rfl

/-- Positive support of the void difference. Unlike the two whole-line void
sets separately, this set has finite measure. -/
def slitVoidDifferenceStarts (T a b h : ℝ) : Set ℝ :=
  {t | 1 ≤ centralSlitCount T h t ∧ flankSlitCount T a b h t = 0}

def slitCollisionStarts (T a b h : ℝ) : Set ℝ :=
  {t | 2 ≤ centralSlitCount T h t ∧ flankSlitCount T a b h t = 0}

theorem slitVoidDifferenceStarts_eq_union {A T a b h : ℝ}
    (hA : 0 < A) (hbase : cutoff A = ∅)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    slitVoidDifferenceStarts T a b h =
      primeSingletonStarts A T a b h ∪ slitCollisionStarts T a b h := by
  ext t
  simp only [slitVoidDifferenceStarts, slitCollisionStarts, Set.mem_ofPred_eq, Set.mem_union,
    primeSingletonStarts_iff_counts hA hbase ha hb hh]
  omega

theorem singleton_collision_disjoint {A T a b h : ℝ}
    (hA : 0 < A) (hbase : cutoff A = ∅)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    Disjoint (primeSingletonStarts A T a b h) (slitCollisionStarts T a b h) := by
  apply Set.disjoint_left.mpr
  intro t hs hc
  have hs' := (primeSingletonStarts_iff_counts hA hbase ha hb hh).mp hs
  have hc' : 2 ≤ centralSlitCount T h t := hc.1
  omega

/-- The rank count equals the cardinality of the occurrence-label window.
This is still valid for repeated ordinates. -/
theorem centralSlitCount_eq_card (T h t : ℝ) :
    centralSlitCount T h t =
      ((Finset.range (Ncount 0 T)).filter
        (fun j => t < cutoffOrdinate T j ∧ cutoffOrdinate T j ≤ t+h)).card := by
  classical
  have he : (Finset.range (Ncount 0 T)).filter
      (fun j => t < cutoffOrdinate T j ∧ cutoffOrdinate T j ≤ t+h) =
      Finset.Ico (rankAt T t) (rankAt T (t+h)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hj, hl, hu⟩
      have hleft := (cutoffOrdinate_le_iff_lt_Ncount (b := t) hj).not
      have hright := (cutoffOrdinate_le_iff_lt_Ncount (b := t+h) hj).mp hu
      have hnleft : ¬ cutoffOrdinate T j ≤ t := not_le.mpr hl
      have hjleft : ¬ j < rankAt T t := by
        simpa only [rankAt] using hleft.mp hnleft
      exact ⟨Nat.le_of_not_gt hjleft, hright⟩
    · rintro ⟨hl, hu⟩
      have hj : j < Ncount 0 T := hu.trans_le (rankAt_le_count T (t+h))
      refine ⟨hj, ?_, (cutoffOrdinate_le_iff_lt_Ncount (b := t+h) hj).mpr hu⟩
      apply lt_of_not_ge
      intro hb
      have hj' := (cutoffOrdinate_le_iff_lt_Ncount (b := t) hj).mp hb
      exact (Nat.not_lt_of_ge hl) hj'
  rw [he, Nat.card_Ico]
  rfl


theorem centralSlitCount_measurable (T h : ℝ) : Measurable (centralSlitCount T h) := by
  have he : centralSlitCount T h =
      TranslatedSlitPairs.slitCount (Finset.range (Ncount 0 T)) (cutoffOrdinate T) h := by
    funext t
    exact centralSlitCount_eq_card T h t
  rw [he]
  exact TranslatedSlitPairs.slitCount_measurable (Finset.range (Ncount 0 T)) (cutoffOrdinate T) h

theorem flankSlitCount_measurable (T a b h : ℝ) :
    Measurable (flankSlitCount T a b h) := by
  have e : flankSlitCount T a b h =
      fun t => centralSlitCount T a (t-a) + centralSlitCount T b (t+h) := by
    funext t
    simp only [flankSlitCount, centralSlitCount, sub_add_cancel]
  rw [e]
  exact ((centralSlitCount_measurable T a).comp (measurable_id.sub_const a)).add
    ((centralSlitCount_measurable T b).comp (measurable_id.add_const h))

theorem centralSlitCount_integrable (T h : ℝ) :
    Integrable (fun t => (centralSlitCount T h t : ℝ)) := by
  simpa only [TranslatedSlitPairs.slitCount, ← centralSlitCount_eq_card] using
    TranslatedSlitPairs.slitCount_integrable (Finset.range (Ncount 0 T)) (cutoffOrdinate T) h

theorem centralSlitChoose_integrable (T h : ℝ) :
    Integrable (fun t => ((centralSlitCount T h t).choose 2 : ℝ)) := by
  simpa only [TranslatedSlitPairs.slitCount, ← centralSlitCount_eq_card] using
    TranslatedSlitPairs.slitChoose_integrable (Finset.range (Ncount 0 T)) (cutoffOrdinate T) h

/-- The translated second factorial count is exactly the unordered label-pair
triangle sum. The order i<j distinguishes labels, not ordinates. -/
theorem integral_centralSlitChoose (T h : ℝ) (hh : 0 ≤ h) :
    (∫ t : ℝ, ((centralSlitCount T h t).choose 2 : ℝ)) =
      ∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
        if i < j then max (h - |cutoffOrdinate T i - cutoffOrdinate T j|) 0 else 0 := by
  simpa only [TranslatedSlitPairs.slitCount, ← centralSlitCount_eq_card] using
    TranslatedSlitPairs.integral_slitChoose_eq_unorderedPairs
      (Finset.range (Ncount 0 T)) (cutoffOrdinate T) h hh

theorem measurableSet_slitCollisionStarts (T a b h : ℝ) :
    MeasurableSet (slitCollisionStarts T a b h) :=
  (measurableSet_le measurable_const (centralSlitCount_measurable T h)).inter
    (measurableSet_eq_fun (flankSlitCount_measurable T a b h) measurable_const)

theorem measurableSet_slitVoidDifferenceStarts (T a b h : ℝ) :
    MeasurableSet (slitVoidDifferenceStarts T a b h) :=
  (measurableSet_le measurable_const (centralSlitCount_measurable T h)).inter
    (measurableSet_eq_fun (flankSlitCount_measurable T a b h) measurable_const)

private theorem slitIndicator_integrable {T h : ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hcount : ∀ t ∈ S, 1 ≤ centralSlitCount T h t) :
    Integrable (S.indicator (fun _ => (1 : ℝ))) := by
  refine (centralSlitCount_integrable T h).mono'
    (measurable_const.indicator hS).aestronglyMeasurable ?_
  filter_upwards with t
  classical
  by_cases ht : t ∈ S
  · simp only [Set.indicator_of_mem ht, norm_one]
    exact_mod_cast hcount t ht
  · simp only [Set.indicator_of_notMem ht, norm_zero]
    exact Nat.cast_nonneg _

theorem slitCollision_indicator_integrable (T a b h : ℝ) :
    Integrable ((slitCollisionStarts T a b h).indicator (fun _ => (1 : ℝ))) :=
  slitIndicator_integrable (measurableSet_slitCollisionStarts T a b h)
    (fun _ ht => (by norm_num : (1 : ℕ) ≤ 2).trans ht.1)

theorem slitVoidDifference_indicator_integrable (T a b h : ℝ) :
    Integrable ((slitVoidDifferenceStarts T a b h).indicator (fun _ => (1 : ℝ))) :=
  slitIndicator_integrable (measurableSet_slitVoidDifferenceStarts T a b h)
    (fun _ ht => ht.1)

/-- The finite void difference is the disjoint sum of singleton and collision
starts. No separate measure of an infinite whole-line void set is used. -/
theorem slitVoidDifference_volume_eq {A T a b h : ℝ}
    (hA : 0 < A) (hbase : cutoff A = ∅)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    volume.real (slitVoidDifferenceStarts T a b h) =
      volume.real (primeSingletonStarts A T a b h) +
        volume.real (slitCollisionStarts T a b h) := by
  classical
  have hS : MeasurableSet (primeSingletonStarts A T a b h) := by
    have he : primeSingletonStarts A T a b h =
        {t | centralSlitCount T h t = 1 ∧ flankSlitCount T a b h t = 0} :=
      Set.ext fun _ => primeSingletonStarts_iff_counts hA hbase ha hb hh
    rw [he]
    exact (measurableSet_eq_fun (centralSlitCount_measurable T h) measurable_const).inter
      (measurableSet_eq_fun (flankSlitCount_measurable T a b h) measurable_const)
  have hSI : Integrable ((primeSingletonStarts A T a b h).indicator (fun _ => (1 : ℝ))) :=
    slitIndicator_integrable (T := T) (h := h) hS (fun _ ht => by
      have he := ((primeSingletonStarts_iff_counts hA hbase ha hb hh).mp ht).1
      exact he.symm.le)
  have hRI := slitCollision_indicator_integrable T a b h
  have he (t : ℝ) :
      (slitVoidDifferenceStarts T a b h).indicator (fun _ => (1 : ℝ)) t =
        (primeSingletonStarts A T a b h).indicator (fun _ => (1 : ℝ)) t +
          (slitCollisionStarts T a b h).indicator (fun _ => (1 : ℝ)) t := by
    rw [slitVoidDifferenceStarts_eq_union hA hbase ha hb hh,
      Set.indicator_union_of_disjoint (singleton_collision_disjoint hA hbase ha hb hh)]
  have hint := integral_add hSI hRI
  have heq : (∫ t : ℝ, (slitVoidDifferenceStarts T a b h).indicator (fun _ => (1 : ℝ)) t) =
      (∫ t : ℝ, (primeSingletonStarts A T a b h).indicator (fun _ => (1 : ℝ)) t) +
        (∫ t : ℝ, (slitCollisionStarts T a b h).indicator (fun _ => (1 : ℝ)) t) := by
    simp_rw [he]
    exact hint
  simpa only [integral_indicator_const _ (measurableSet_slitVoidDifferenceStarts T a b h),
    integral_indicator_const _ hS,
    integral_indicator_const _ (measurableSet_slitCollisionStarts T a b h),
    smul_eq_mul, mul_one] using heq

/-- The actual multiple-occurrence remainder is bounded by the translated
unordered-pair triangle, including every tied pair. -/
theorem slitCollision_volume_le_pairs (T a b h : ℝ) (hh : 0 ≤ h) :
    volume.real (slitCollisionStarts T a b h) ≤
      ∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
        if i < j then max (h - |cutoffOrdinate T i - cutoffOrdinate T j|) 0 else 0 := by
  have hi := integral_mono (slitCollision_indicator_integrable T a b h)
    (centralSlitChoose_integrable T h) (fun t => by
      classical
      by_cases ht : t ∈ slitCollisionStarts T a b h
      · rw [Set.indicator_of_mem ht]
        have hb := collision_indicator_le_choose_two (centralSlitCount T h t) (flankSlitCount T a b h t)
        have hcf : 2 ≤ centralSlitCount T h t ∧ flankSlitCount T a b h t = 0 := ht
        rw [if_pos hcf] at hb
        exact hb
      · rw [Set.indicator_of_notMem ht]
        exact Nat.cast_nonneg _)
  rw [integral_centralSlitChoose T h hh] at hi
  simpa only [integral_indicator_const _ (measurableSet_slitCollisionStarts T a b h),
    smul_eq_mul, mul_one] using hi



/-- The first translated moment counts every occurrence once. -/
theorem integral_centralSlitCount (T h : ℝ) (hh : 0 ≤ h) :
    (∫ t : ℝ, (centralSlitCount T h t : ℝ)) = (Ncount 0 T : ℝ) * h := by
  simpa only [TranslatedSlitPairs.slitCount, ← centralSlitCount_eq_card, Finset.card_range] using
    TranslatedSlitPairs.integral_slitCount (Finset.range (Ncount 0 T)) (cutoffOrdinate T) h hh

/-- A weaker alternative to the pair majorant. Only first intensity and
the occupied central-slit measure enter this exact finite bound. -/
theorem slitCollision_volume_le_occupancyDeficit (T a b h : ℝ) (hh : 0 ≤ h) :
    volume.real (slitCollisionStarts T a b h) ≤
      (Ncount 0 T : ℝ) * h - volume.real {t | 1 ≤ centralSlitCount T h t} := by
  let O : Set ℝ := {t | 1 ≤ centralSlitCount T h t}
  have hO : MeasurableSet O := measurableSet_le measurable_const (centralSlitCount_measurable T h)
  have hOI : Integrable (O.indicator (fun _ => (1 : ℝ))) :=
    slitIndicator_integrable (T := T) (h := h) hO (fun _ ht => ht)
  have hp (t : ℝ) :
      (slitCollisionStarts T a b h).indicator (fun _ => (1 : ℝ)) t ≤
        (centralSlitCount T h t : ℝ) - O.indicator (fun _ => (1 : ℝ)) t := by
    classical
    by_cases ho : t ∈ O
    · rw [Set.indicator_of_mem ho]
      by_cases hr : t ∈ slitCollisionStarts T a b h
      · rw [Set.indicator_of_mem hr]
        have hc : (2 : ℝ) ≤ centralSlitCount T h t := by exact_mod_cast hr.1
        linarith
      · rw [Set.indicator_of_notMem hr]
        have hc : (1 : ℝ) ≤ centralSlitCount T h t := by exact_mod_cast ho
        linarith
    · rw [Set.indicator_of_notMem ho]
      have hz : centralSlitCount T h t = 0 := by
        have hn : ¬ 1 ≤ centralSlitCount T h t := ho
        omega
      have hr : t ∉ slitCollisionStarts T a b h := by
        intro hr
        have hc := hr.1
        omega
      simp only [Set.indicator_of_notMem hr, hz, Nat.cast_zero, sub_zero, le_refl]
  have hi := integral_mono (slitCollision_indicator_integrable T a b h)
    ((centralSlitCount_integrable T h).sub hOI) hp
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (centralSlitCount_integrable T h) hOI, integral_centralSlitCount T h hh] at hi
  simpa only [integral_indicator_const _ (measurableSet_slitCollisionStarts T a b h),
    integral_indicator_const _ hO, smul_eq_mul, mul_one] using hi


def slitLower (T a h : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then cutoffOrdinate T j - h
  else max (cutoffOrdinate T j - h) (cutoffOrdinate T (j-1) + a)

def slitUpper (T b h : ℝ) (j : ℕ) : ℝ :=
  if j+1 = Ncount 0 T then cutoffOrdinate T j
  else min (cutoffOrdinate T j) (cutoffOrdinate T (j+1) - h - b)

/-- Starts whose unique marked occurrence is label j. -/
def singletonCell (T a b h : ℝ) (j : ℕ) : Set ℝ :=
  Ico (slitLower T a h j) (slitUpper T b h j)

private theorem mem_singletonCell (T a b h t : ℝ) (j : ℕ) :
    t ∈ singletonCell T a b h j ↔
      cutoffOrdinate T j - h ≤ t ∧ t < cutoffOrdinate T j ∧
      (j = 0 ∨ cutoffOrdinate T (j-1) + a ≤ t) ∧
      (j+1 = Ncount 0 T ∨ t < cutoffOrdinate T (j+1) - h - b) := by
  by_cases hl : j = 0
  · subst j
    by_cases hr : 1 = Ncount 0 T
    · simp [singletonCell, slitLower, slitUpper, hr]
    · simp [singletonCell, slitLower, slitUpper, hr]
  · by_cases hr : j+1 = Ncount 0 T <;>
      simp only [singletonCell, mem_Ico, slitLower, slitUpper, hl, hr, if_true, if_false,
        max_le_iff, lt_min_iff, true_or, false_or] <;> tauto

private theorem singletonCell_ranks {T a b h t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {j : ℕ} (hj : j < Ncount 0 T) :
    t ∈ singletonCell T a b h j ↔
      rankAt T (t-a) = j ∧ rankAt T t = j ∧
      rankAt T (t+h) = j+1 ∧ rankAt T (t+h+b) = j+1 := by
  have lo : j ≤ rankAt T (t-a) ↔ j = 0 ∨ cutoffOrdinate T (j-1) + a ≤ t := by
    rw [rankAt_lower hj.le, le_sub_iff_add_le]
  have atLeft : rankAt T t ≤ j ↔ t < cutoffOrdinate T j := by
    simp only [rankAt_upper hj.le, hj.ne, false_or]
  have atRight : j+1 ≤ rankAt T (t+h) ↔ cutoffOrdinate T j - h ≤ t := by
    rw [rankAt_lower (Nat.succ_le_of_lt hj)]
    simp
  have up : rankAt T (t+h+b) ≤ j+1 ↔
      j+1 = Ncount 0 T ∨ t < cutoffOrdinate T (j+1) - h - b := by
    rw [rankAt_upper (Nat.succ_le_of_lt hj)]
    apply or_congr_right
    constructor <;> intro hx <;> linarith
  rw [mem_singletonCell, ← lo, ← atLeft, ← atRight, ← up]
  have h₁ := rankAt_mono T (by linarith : t - a ≤ t)
  have h₂ := rankAt_mono T (by linarith : t+h ≤ t+h+b)
  omega

theorem primeSingletonStarts_eq_cells {A T a b h : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    primeSingletonStarts A T a b h = ⋃ j ∈ Finset.range (Ncount 0 T), singletonCell T a b h j := by
  ext t
  simp only [primeSingletonStarts, Set.mem_ofPred_eq, primePrefix_eq_count hA hbase,
    Set.mem_iUnion, Finset.mem_range]
  change ((rankAt T (t+h) : ℝ) - rankAt T t = 1 ∧
    (rankAt T (t+h+b) : ℝ) - rankAt T (t-a) = 1) ↔ _
  constructor
  · rintro ⟨hin, hout⟩
    have hin' : rankAt T (t+h) = rankAt T t + 1 := by
      exact_mod_cast (by linarith : (rankAt T (t+h) : ℝ) = (rankAt T t : ℝ) + 1)
    have hout' : rankAt T (t+h+b) = rankAt T (t-a) + 1 := by
      exact_mod_cast (by linarith : (rankAt T (t+h+b) : ℝ) = (rankAt T (t-a) : ℝ) + 1)
    have hl := rankAt_mono T (by linarith : t-a ≤ t)
    have hr := rankAt_mono T (by linarith : t+h ≤ t+h+b)
    have hn := rankAt_le_count T (t+h)
    have hj : rankAt T t < Ncount 0 T := by omega
    exact ⟨rankAt T t, hj, (singletonCell_ranks ha hb hj).mpr (by omega)⟩
  · rintro ⟨j, hj, ht⟩
    obtain ⟨hl, h₁, h₂, hr⟩ := (singletonCell_ranks ha hb hj).mp ht
    rw [hl, h₁, h₂, hr, Nat.cast_add, Nat.cast_one]
    constructor <;> ring

private theorem singletonCell_disjoint {T a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (↑(Finset.range (Ncount 0 T)) : Set ℕ).PairwiseDisjoint (singletonCell T a b h) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro t hti htj
  have h₁ := ((singletonCell_ranks ha hb (Finset.mem_range.mp hi)).mp hti).2.1
  have h₂ := ((singletonCell_ranks ha hb (Finset.mem_range.mp hj)).mp htj).2.1
  exact hij (h₁.symm.trans h₂)

theorem primeSingletonStarts_volume {A T a b h : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real (primeSingletonStarts A T a b h) =
      ∑ j ∈ Finset.range (Ncount 0 T), max (slitUpper T b h j - slitLower T a h j) 0 := by
  rw [primeSingletonStarts_eq_cells hA hbase ha hb,
    measureReal_biUnion_finset (singletonCell_disjoint ha hb) (fun _ _ => measurableSet_Ico)
      (fun _ _ => by simp [singletonCell])]
  apply Finset.sum_congr rfl
  intro j _
  exact Real.volume_real_Ico

/-- Integer rank comparison by a finite right-edge prime sum with the remaining
signed contour terms evaluated in full. -/
def truncatedAbove (X : ℕ) (A u : ℝ) (k : ℕ) : Prop :=
  A ≤ u ∧ ∀ᶠ v in 𝓝[>] u, (k : ℝ) + 1 / 2 < (truncatedPrimeRectangle X A v 0).re

private theorem truncatedAbove_iff {A u : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    {X : ℕ} (hX : 2 ≤ X) (k : ℕ) : truncatedAbove X A u k ↔ k < Ncount 0 u := by
  by_cases hu : A ≤ u
  · simp only [truncatedAbove, hu, true_and]
    exact (label_lt_count_iff_truncated_right hA hbase hu hX k).symm
  · have he := primePrefix_eq_count hA hbase u
    rw [primePrefix, if_pos (lt_of_not_ge hu)] at he
    have hz : Ncount 0 u = 0 := by exact_mod_cast he.symm
    simp [truncatedAbove, hu, hz]

def truncatedRankIs (X : ℕ) (A u : ℝ) (j : ℕ) : Prop :=
  (j = 0 ∨ truncatedAbove X A u (j-1)) ∧ ¬truncatedAbove X A u j

private theorem truncatedRankIs_iff {A u : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    {X : ℕ} (hX : 2 ≤ X) (j : ℕ) : truncatedRankIs X A u j ↔ Ncount 0 u = j := by
  simp only [truncatedRankIs, truncatedAbove_iff hA hbase hX]
  omega

/-- The two plateaus bracketing the unique occurrence differ by exactly one.
No zero heights occur in the test definition. -/
def truncatedSingletonStarts (X : ℕ) (A T a b h : ℝ) : Set ℝ :=
  {t | ∃ j : ℕ, truncatedRankIs X A (min T (t-a)) j ∧ truncatedRankIs X A (min T t) j ∧
    truncatedRankIs X A (min T (t+h)) (j+1) ∧ truncatedRankIs X A (min T (t+h+b)) (j+1)}

/-- The sole prime-series truncation can be held at X = 2 for every split,
slit width and observation height. Left and horizontal contour terms remain. -/
theorem truncatedSingletonStarts_eq {A T a b h : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    {X : ℕ} (hX : 2 ≤ X) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    truncatedSingletonStarts X A T a b h = primeSingletonStarts A T a b h := by
  rw [primeSingletonStarts_eq_cells hA hbase ha hb]
  ext t
  simp only [truncatedSingletonStarts, Set.mem_ofPred_eq, truncatedRankIs_iff hA hbase hX,
    Set.mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨j, h₁, h₂, h₃, h₄⟩
    have hn := rankAt_le_count T (t+h)
    change rankAt T (t+h) = j+1 at h₃
    have hj : j < Ncount 0 T := by omega
    exact ⟨j, hj, (singletonCell_ranks ha hb hj).mpr ⟨h₁,h₂,h₃,h₄⟩⟩
  · rintro ⟨j, hj, ht⟩
    exact ⟨j, (singletonCell_ranks ha hb hj).mp ht⟩

private theorem cell_rooted_empty {T a b h t : ℝ} {j : ℕ} (hj : j < Ncount 0 T)
    (ht : t ∈ singletonCell T a b h j) : j ∈ rootedVoidLabels T a b := by
  obtain ⟨hw, hhi, hprev, hnext⟩ := (mem_singletonCell T a b h t j).mp ht
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr hj, ?_⟩
  simp only [rootedOtherCount, Nat.add_eq_zero_iff, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro i hi
    obtain ⟨_, hij, hgap⟩ := Finset.mem_filter.mp (show i ∈ earlierLabels T a j from hi)
    have hp := hprev.resolve_left (by omega)
    have hm := cutoffOrdinate_monotone T (by omega : i ≤ j-1)
    linarith
  · intro i hi
    obtain ⟨hmem, hij, hgap⟩ := Finset.mem_filter.mp (show i ∈ laterLabels T b j from hi)
    have hin := Finset.mem_range.mp hmem
    have hp := hnext.resolve_left (by omega)
    have hm := cutoffOrdinate_monotone T (by omega : j+1 ≤ i)
    linarith

private theorem slitLength_upper {T a b h : ℝ} (hh : 0 ≤ h) {j : ℕ} (hj : j < Ncount 0 T) :
    max (slitUpper T b h j - slitLower T a h j) 0 ≤
      if j ∈ rootedVoidLabels T a b then h else 0 := by
  have hlo : cutoffOrdinate T j - h ≤ slitLower T a h j := by
    unfold slitLower
    split_ifs
    · rfl
    · exact le_max_left _ _
  have hup : slitUpper T b h j ≤ cutoffOrdinate T j := by
    unfold slitUpper
    split_ifs
    · rfl
    · exact min_le_left _ _
  split_ifs with he
  · exact max_le (by linarith) hh
  · have hem : slitUpper T b h j ≤ slitLower T a h j := by
      by_contra! hpos
      exact he (cell_rooted_empty hj (show slitLower T a h j ∈ singletonCell T a b h j from
        ⟨le_rfl, hpos⟩))
    exact max_le (sub_nonpos.mpr hem) le_rfl

private theorem slitLength_lower (T a b h : ℝ) (j : ℕ) :
    (if j ∈ twoGapLabels T (a+h) (b+h) then h else 0) ≤
      max (slitUpper T b h j - slitLower T a h j) 0 := by
  split_ifs with hm
  · obtain ⟨_, hj, hn, hleft, hright⟩ := Finset.mem_filter.mp
      (show j ∈ twoGapLabels T (a+h) (b+h) from hm)
    have hs : j-1+1 = j := by omega
    simp only [cutoffGap, hs] at hleft hright
    simp only [slitLower, slitUpper, if_neg (show j ≠ 0 by omega), if_neg hn.ne,
      max_eq_left (show cutoffOrdinate T (j-1)+a ≤ cutoffOrdinate T j-h by linarith),
      min_eq_left (show cutoffOrdinate T j ≤ cutoffOrdinate T (j+1)-h-b by linarith),
      sub_sub_cancel]
    exact le_max_left _ _
  · exact le_max_right _ _

/-- Both finite counting inequalities use all N occurrences in the observation window. -/
theorem primeSingletonStarts_bracket {A T a b h : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    ((twoGapLabels T (a+h) (b+h)).card : ℝ) * h ≤ volume.real (primeSingletonStarts A T a b h) ∧
      volume.real (primeSingletonStarts A T a b h) ≤ ((rootedVoidLabels T a b).card : ℝ) * h := by
  classical
  have cardSum (S : Finset ℕ) (hs : S ⊆ Finset.range (Ncount 0 T)) :
      (S.card : ℝ) * h = ∑ j ∈ Finset.range (Ncount 0 T), if j ∈ S then h else 0 := by
    rw [← Finset.sum_filter]
    have e : (Finset.range (Ncount 0 T)).filter (fun j => j ∈ S) = S := by
      ext j
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hj => hs hj
    rw [e]
    simp
  rw [primeSingletonStarts_volume hA hbase ha hb,
    cardSum (twoGapLabels T (a+h) (b+h)) (Finset.filter_subset _ _),
    cardSum (rootedVoidLabels T a b) (Finset.filter_subset _ _)]
  exact ⟨Finset.sum_le_sum fun j _ => slitLength_lower T a b h j,
    Finset.sum_le_sum fun j hj => slitLength_upper hh (Finset.mem_range.mp hj)⟩

/-- Lebesgue length of passing starts, divided by N times the physical slit length. -/
def markedSingletonMean (A T a b h : ℝ) : ℝ :=
  let scale := unfoldingScale T
  volume.real (primeSingletonStarts A T (a/scale) (b/scale) (h/scale)) /
    ((Ncount 0 T : ℝ) * (h/scale))


/-- The finite whole-line void difference, normalized by N times physical
slit width; the raw infinite void measures are never subtracted. -/
def markedVoidDifferenceMean (T a b h : ℝ) : ℝ :=
  volume.real (slitVoidDifferenceStarts T (a/unfoldingScale T) (b/unfoldingScale T)
      (h/unfoldingScale T)) /
    ((Ncount 0 T : ℝ) * (h/unfoldingScale T))

def markedCollisionMean (T a b h : ℝ) : ℝ :=
  volume.real (slitCollisionStarts T (a/unfoldingScale T) (b/unfoldingScale T)
      (h/unfoldingScale T)) /
    ((Ncount 0 T : ℝ) * (h/unfoldingScale T))

theorem markedSingletonMean_exact {A T a b h : ℝ}
    (hA : 0 < A) (hbase : cutoff A = ∅) (hT : 1 < T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    markedSingletonMean A T a b h =
      markedVoidDifferenceMean T a b h - markedCollisionMean T a b h := by
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have he := slitVoidDifference_volume_eq (T := T) hA hbase
    (div_nonneg ha hs.le) (div_nonneg hb hs.le) (div_nonneg hh hs.le)
  dsimp only [markedSingletonMean, markedVoidDifferenceMean, markedCollisionMean]
  rw [he]
  ring

theorem markedCollisionMean_nonneg {T a b h : ℝ} (hT : 1 < T) (hh : 0 ≤ h) :
    0 ≤ markedCollisionMean T a b h := by
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  exact div_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hh hs.le))


theorem markedSingletonMean_bracket {A T a b h : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (hT : 1 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) :
    unfoldedTwoGapSurvival T (a+h) (b+h) ≤ markedSingletonMean A T a b h ∧
      markedSingletonMean A T a b h ≤ unfoldedTwoGapSurvival T a b +
        (boundaryVoidLabels T (a / unfoldingScale T) (b / unfoldingScale T)).card /
          (Ncount 0 T : ℝ) := by
  let s := unfoldingScale T
  have hs : 0 < s := div_pos (Real.log_pos hT) (by positivity)
  have hd := div_pos hh hs
  have H := primeSingletonStarts_bracket (T := T) hA hbase (div_nonneg ha hs.le)
    (div_nonneg hb hs.le) hd.le
  have hn : 0 ≤ (Ncount 0 T : ℝ) * (h/s) := mul_nonneg (Nat.cast_nonneg _) hd.le
  have hl := div_le_div_of_nonneg_right H.1 hn
  have hu := div_le_div_of_nonneg_right H.2 hn
  rw [mul_div_mul_right _ _ hd.ne', ← add_div, ← add_div] at hl
  rw [mul_div_mul_right _ _ hd.ne', rootedVoid_card_exact, Nat.cast_add, add_div] at hu
  exact ⟨hl,hu⟩

/-- The larger outer window bounds survival from below up to two endpoints.
The smaller outer window bounds survival from above. -/
theorem twoGapSurvival_slit_squeeze {A T a b h : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (hT : 1 < T) (hh : 0 < h) (ha : h ≤ a) (hb : h ≤ b) :
    markedSingletonMean A T a b h - 2 / (Ncount 0 T : ℝ) ≤ unfoldedTwoGapSurvival T a b ∧
      unfoldedTwoGapSurvival T a b ≤ markedSingletonMean A T (a-h) (b-h) h := by
  have hu := (markedSingletonMean_bracket hA hbase hT (hh.le.trans ha) (hh.le.trans hb) hh).2
  have he := div_le_div_of_nonneg_right
    (show ((boundaryVoidLabels T (a / unfoldingScale T) (b / unfoldingScale T)).card : ℝ) ≤ 2
      from by exact_mod_cast boundaryVoidLabels_card_le T _ _)
    (Nat.cast_nonneg (Ncount 0 T) : 0 ≤ (Ncount 0 T : ℝ))
  have hl := (markedSingletonMean_bracket hA hbase hT (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) hh).1
  exact ⟨by linarith, by simpa only [sub_add_cancel] using hl⟩

/-- Signed count increment after subtraction of its smooth Riemann--von Mangoldt term. -/
def centeredPrimeIncrement (A u v : ℝ) : ℝ :=
  (primePrefix A v - primePrefix A u) -
    (DyadicZeroWasserstein.countMain v - DyadicZeroWasserstein.countMain u)

private theorem ordinaryMainIncrement_bound {T δ u v R : ℝ} (hT : 1 < T) (hδ : 0 < δ)
    (hR : 0 < R) (hu : δ * T ≤ u) (hv : v ≤ T) (hlen : v - u = R / unfoldingScale T) :
    |DyadicZeroWasserstein.countMain v - DyadicZeroWasserstein.countMain u - R| ≤
      R * (|Real.log δ| + |Real.log (2*Real.pi)|) / Real.log T := by
  have ht := zero_lt_one.trans hT
  have hlog := Real.log_pos hT
  have hs : 0 < unfoldingScale T := div_pos hlog (by positivity)
  have hp := (mul_pos hδ ht).trans_le hu
  have huv : u < v := sub_pos.mp (by rw [hlen]; exact div_pos hR hs)
  obtain ⟨y,hy,hd⟩ := exists_hasDerivAt_eq_slope DyadicZeroWasserstein.countMain
    DyadicZeroWasserstein.slope huv (fun x hx =>
      (DyadicZeroWasserstein.countMain_deriv (hp.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => DyadicZeroWasserstein.countMain_deriv (hp.trans hx.1))
  have mainEq := ((eq_div_iff (sub_pos.mpr huv).ne').mp hd).symm
  rw [hlen] at mainEq
  have hyp := hp.trans hy.1
  have low := Real.log_le_log (mul_pos hδ ht) (hu.trans hy.1.le)
  rw [Real.log_mul hδ.ne' ht.ne'] at low
  have high := Real.log_le_log hyp (hy.2.le.trans hv)
  have hx : |Real.log (y/(2*Real.pi)) - Real.log T| ≤ |Real.log δ| + |Real.log (2*Real.pi)| := by
    rw [Real.log_div hyp.ne' (by positivity : 2*Real.pi ≠ 0)]
    exact abs_le.mpr
      ⟨by linarith only [low, neg_abs_le (Real.log δ), le_abs_self (Real.log (2*Real.pi))],
       by linarith only [high, neg_abs_le (Real.log (2*Real.pi)), abs_nonneg (Real.log δ)]⟩
  have eqn : DyadicZeroWasserstein.countMain v - DyadicZeroWasserstein.countMain u - R =
      R * (Real.log (y/(2*Real.pi)) - Real.log T) / Real.log T := by
    rw [mainEq]
    unfold DyadicZeroWasserstein.slope unfoldingScale
    field_simp [hlog.ne', Real.pi_ne_zero]
  rw [eqn, abs_div, abs_mul, abs_of_pos hR, abs_of_pos hlog]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hR.le) hlog.le

private theorem one_of_halfInteger {n : ℕ} {z : ℝ} (hz : |z - (n : ℝ)| < 1 / 2) :
    |z-1| < 1 / 2 ↔ n = 1 := by
  constructor
  · intro h
    by_contra hn
    rcases (show n = 0 ∨ 2 ≤ n by omega) with e | e
    · subst n
      norm_num at hz
      linarith [(abs_lt.mp h).1, (abs_lt.mp hz).2]
    · have htwo : (2 : ℝ) ≤ n := by exact_mod_cast e
      linarith [(abs_lt.mp h).2, (abs_lt.mp hz).1]
  · rintro rfl
    simpa using hz

/-- At every ordinary bulk height, replacing the main increment by the nominal
unfolded length eventually preserves the integer test exactly. -/
theorem eventually_centered_increment_one {A δ R : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (hδ : 0 < δ) (hR : 0 < R) :
    ∀ᶠ T : ℝ in atTop, ∀ u v : ℝ, δ * T ≤ u → v ≤ T → v - u = R / unfoldingScale T →
      (primePrefix A v - primePrefix A u = 1 ↔ |R + centeredPrimeIncrement A u v - 1| < 1 / 2) := by
  have rate := Real.tendsto_log_atTop.const_div_atTop (R * (|Real.log δ| + |Real.log (2*Real.pi)|))
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    rate.eventually_lt_const (by norm_num : 0 < (1 / 2 : ℝ))]
    with T hT hsmall u v hu hv hlen
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have huv : u ≤ v := sub_nonneg.mp (by rw [hlen]; exact (div_pos hR hs).le)
  let n := Ncount 0 v - Ncount 0 u
  have hcount : primePrefix A v - primePrefix A u = (n : ℝ) := by
    simp only [primePrefix_eq_count hA hbase, n, Nat.cast_sub (Ncount_mono le_rfl huv)]
  have hmain := (ordinaryMainIncrement_bound hT hδ hR hu hv hlen).trans_lt hsmall
  have hclose : |R + centeredPrimeIncrement A u v - (n : ℝ)| < 1 / 2 := by
    unfold centeredPrimeIncrement
    rw [hcount, show R + (n - (DyadicZeroWasserstein.countMain v -
        DyadicZeroWasserstein.countMain u)) - (n : ℝ) =
        -(DyadicZeroWasserstein.countMain v - DyadicZeroWasserstein.countMain u - R) by ring,
      abs_neg]
    exact hmain
  rw [one_of_halfInteger hclose, hcount]
  exact_mod_cast (Iff.rfl : n = 1 ↔ n = 1)

/-- A bounded joint test on two centered contour increments, holding
simultaneously for all starts whose enclosing window stays in the bulk. -/
theorem eventually_primeSingletonStarts_centered {A δ a b h : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ,
      δ * T ≤ t - a / unfoldingScale T → t + h / unfoldingScale T + b / unfoldingScale T ≤ T →
      (t ∈ primeSingletonStarts A T (a / unfoldingScale T) (b / unfoldingScale T)
          (h / unfoldingScale T) ↔
        |h + centeredPrimeIncrement A t (t + h / unfoldingScale T) - 1| < 1 / 2 ∧
        |(a+b+h) + centeredPrimeIncrement A (t-a / unfoldingScale T)
          (t+h / unfoldingScale T+b / unfoldingScale T) - 1| < 1 / 2) := by
  filter_upwards [eventually_centered_increment_one hA hbase hδ hh,
    eventually_centered_increment_one hA hbase hδ (show 0 < a+b+h by linarith),
    eventually_gt_atTop (1 : ℝ)] with T hin hout hT t hl hr
  let s := unfoldingScale T
  have hs : 0 < s := div_pos (Real.log_pos hT) (by positivity)
  have wa := div_nonneg ha hs.le
  have wb := div_nonneg hb hs.le
  have wh := div_nonneg hh.le hs.le
  change (primePrefix A (min T (t+h/s)) - primePrefix A (min T t) = 1 ∧
    primePrefix A (min T (t+h/s+b/s)) - primePrefix A (min T (t-a/s)) = 1) ↔ _
  change δ * T ≤ t-a/s at hl
  change t+h/s+b/s ≤ T at hr
  rw [min_eq_right (by linarith : t+h/s ≤ T), min_eq_right (by linarith : t ≤ T),
    min_eq_right hr, min_eq_right (by linarith : t-a/s ≤ T)]
  apply and_congr
  · exact hin t (t+h/s) (by linarith) (by linarith) (by ring)
  · exact hout (t-a/s) (t+h/s+b/s) hl hr (by ring)

/-- Use rational slit widths at rational flanks. -/
def slitWidth (a b : ℝ) (n : ℕ) : ℝ := min a b / ((n : ℝ) + 1)

private theorem slitWidth_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < slitWidth a b n ∧ slitWidth a b n ≤ min a b := by
  have hd : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨div_pos (lt_min ha hb) hd, (div_le_iff₀ hd).mpr ?_⟩
  exact le_mul_of_one_le_right (le_min ha.le hb.le) (by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith)

private theorem slitWidth_tendsto (a b : ℝ) : Tendsto (slitWidth a b) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)) h₀
  exact h.const_div_atTop (min a b)

/-- Two one-sided arithmetic comparisons for the bounded ordinary-height test.
The inner slit has the same length in the two comparisons. -/
def MarkedSlitComparison (A a b h : ℝ) : Prop :=
  (∀ z : ℝ, z < palmTwoGapVoid (a+h) (b+h) →
    ∀ᶠ T : ℝ in atTop, z < markedSingletonMean A T a b h) ∧
  (∀ z : ℝ, palmTwoGapVoid (a-h) (b-h) < z →
    ∀ᶠ T : ℝ in atTop, markedSingletonMean A T (a-h) (b-h) h < z)

private theorem shrinking_slit_model {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => palmTwoGapVoid (a + slitWidth a b n) (b + slitWidth a b n))
      atTop (𝓝 (palmTwoGapVoid a b)) ∧
    Tendsto (fun n => palmTwoGapVoid (a - slitWidth a b n) (b - slitWidth a b n))
      atTop (𝓝 (palmTwoGapVoid a b)) := by
  let h := slitWidth a b
  have hw := slitWidth_tendsto a b
  have ca : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have cb : Tendsto (fun _ : ℕ => b) atTop (𝓝 b) := tendsto_const_nhds
  have ep : Tendsto (fun n => Real.exp ((a+h n)+(b+h n))) atTop (𝓝 (Real.exp (a+b))) := by
    apply Real.continuous_exp.continuousAt.tendsto.comp
    simpa only [add_zero] using (ca.add hw).add (cb.add hw)
  have em : Tendsto (fun n => Real.exp ((a-h n)+(b-h n))) atTop (𝓝 (Real.exp (a+b))) := by
    apply Real.continuous_exp.continuousAt.tendsto.comp
    simpa only [sub_zero] using (ca.sub hw).add (cb.sub hw)
  have base : Tendsto (fun _ : ℕ => Real.exp (a+b)) atTop (𝓝 (Real.exp (a+b))) :=
    tendsto_const_nhds
  have plus : Tendsto (fun n => Real.exp ((a+h n)+(b+h n)) - Real.exp (a+b)) atTop (𝓝 0) := by
    simpa only [sub_self] using ep.sub base
  have minus : Tendsto (fun n => Real.exp (a+b) - Real.exp ((a-h n)+(b-h n))) atTop (𝓝 0) := by
    simpa only [sub_self] using base.sub em
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [plus.eventually_lt_const he] with n hn
    have hpos : 0 < h n := (slitWidth_bounds ha hb n).1
    rw [Real.dist_eq]
    exact (palmTwoGapVoid_nested_modulus ha.le hb.le (le_add_of_nonneg_right hpos.le)
      (le_add_of_nonneg_right hpos.le)).trans_lt hn
  · apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [minus.eventually_lt_const he] with n hn
    obtain ⟨hpos, hbd⟩ := slitWidth_bounds ha hb n
    have h₁ := hbd.trans (min_le_left a b)
    have h₂ := hbd.trans (min_le_right a b)
    rw [Real.dist_eq, abs_sub_comm]
    exact (palmTwoGapVoid_nested_modulus (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
      (sub_le_self _ hpos.le) (sub_le_self _ hpos.le)).trans_lt hn

/-- The direct two-gap criterion uses only a pair of bounded Janossy tests at
each sufficiently small slit along a fixed mesh. The height limit is taken first. -/
theorem twoGapSurvival_of_markedSlits {A a b : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ᶠ n : ℕ in atTop, MarkedSlitComparison A a b (slitWidth a b n)) :
    Tendsto (fun T : ℝ => unfoldedTwoGapSurvival T a b) atTop (𝓝 (palmTwoGapVoid a b)) := by
  obtain ⟨hp,hm⟩ := shrinking_slit_model ha hb
  apply tendsto_order.2
  constructor
  · intro z hz
    obtain ⟨y,hzy,hyd⟩ := exists_between hz
    obtain ⟨n, hn, hc'⟩ := ((hp.eventually_const_lt hyd).and hc).exists
    obtain ⟨hpos,hbd⟩ := slitWidth_bounds ha hb n
    filter_upwards [hc'.1 y hn, two_div_count_tendsto.eventually_lt_const (sub_pos.mpr hzy),
      eventually_gt_atTop (1 : ℝ)] with T hj he hT
    have hs := (twoGapSurvival_slit_squeeze hA hbase hT hpos
      (hbd.trans (min_le_left _ _)) (hbd.trans (min_le_right _ _))).1
    linarith
  · intro z hz
    obtain ⟨n, hn, hc'⟩ := ((hm.eventually_lt_const hz).and hc).exists
    obtain ⟨hpos,hbd⟩ := slitWidth_bounds ha hb n
    filter_upwards [hc'.2 z hn, eventually_gt_atTop (1 : ℝ)] with T hj hT
    exact ((twoGapSurvival_slit_squeeze hA hbase hT hpos
      (hbd.trans (min_le_left _ _)) (hbd.trans (min_le_right _ _))).2).trans_lt hj


/-- A disconnected-void comparison with vanishing slack suffices. The third
bound is the actual collision remainder, not an HMH assumption. The height
limit is taken first for each fixed slit in the mesh. -/
theorem twoGapSurvival_of_voidDifference_bounds {A a b : ℝ}
    (hA : 0 < A) (hbase : cutoff A = ∅) (ha : 0 < a) (hb : 0 < b)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ᶠ n : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      palmTwoGapVoid (a + slitWidth a b n) (b + slitWidth a b n) - e n ≤
        markedVoidDifferenceMean T a b (slitWidth a b n) ∧
      markedVoidDifferenceMean T (a - slitWidth a b n) (b - slitWidth a b n)
          (slitWidth a b n) ≤
        palmTwoGapVoid (a - slitWidth a b n) (b - slitWidth a b n) + e n ∧
      markedCollisionMean T a b (slitWidth a b n) ≤ e n) :
    Tendsto (fun T : ℝ => unfoldedTwoGapSurvival T a b) atTop
      (𝓝 (palmTwoGapVoid a b)) := by
  obtain ⟨hp, hm⟩ := shrinking_slit_model ha hb
  have hp' : Tendsto (fun n =>
      palmTwoGapVoid (a + slitWidth a b n) (b + slitWidth a b n) - 2 * e n)
      atTop (𝓝 (palmTwoGapVoid a b)) := by
    simpa only [mul_zero, sub_zero] using hp.sub (he.const_mul 2)
  have hm' : Tendsto (fun n =>
      palmTwoGapVoid (a - slitWidth a b n) (b - slitWidth a b n) + e n)
      atTop (𝓝 (palmTwoGapVoid a b)) := by
    simpa only [add_zero] using hm.add he
  apply tendsto_order.2
  constructor
  · intro z hz
    obtain ⟨y,hzy,hyd⟩ := exists_between hz
    obtain ⟨n,hn,hc'⟩ := ((hp'.eventually_const_lt hyd).and hc).exists
    obtain ⟨hpos,hbd⟩ := slitWidth_bounds ha hb n
    filter_upwards [hc', two_div_count_tendsto.eventually_lt_const (sub_pos.mpr hzy),
      eventually_gt_atTop (1 : ℝ)] with T hbounds herr hT
    have hs := (twoGapSurvival_slit_squeeze hA hbase hT hpos
      (hbd.trans (min_le_left _ _)) (hbd.trans (min_le_right _ _))).1
    have hj := markedSingletonMean_exact hA hbase hT ha.le hb.le hpos.le
    linarith only [hn, hbounds.1, hbounds.2.2, hs, hj, herr]
  · intro z hz
    obtain ⟨n,hn,hc'⟩ := ((hm'.eventually_lt_const hz).and hc).exists
    obtain ⟨hpos,hbd⟩ := slitWidth_bounds ha hb n
    have h₁ := hbd.trans (min_le_left a b)
    have h₂ := hbd.trans (min_le_right a b)
    filter_upwards [hc', eventually_gt_atTop (1 : ℝ)] with T hbounds hT
    have hs := (twoGapSurvival_slit_squeeze hA hbase hT hpos h₁ h₂).2
    have hj := markedSingletonMean_exact hA hbase hT
      (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂) hpos.le
    have hr := markedCollisionMean_nonneg (a := a-slitWidth a b n)
      (b := b-slitWidth a b n) hT hpos.le
    linarith only [hn, hbounds.2.1, hs, hj, hr]


/-- Unit flanks use the ordinary-height enclosing windows of widths 2+h and 2-h. -/
theorem unitTwoGapSurvival_of_markedSlits {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (hc : ∀ᶠ n : ℕ in atTop, MarkedSlitComparison A 1 1 (1 / ((n : ℝ) + 1))) :
    Tendsto (fun T : ℝ => unfoldedTwoGapSurvival T 1 1) atTop (𝓝 (palmTwoGapVoid 1 1)) := by
  apply twoGapSurvival_of_markedSlits hA hbase zero_lt_one zero_lt_one
  simpa [slitWidth] using hc

/-- For each rational rectangle all widths in the hypothesis are rational, including the slit. -/
theorem rationalTwoGapSurvival_of_markedSlits {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (a b : ℚ) (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ᶠ n : ℕ in atTop, MarkedSlitComparison A (a : ℝ) (b : ℝ)
      (((min a b / ((n : ℚ) + 1)) : ℚ) : ℝ)) :
    Tendsto (fun T : ℝ => unfoldedTwoGapSurvival T (a : ℝ) (b : ℝ)) atTop
      (𝓝 (palmTwoGapVoid (a : ℝ) (b : ℝ))) := by
  apply twoGapSurvival_of_markedSlits hA hbase (by exact_mod_cast ha) (by exact_mod_cast hb)
  simpa [slitWidth] using hc

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.primeSingletonStarts_volume'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeSingletonStarts_volume
/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.truncatedSingletonStarts_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms truncatedSingletonStarts_eq
/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.twoGapSurvival_slit_squeeze'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoGapSurvival_slit_squeeze
/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.eventually_primeSingletonStarts_centered'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_primeSingletonStarts_centered
/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.twoGapSurvival_of_markedSlits'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoGapSurvival_of_markedSlits
/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.unitTwoGapSurvival_of_markedSlits'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unitTwoGapSurvival_of_markedSlits
/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.rationalTwoGapSurvival_of_markedSlits'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalTwoGapSurvival_of_markedSlits

#print axioms singleton_indicator_eq_void_sub_collision
#print axioms integral_centralSlitChoose
#print axioms slitVoidDifference_volume_eq
#print axioms slitCollision_volume_le_pairs
#print axioms slitCollision_volume_le_occupancyDeficit
#print axioms markedSingletonMean_exact
#print axioms twoGapSurvival_of_voidDifference_bounds

end RiemannResearch.Analysis.PrimeCountingWindow
