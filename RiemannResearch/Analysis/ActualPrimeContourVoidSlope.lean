import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.ActualConsecutiveGapWindows

/-!
# The translated void probability of the signed prime count

A uniform starting height in the observation interval contributes only if its
whole forward window fits inside. The length of the starts with a flat signed
prefix is the sum of the positive parts of gap minus width, including the
initial and terminal segments. Its right slope counts the gaps strictly
larger than the prescribed width. All labels are kept at a repeated height.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology BigOperators

namespace RiemannResearch.ZeroOrdinateStopLoss

/-- The strict tail count gives the exact right secant in a sufficiently
short interval. Gap lengths equal to the strike contribute zero. -/
theorem stopLossSum_eventually_right_secant {ι : Type*} (I : Finset ι)
    (g : ι → ℝ) (s : ℝ) :
    ∀ᶠ u in 𝓝[>] s, (stopLossSum I g u - stopLossSum I g s) / (u-s) =
      -(((I.filter (fun i => s < g i)).card : ℕ) : ℝ) := by
  classical
  have hkeep : ∀ᶠ u in 𝓝[>] s, ∀ i ∈ I, s < g i → u < g i := by
    apply (Filter.eventually_all_finset I).mpr
    intro i hi
    by_cases h : s < g i
    · exact ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).mono
        (fun _ hu _ => hu)
    · exact Eventually.of_forall (fun _ hi => (h hi).elim)
  filter_upwards [hkeep, self_mem_nhdsWithin] with u hkeep hu
  have hu' : s < u := hu
  have hrow (i : ι) (hi : i ∈ I) :
      max (g i-u) 0 - max (g i-s) 0 =
        (s-u) * (if s < g i then (1:ℝ) else 0) := by
    by_cases h : s < g i
    · rw [if_pos h, max_eq_left (sub_nonneg.mpr (hkeep i hi h).le),
        max_eq_left (sub_nonneg.mpr h.le), mul_one]
      ring
    · have hg := le_of_not_gt h
      rw [if_neg h, max_eq_right (sub_nonpos.mpr (hg.trans hu'.le)),
        max_eq_right (sub_nonpos.mpr hg)]
      ring
  have hs := Finset.sum_congr rfl hrow
  rw [← Finset.mul_sum, Finset.sum_boole] at hs
  unfold stopLossSum
  rw [← Finset.sum_sub_distrib, hs]
  apply (div_eq_iff (sub_ne_zero.mpr hu'.ne')).mpr
  ring

/-- Right derivative of the finite gap stop-loss, in difference-quotient form. -/
theorem stopLossSum_tendsto_right_slope {ι : Type*} (I : Finset ι)
    (g : ι → ℝ) (s : ℝ) :
    Tendsto (fun u => (stopLossSum I g u - stopLossSum I g s)/(u-s))
      (𝓝[>] s) (𝓝 (-(((I.filter (fun i => s < g i)).card : ℕ) : ℝ))) :=
  tendsto_const_nhds.congr' ((stopLossSum_eventually_right_secant I g s).mono fun _ hu => hu.symm)

end RiemannResearch.ZeroOrdinateStopLoss

namespace RiemannResearch.Analysis.ActualZeroOrdinate

open RiemannResearch.ZeroOrdinateStopLoss Zeta23

/-- Left endpoints for consecutive cutoffs with the initial segment from zero. -/
def augmentedGapStart (T : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => cutoffOrdinate T i

/-- Right endpoint number i is the i-th ordinate, including the padded T
at i = N(T). This gives N(T)+1 linear gaps and preserves all repetitions. -/
def augmentedCutoffGap (T : ℝ) (i : ℕ) : ℝ :=
  cutoffOrdinate T i - augmentedGapStart T i

def augmentedCutoffEmptyStarts (T L : ℝ) : Set ℝ :=
  ⋃ i ∈ Finset.range (Ncount 0 T + 1),
    emptyStartsInGap (augmentedGapStart T i) (cutoffOrdinate T i) L

theorem augmentedCutoffEmptyStarts_eq_head_union (T s : ℝ) :
    augmentedCutoffEmptyStarts T s =
      emptyStartsInGap 0 (cutoffOrdinate T 0) s ∪ cutoffEmptyStarts T s := by
  ext t
  simp only [augmentedCutoffEmptyStarts, cutoffEmptyStarts, Set.mem_union,
    Set.mem_iUnion, exists_prop, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, ht⟩
    cases i with
    | zero => exact Or.inl ht
    | succ j => exact Or.inr ⟨j, by omega, ht⟩
  · rintro (ht | ⟨i, hi, ht⟩)
    · exact ⟨0, by omega, ht⟩
    · exact ⟨i + 1, by omega, ht⟩

private theorem augmented_gap_order (T : ℝ) {i j : ℕ} (h : i < j) :
    cutoffOrdinate T i ≤ augmentedGapStart T j := by
  cases j with
  | zero => omega
  | succ j => exact cutoffOrdinate_monotone T (Nat.le_of_lt_succ h)

theorem volume_real_augmentedCutoffEmptyStarts (T : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (augmentedCutoffEmptyStarts T s) =
      stopLossSum (Finset.range (Ncount 0 T + 1)) (augmentedCutoffGap T) s := by
  apply volume_real_emptyStarts_eq_stopLossSum _ _ _ hs
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro t hti htj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (lt_irrefl t) (hti.2.trans ((augmented_gap_order T h).trans_lt htj.1))
  · exact (lt_irrefl t) (htj.2.trans ((augmented_gap_order T h).trans_lt hti.1))

/-- For a uniformly chosen starting position on [0,T], the probability that
the whole window lies in a single gap equals the empty-start length divided
by T. Its right
difference quotient is exactly minus the count of gaps above the strike
per unit physical length. Both boundary gaps are retained. -/
theorem augmentedCutoffVoid_rightSlope {T s : ℝ} (hT : 0 < T) (hs : 0 ≤ s) :
    Tendsto (fun u =>
        (volume.real (augmentedCutoffEmptyStarts T u)/T -
         volume.real (augmentedCutoffEmptyStarts T s)/T)/(u-s)) (𝓝[>] s)
      (𝓝 (-((((Finset.range (Ncount 0 T+1)).filter
        (fun i => s < augmentedCutoffGap T i)).card : ℕ) : ℝ) / T)) := by
  have h := (stopLossSum_tendsto_right_slope (Finset.range (Ncount 0 T+1))
    (augmentedCutoffGap T) s).div_const T
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : s < u := hu
  rw [volume_real_augmentedCutoffEmptyStarts T hs,
    volume_real_augmentedCutoffEmptyStarts T (hs.trans hu'.le)]
  field_simp [hT.ne', sub_ne_zero.mpr hu'.ne']

end RiemannResearch.Analysis.ActualZeroOrdinate

open Filter Set MeasureTheory Zeta23
open scoped Topology
open RiemannResearch.ZeroOrdinateStopLoss

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate

private theorem prefixCount_le_at_cutoff {T b : ℝ} (hb : b ≤ T) :
    Ncount 0 b ≤ Ncount 0 T := by
  have h := cutoffPrefixCount_eq T b
  rw [min_eq_right hb] at h
  rw [← h]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)

/-- A flat signed prefix on the closed right endpoint means that every genuine
label strictly above the start is also strictly above the end of the window. -/
theorem primePrefix_flat_iff_no_label {A T t h : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (ht : 0 ≤ t) (hh : 0 ≤ h) (hb : t + h ≤ T) :
    primePrefix A (t + h) = primePrefix A t ↔
      ∀ i, i < Ncount 0 T → t < cutoffOrdinate T i → t + h < cutoffOrdinate T i := by
  have htb : t ≤ t + h := le_add_of_nonneg_right hh
  have hc : Ncount 0 t ≤ Ncount 0 (t + h) := by
    rw [Ncount_add ht htb]
    omega
  have hlo (i : ℕ) (hi : i < Ncount 0 T) :
      cutoffOrdinate T i ≤ t ↔ i < Ncount 0 t := by
    simpa only [min_eq_right (htb.trans hb)] using
      (cutoffOrdinate_le_iff_lt_Ncount (b := t) hi)
  have hhi (i : ℕ) (hi : i < Ncount 0 T) :
      cutoffOrdinate T i ≤ t + h ↔ i < Ncount 0 (t + h) := by
    simpa only [min_eq_right hb] using (cutoffOrdinate_le_iff_lt_Ncount (b := t + h) hi)
  rw [primePrefix_eq_count hA hbase, primePrefix_eq_count hA hbase, Nat.cast_inj]
  constructor
  · intro he i hi ht'
    apply lt_of_not_ge
    intro hu
    have h := (hhi i hi).mp hu
    rw [he] at h
    exact ht'.not_ge ((hlo i hi).mpr h)
  · intro H
    by_contra! hne
    have hlt : Ncount 0 t < Ncount 0 (t + h) := by omega
    have hi := hlt.trans_le (prefixCount_le_at_cutoff hb)
    have hx : t < cutoffOrdinate T (Ncount 0 t) :=
      lt_of_not_ge fun h => (lt_irrefl _) ((hlo _ hi).mp h)
    exact (H _ hi hx).not_ge ((hhi _ hi).mpr hlt)

/-- Up to finitely many start heights, the flat signed contour windows are
the geometric empty starts, including the initial and terminal segments.
The observation is restricted to windows contained in the height interval. -/
theorem primePrefix_flat_starts_ae {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (T : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    {t : ℝ | t ∈ Ioo 0 (T - h) ∧ primePrefix A (t + h) = primePrefix A t}
      =ᵐ[volume] ((emptyStartsInGap 0 (cutoffOrdinate T 0) h ∪ cutoffEmptyStarts T h) : Set ℝ) := by
  have hne : ∀ᵐ t : ℝ, ∀ i : ℕ, t ≠ cutoffOrdinate T i :=
    ae_all_iff.mpr fun i => volume.ae_ne _
  filter_upwards [hne] with t hne
  apply propext
  constructor
  · rintro ⟨ht, hp⟩
    have hub : t + h < T := (lt_sub_iff_add_lt).mp ht.2
    have hlow : t ≤ T := (le_add_of_nonneg_right hh).trans hub.le
    have H := (primePrefix_flat_iff_no_label hA hbase ht.1.le hh hub.le).mp hp
    let n := Ncount 0 t
    have hn : n ≤ Ncount 0 T := prefixCount_le_at_cutoff hlow
    have hnext : t + h < cutoffOrdinate T n := by
      by_cases hi : n < Ncount 0 T
      · apply H n hi
        apply lt_of_not_ge
        intro hz
        have hz' := (cutoffOrdinate_le_iff_lt_Ncount (b := t) hi).mp hz
        rw [min_eq_right hlow] at hz'
        exact (lt_irrefl n) hz'
      · rw [cutoffOrdinate_of_count_le (Nat.le_of_not_gt hi)]
        exact hub
    cases e : n with
    | zero =>
      exact Or.inl ⟨ht.1, e ▸ hnext⟩
    | succ i =>
      have hi : i < Ncount 0 T := by omega
      have hi' : i < Ncount 0 t := by change i < n; omega
      have hz := (cutoffOrdinate_le_iff_lt_Ncount (b := t) hi).mpr
        (by simpa only [min_eq_right hlow] using hi')
      apply Or.inr
      simp only [cutoffEmptyStarts, Set.mem_iUnion, exists_prop]
      exact ⟨i, Finset.mem_range.mpr hi,
        lt_of_le_of_ne hz (Ne.symm (hne i)), e ▸ hnext⟩
  · rintro (hhead | hbody)
    · obtain ⟨ht,hu⟩ := hhead
      have hub := hu.trans_le (cutoffOrdinate_le T 0)
      refine ⟨⟨ht, (lt_sub_iff_add_lt).mpr hub⟩,
        (primePrefix_flat_iff_no_label hA hbase ht.le hh hub.le).mpr ?_⟩
      intro i _ _
      exact hu.trans_le (cutoffOrdinate_monotone T (Nat.zero_le i))
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hbody
      obtain ⟨hi,ht,hu⟩ := Set.mem_iUnion.mp hi
      have hi' := Finset.mem_range.mp hi
      have ht' := (cutoffOrdinate_bounds (T := T) hi').1.trans ht
      have hub := hu.trans_le (cutoffOrdinate_le T (i+1))
      refine ⟨⟨ht', (lt_sub_iff_add_lt).mpr hub⟩,
        (primePrefix_flat_iff_no_label hA hbase ht'.le hh hub.le).mpr ?_⟩
      intro j _ hj
      have hij : i < j := by
        by_contra! hle
        exact hj.not_ge ((cutoffOrdinate_monotone T hle).trans ht.le)
      exact hu.trans_le (cutoffOrdinate_monotone T (Nat.succ_le_of_lt hij))

/-- Empty-window probability for a uniform starting location in [0,T],
with both ends of the window required to stay inside [0,T]. -/
def primeVoidFraction (A T h : ℝ) : ℝ :=
  volume.real {t : ℝ | t ∈ Ioo 0 (T - h) ∧ primePrefix A (t + h) = primePrefix A t} / T

theorem primeVoidFraction_eq_augmented {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (T : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    primeVoidFraction A T h = volume.real (augmentedCutoffEmptyStarts T h) / T := by
  unfold primeVoidFraction
  rw [augmentedCutoffEmptyStarts_eq_head_union]
  unfold Measure.real
  exact congrArg (fun z : ENNReal => z.toReal / T)
    (measure_congr (primePrefix_flat_starts_ae hA hbase T hh))

/-- The right slope of the actual contour void probability counts gaps
strictly larger than the window, retaining the two boundary segments. -/
theorem primeVoidFraction_rightSlope {A T h : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (hT : 0 < T) (hh : 0 ≤ h) :
    Tendsto (fun u => (primeVoidFraction A T u - primeVoidFraction A T h) / (u-h))
      (𝓝[>] h) (𝓝 (-((((Finset.range (Ncount 0 T+1)).filter
        (fun i => h < augmentedCutoffGap T i)).card : ℕ) : ℝ) / T)) := by
  apply (augmentedCutoffVoid_rightSlope hT hh).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : h < u := hu
  rw [primeVoidFraction_eq_augmented hA hbase T hh,
    primeVoidFraction_eq_augmented hA hbase T (hh.trans hu'.le)]

#print axioms primeVoidFraction_rightSlope

end RiemannResearch.Analysis.PrimeCountingWindow
