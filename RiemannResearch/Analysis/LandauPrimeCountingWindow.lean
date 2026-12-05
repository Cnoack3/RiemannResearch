import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import RiemannResearch.Analysis.ActualZeroWindowDiscrepancy

/-!
# Actual ordinate ties from translated prime-contour counts

At frequency zero the Landau rectangle counts every occurrence below its upper
edge. Its right limit fixes the convention at a zero. Taking two such prefixes
gives the interval count, including the clipping at the observation height.
The factorial window integral has a nonnegative triangular remainder, and its
minimum over positive physical widths below the first zero is the tie count.
-/

noncomputable section

open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow

open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance
open ActualZeroCollisionCertificate OrdinateCollisionCertificate

/-- Right-continuous arithmetic prefix from the complete signed Landau rectangle. -/
def primePrefix (A t : ℝ) : ℝ :=
  if t < A then 0 else limUnder (𝓝[>] t) (fun s => (primeRectangleAmplitude A s 0).re)

/-- Inclusive complex prefix at one fixed frequency, evaluated from regular contours
immediately to the right even when the endpoint is a zero ordinate. -/
def markedPrimePrefix (A t u : ℝ) : ℂ :=
  if t < A then 0 else limUnder (𝓝[>] t) (fun s => primeRectangleAmplitude A s u)

/-- Immediately above the inclusive height the prefix is constant, and every positive
upper edge in this interval is regular. -/
theorem exists_right_gap (t : ℝ) :
    ∃ b : ℝ, t < b ∧ ∀ s ∈ Ioo t b, cutoff s = cutoff t ∧
      (0 < s → ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ s) := by
  classical
  let H := insert (t + 1) (((cutoff (t+1)).image Complex.im).filter (t < ·))
  have hn : H.Nonempty := Finset.insert_nonempty _ _
  let b := H.min' hn
  have hb : t < b := by
    rcases Finset.mem_insert.mp (Finset.min'_mem H hn) with h | h
    · change t < H.min' hn
      rw [h]
      linarith
    · exact (Finset.mem_filter.mp h).2
  have hb' : b ≤ t+1 := Finset.min'_le H _ (Finset.mem_insert_self _ _)
  refine ⟨b, hb, ?_⟩
  intro s hs
  have upper (ρ : ℂ) (hz : IsNontrivialZero ρ) (hp : 0 < ρ.im) (hle : ρ.im ≤ s) :
      ρ.im ≤ t := by
    by_contra! h
    have hm : ρ ∈ cutoff (t+1) := mem_cutoff.mpr ⟨hz, hp, hle.trans (hs.2.le.trans hb')⟩
    have hmem : ρ.im ∈ H := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ρ, hm, rfl⟩, h⟩)
    exact (not_lt_of_ge (Finset.min'_le H _ hmem)) (hle.trans_lt hs.2)
  constructor
  · ext ρ
    simp only [mem_cutoff]
    exact ⟨fun ⟨hz,hp,hl⟩ => ⟨hz,hp,upper ρ hz hp hl⟩,
      fun ⟨hz,hp,hl⟩ => ⟨hz,hp,hl.trans hs.1.le⟩⟩
  · intro hp ρ hz he
    have h := upper ρ hz (he ▸ hp) he.le
    linarith only [he, h, hs.1]

/-- Regular contours on a one-sided neighborhood give the inclusive signed
residue sum, simultaneously retaining every zero at the queried ordinate. -/
theorem eventually_primeRectangle_eq_marked_right {A t : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (ht : A ≤ t) (u : ℝ) :
    ∀ᶠ s in 𝓝[>] t, primeRectangleAmplitude A s u = landauSum t u := by
  obtain ⟨b,hb,hgap⟩ := exists_right_gap t
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with s hs hsb
  have hts : t < s := hs
  obtain ⟨hcut,hreg⟩ := hgap s ⟨hts,hsb⟩
  have hAs := ht.trans hts.le
  rw [primeRectangleAmplitude_eq_raw hA hAs hbase (hreg (hA.trans_le hAs)) u]
  simp only [landauSum, sum, hcut]

/-- The right-hand contour limit recovers the signed Landau prefix at every height. -/
theorem markedPrimePrefix_eq_landauSum {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (t u : ℝ) : markedPrimePrefix A t u = landauSum t u := by
  classical
  by_cases ht : t < A
  · have hcut : cutoff t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro ρ hm
      obtain ⟨hz,hp,hl⟩ := mem_cutoff.mp hm
      have hm' : ρ ∈ cutoff A := mem_cutoff.mpr ⟨hz,hp,hl.trans ht.le⟩
      simp [hbase] at hm'
    simp [markedPrimePrefix, ht, landauSum, sum, hcut]
  · rw [markedPrimePrefix, if_neg ht]
    have hev := eventually_primeRectangle_eq_marked_right hA hbase (le_of_not_gt ht) u
    have hlim : Tendsto (fun s => primeRectangleAmplitude A s u) (𝓝[>] t)
        (𝓝 (landauSum t u)) := tendsto_const_nhds.congr' (hev.mono (fun _ h => h.symm))
    exact hlim.limUnder_eq

/-- Just to the right of a query height, the signed rectangle equals its
inclusive zero count. This pointwise property also holds at a zero. -/
theorem eventually_primeRectangle_eq_count_right {A t : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (ht : A ≤ t) :
    ∀ᶠ s in 𝓝[>] t, (primeRectangleAmplitude A s 0).re = (Ncount 0 t : ℝ) := by
  filter_upwards [eventually_primeRectangle_eq_marked_right hA hbase ht 0] with s hs
  rw [hs]
  simp [landauSum]

/-- Includes a zero at the upper endpoint and retains its full multiplicity. -/
theorem primePrefix_eq_count {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅) (t : ℝ) :
    primePrefix A t = (Ncount 0 t : ℝ) := by
  classical
  by_cases ht : t < A
  · have hcut : cutoff t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro ρ hm
      obtain ⟨hz,hp,hl⟩ := mem_cutoff.mp hm
      have hm' : ρ ∈ cutoff A := mem_cutoff.mpr ⟨hz,hp,hl.trans ht.le⟩
      simp [hbase] at hm'
    simp [primePrefix, ht, count_eq_sum, hcut]
  · rw [primePrefix, if_neg ht]
    have hev := eventually_primeRectangle_eq_count_right hA hbase (le_of_not_gt ht)
    have hlim : Tendsto (fun s => (primeRectangleAmplitude A s 0).re) (𝓝[>] t)
        (𝓝 (Ncount 0 t : ℝ)) := tendsto_const_nhds.congr' (hev.mono (fun _ h => h.symm))
    exact hlim.limUnder_eq

/-- At frequency zero the inclusive complex prefix specializes to counting copies. -/
theorem markedPrimePrefix_zero {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅) (t : ℝ) :
    markedPrimePrefix A t 0 = (primePrefix A t : ℂ) := by
  rw [markedPrimePrefix_eq_landauSum hA hbase, primePrefix_eq_count hA hbase]
  simp [landauSum]

/-- Arithmetic count in the translated interval, clipped at the observation height. -/
def primeWindow (A T h t : ℝ) : ℝ :=
  if t ∈ Ioc 0 T then primePrefix A (min T (t+h)) - primePrefix A t else 0

theorem primeWindow_eq_actual_ae {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (T : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ∀ᵐ t : ℝ, primeWindow A T h t = actualWindowCount T h t := by
  filter_upwards [ae_actualWindowCount_eq_count_min T h] with t hw
  by_cases ht : t ∈ Ioc 0 T
  · rw [primeWindow, if_pos ht, primePrefix_eq_count hA hbase, primePrefix_eq_count hA hbase, hw ht]
    have hle : t ≤ min T (t+h) := le_min ht.2 (by linarith)
    have he := Ncount_add (a := 0) (b := t) (c := min T (t+h)) ht.1.le hle
    have hr := congrArg (fun n : ℕ => (n : ℝ)) he
    push_cast at hr
    linarith only [hr]
  · have hs : actualWindowCount T h t * pulse 0 T t = actualWindowCount T h t :=
      windowCount_mul_support _ _ _ _ _
    simpa [primeWindow, pulse, ht] using hs

/-- Factorial excess per unit width for the prime-contour interval count. -/
def primeWindowFactorial (A T h : ℝ) : ℝ :=
  ((∫ t : ℝ, primeWindow A T h t ^ 2) - (∫ t : ℝ, primeWindow A T h t)) / h

theorem width_below_copies {A T h : ℝ} (hbase : cutoff A = ∅) (hh : h ≤ A)
    (i : Copies T) : h ≤ i.1.1.im := by
  by_contra! hi
  obtain ⟨hz,hp,_⟩ := mem_cutoff.mp i.1.2
  have hm : i.1.1 ∈ cutoff A := mem_cutoff.mpr ⟨hz,hp,hi.le.trans hh⟩
  simp [hbase] at hm

open scoped Classical in
/-- The remainder counts only unequal ordinates, with triangular physical weights. -/
def unequalTriangle (T h : ℝ) : ℝ :=
  ∑ i : Copies T, ∑ j : Copies T, if copyOrdinate T i = copyOrdinate T j then 0
    else max (h - |copyOrdinate T i - copyOrdinate T j|) 0

theorem unequalTriangle_nonneg (T h : ℝ) : 0 ≤ unequalTriangle T h := by
  classical
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs <;> simp

theorem actualWindow_square_split {A T h : ℝ} (hbase : cutoff A = ∅) (hh : 0 ≤ h) (hcut : h ≤ A) :
    (∫ t : ℝ, actualWindowCount T h t ^ 2) =
      h * ((Ncount 0 T : ℝ) + (occurrenceExcess (copyOrdinate T) : ℝ)) + unequalTriangle T h := by
  classical
  rw [integral_actualWindowCount_sq T h (width_below_copies hbase hcut)]
  have hc : (occurrenceCollision (copyOrdinate T) : ℝ) =
      (Ncount 0 T : ℝ) + (occurrenceExcess (copyOrdinate T) : ℝ) := by
    rw [occurrenceCollision_eq_card_add_excess, card_copies, Nat.cast_add]
  rw [← hc, occurrenceCollision, unequalTriangle]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change max (h - |copyOrdinate T i - copyOrdinate T j|) 0 = _
  by_cases he : copyOrdinate T i = copyOrdinate T j <;> simp [he, max_eq_left hh]

theorem primeWindowFactorial_eq {A T h : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (hh : 0 < h) (hcut : h ≤ A) :
    primeWindowFactorial A T h =
      (occurrenceExcess (copyOrdinate T) : ℝ) + unequalTriangle T h / h := by
  have he := primeWindow_eq_actual_ae hA hbase T hh.le
  have hs : (∫ t : ℝ, primeWindow A T h t ^ 2) = ∫ t : ℝ, actualWindowCount T h t ^ 2 :=
    integral_congr_ae (he.mono (fun t ht => congrArg (fun v : ℝ => v^2) ht))
  rw [primeWindowFactorial, hs, integral_congr_ae he, actualWindow_square_split hbase hh.le hcut,
    integral_actualWindowCount T h hh.le (width_below_copies hbase hcut)]
  field_simp [hh.ne']
  ring

private def isolatingWidth (A T : ℝ) : ℝ :=
  min A (gaussianGapFloor T / (Real.log T / (2 * Real.pi)))

private theorem isolatingWidth_spec {A T : ℝ} (hA : 0 < A) (hT : 1 < T) :
    isolatingWidth A T ∈ Ioc 0 A ∧ unequalTriangle T (isolatingWidth A T) = 0 := by
  classical
  have hL : 0 < Real.log T / (2 * Real.pi) := div_pos (Real.log_pos hT) (by positivity)
  have hg : 0 < gaussianGapFloor T := gaussianGapFloor_pos T
  refine ⟨⟨lt_min hA (div_pos hg hL), min_le_left _ _⟩, ?_⟩
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases he : copyOrdinate T i = copyOrdinate T j
  · simp [he]
  · have hsep := gaussianGapFloor_le_separation hT i j he
    change gaussianGapFloor T ≤
      |(Real.log T / (2 * Real.pi)) * (copyOrdinate T i - copyOrdinate T j)| at hsep
    rw [abs_mul, abs_of_pos hL, mul_comm] at hsep
    have hsmall : isolatingWidth A T ≤ |copyOrdinate T i - copyOrdinate T j| :=
      (min_le_right _ _).trans ((div_le_iff₀ hL).mpr hsep)
    simp [he, max_eq_right (sub_nonpos.mpr hsmall)]

/-- The arithmetic minimum is attained at each finite height, even at an ordinate. -/
theorem occurrenceExcess_isLeast_primeWindow {A T : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (hT : 1 < T) :
    IsLeast (primeWindowFactorial A T '' Ioc 0 A) (occurrenceExcess (copyOrdinate T) : ℝ) := by
  obtain ⟨hw,hzero⟩ := isolatingWidth_spec hA hT
  constructor
  · refine ⟨isolatingWidth A T, hw, ?_⟩
    simp [primeWindowFactorial_eq hA hbase hw.1 hw.2, hzero]
  · rintro _ ⟨h,hh,rfl⟩
    rw [primeWindowFactorial_eq hA hbase hh.1 hh.2]
    exact le_add_of_nonneg_right (div_nonneg (unequalTriangle_nonneg _ _) hh.1.le)

/-- ES1 for actual zeros is equivalent to an arithmetic factorial-window estimate
along all sufficiently large heights. There is no pair-correlation hypothesis. -/
theorem collision_density_iff_primeWindows {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅) :
    Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) ↔ ∃ h : ℝ → ℝ, (∀ᶠ T in atTop, h T ∈ Ioc 0 A) ∧
      Tendsto (fun T => primeWindowFactorial A T (h T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro he
    refine ⟨isolatingWidth A,
      (eventually_gt_atTop 1).mono (fun T hT => (isolatingWidth_spec hA hT).1), ?_⟩
    apply he.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    obtain ⟨hw,hzero⟩ := isolatingWidth_spec hA hT
    simp [primeWindowFactorial_eq hA hbase hw.1 hw.2, hzero]
  · rintro ⟨h,hw,hlim⟩
    apply squeeze_zero_norm' _ hlim
    filter_upwards [hw, eventually_gt_atTop (1 : ℝ)] with T hh hT
    have hpos : 0 ≤ (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact div_le_div_of_nonneg_right
      ((occurrenceExcess_isLeast_primeWindow hA hbase hT).2 ⟨h T,hh,rfl⟩) (by positivity)

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.occurrenceExcess_isLeast_primeWindow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms occurrenceExcess_isLeast_primeWindow

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.collision_density_iff_primeWindows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collision_density_iff_primeWindows

end RiemannResearch.Analysis.PrimeCountingWindow
