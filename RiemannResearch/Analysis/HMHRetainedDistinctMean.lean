import RiemannResearch.Analysis.InghamMovingBandDistinctOrdinates
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.MontgomeryLocalMass

/-! # First moments for contained windows of retained distinct ordinates

Starts are clipped to the physical interval from zero to T−h, with denominator T.
Removing repeated heights and the outside of the Ingham band affects the main
term through the number of retained distinct heights. The final window at T
has an explicit endpoint correction controlled by the unconditional local count.
The HMH normalization is the one in Goldston–Lee–Schettler–Suriajaya, §7.
-/

noncomputable section
open Filter MeasureTheory Zeta23 Asymptotics
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualMontgomeryExceptionalPairs
open MontgomeryPositiveGap MontgomeryPoisson MontgomeryLocalMass OrdinateWindowVariance

/-- Physical window width h and all contained starts, normalized by T. -/
def retainedContainedMean (T h : ℝ) (s : Finset (Copies T)) : ℝ :=
  (∫ t : ℝ, windowCount (retainedDistinctOrdinates T s) id (T-h) h t) / T

/-- Loss of window starts at the upper cutoff, counting each retained height once. -/
def retainedRightClip (T h : ℝ) (s : Finset (Copies T)) : ℝ :=
  ∑ y ∈ retainedDistinctOrdinates T s, max (y - T + h) 0

theorem retainedContainedMean_eq (T h : ℝ) (s : Finset (Copies T))
    (hh : 0 ≤ h) (hfloor : ∀ i : Copies T, h ≤ copyOrdinate T i) :
    retainedContainedMean T h s =
      (((retainedDistinctOrdinates T s).card : ℝ) * h - retainedRightClip T h s) / T := by
  classical
  rw [retainedContainedMean, integral_windowCount, retainedRightClip]
  congr 1
  have row (y : ℝ) (hy : y ∈ retainedDistinctOrdinates T s) :
      max (min (T-h) (id y) - max 0 (id y-h)) 0 = h - max (y-T+h) 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    have hlo := hfloor i
    have hhi : copyOrdinate T i ≤ T := (mem_cutoff.mp i.1.2).2.2
    dsimp only [id]
    rw [max_eq_right (sub_nonneg.mpr hlo)]
    rcases le_total (copyOrdinate T i) (T-h) with hy | hy
    · rw [min_eq_right hy, max_eq_right (by linarith : copyOrdinate T i - T + h ≤ 0),
        max_eq_left (by linarith)]
      ring
    · rw [min_eq_left hy, max_eq_left (by linarith : 0 ≤ copyOrdinate T i - T + h),
        max_eq_left (by linarith)]
      ring
  rw [Finset.sum_congr rfl row, Finset.sum_sub_distrib]
  simp

private theorem sum_distinct_le_labels {ι β : Type*} [DecidableEq β] (s : Finset ι)
    (f : ι → β) (w : β → ℝ) (hw : ∀ y, 0 ≤ w y) :
    ∑ y ∈ s.image f, w y ≤ ∑ i ∈ s, w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.image_insert, Finset.sum_insert hi]
    by_cases h : f i ∈ s.image f
    · rw [Finset.insert_eq_of_mem h]
      linarith [hw (f i)]
    · rw [Finset.sum_insert h]
      exact add_le_add le_rfl ih

/-- Clipping the final starts loses at most O(h log T), independently of the
chosen retained labels or their clustering. -/
theorem retainedRightClip_local_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T → ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      ∀ s : Finset (Copies T), 0 ≤ retainedRightClip T h s ∧
        retainedRightClip T h s ≤ 2*h*(C*Real.log (T+3)) := by
  classical
  obtain ⟨C, hC, hrow⟩ := exists_actual_cauchy_row_bound
  refine ⟨C, hC, fun T hT h hh hh1 s => ⟨Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩⟩
  let w := fun y : ℝ => cauchyWeight (T-y)
  have hw (y : ℝ) : 0 ≤ w y := cauchyWeight_nonneg _
  have point (y : ℝ) (hy : y ∈ retainedDistinctOrdinates T s) :
      max (y-T+h) 0 ≤ 2*h*w y := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    have htop : copyOrdinate T i ≤ T := (mem_cutoff.mp i.1.2).2.2
    by_cases hnear : 0 ≤ copyOrdinate T i-T+h
    · rw [max_eq_left hnear]
      have hclose : 0 ≤ T - copyOrdinate T i := sub_nonneg.mpr htop
      have hone : T - copyOrdinate T i ≤ 1 := by linarith
      have hsq := mul_self_le_mul_self hclose hone
      have hw' : 1 ≤ 2 * w (copyOrdinate T i) := by
        unfold w cauchyWeight
        rw [← mul_div_assoc]
        apply (le_div_iff₀ (by positivity)).2
        nlinarith only [hsq]
      nlinarith only [htop, mul_le_mul_of_nonneg_right hw' hh]
    · rw [max_eq_right (le_of_not_ge hnear)]
      positivity [hw (copyOrdinate T i)]
  have hwSum : (∑ y ∈ retainedDistinctOrdinates T s, w y) ≤ C * Real.log (T+3) :=
    (sum_distinct_le_labels s (copyOrdinate T) w hw).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun i _ _ => hw (copyOrdinate T i))).trans (hrow T hT T))
  calc
    retainedRightClip T h s ≤ ∑ y ∈ retainedDistinctOrdinates T s, 2*h*w y :=
      Finset.sum_le_sum point
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hwSum (by positivity)

/-- Uniform relative error, including arbitrarily small positive widths.
The distribution of the retained ordinates enters only in their cardinality. -/
theorem eventually_retainedContainedMean_relative :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q →
      q / unfoldingScale T ≤ c → ∀ s : Finset (Copies T),
      |retainedContainedMean T (q/unfoldingScale T) s / q -
        ((retainedDistinctOrdinates T s).card : ℝ) / (T * unfoldingScale T)| ≤ K/T := by
  obtain ⟨C, hC, hc⟩ := retainedRightClip_local_bound
  obtain ⟨d, hd, hf⟩ := exists_ordinate_floor
  refine ⟨8 * Real.pi * C, min 1 d, by positivity, lt_min (by norm_num) hd, ?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ)] with T hT
  intro q hq hqc s
  have ht : 0 < T := by linarith
  have hl : 0 < unfoldingScale T := div_pos (Real.log_pos (by linarith)) (by positivity)
  let h := q / unfoldingScale T
  have hh : 0 ≤ h := (div_pos hq hl).le
  have hb := hc T ht.le h hh (hqc.trans (min_le_left _ _)) s
  have hlog : Real.log (T+3) ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T*T) := Real.log_le_log (by linarith) (by nlinarith)
      _ = _ := by rw [Real.log_mul ht.ne' ht.ne']; ring
  have heq : retainedContainedMean T h s / q -
      ((retainedDistinctOrdinates T s).card : ℝ) / (T * unfoldingScale T) =
      -(retainedRightClip T h s / (T*q)) := by
    rw [retainedContainedMean_eq T h s hh (fun i => hqc.trans ((min_le_right _ _).trans (hf T i)))]
    dsimp only [h]
    field_simp [ht.ne', hq.ne', hl.ne']
    ring
  change |retainedContainedMean T h s / q - _| ≤ _
  rw [heq, abs_neg, abs_of_nonneg (div_nonneg hb.1 (mul_pos ht hq).le)]
  have hs : Real.log T = (2 * Real.pi) * unfoldingScale T := by
    unfold unfoldingScale
    field_simp
  have hup : retainedRightClip T h s ≤ (8*Real.pi*C)*q := by
    calc
      _ ≤ 2*h*(C*Real.log (T+3)) := hb.2
      _ ≤ 2*h*(C*(2*Real.log T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hC.le) (by positivity)
      _ = _ := by rw [hs]; dsimp only [h]; field_simp [hl.ne']; ring
  apply (div_le_div_iff₀ (mul_pos ht hq) ht).2
  nlinarith only [mul_le_mul_of_nonneg_right hup ht.le]

/-- Under HMH the retained distinct first moment divided by its unfolded width
tends to one even for moving positive widths o(log T). -/
theorem ingham_retainedContainedMean_div_width_tendsto (g q : ℝ → ℝ)
    (hg : Tendsto g atTop atTop) (hq : ∀ᶠ T in atTop, 0 < q T)
    (hw : Tendsto (fun T => q T / unfoldingScale T) atTop (𝓝 0))
    (hm : (fun T : ℝ => ∑ y ∈ actualOrdinateSupport T,
      (actualOrdinateMultiplicity T y : ℝ)^2) ~[atTop] (fun T => (Ncount 0 T : ℝ))) :
    Tendsto (fun T => retainedContainedMean T (q T/unfoldingScale T)
      (inghamDensityBandCopies T (g T)) / q T) atTop (𝓝 1) := by
  let s := fun T : ℝ => inghamDensityBandCopies T (g T)
  have hN : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ)/(T*unfoldingScale T)) atTop (𝓝 1) := by
    simpa only [unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
  have hcard : Tendsto (fun T : ℝ => ((retainedDistinctOrdinates T (s T)).card : ℝ) /
      (T*unfoldingScale T)) atTop (𝓝 1) := by
    have hh := (inghamRetainedDistinctOrdinateDensity_of_horizontalMultiplicity g hg hm).mul hN
    rw [one_mul] at hh
    apply hh.congr'
    filter_upwards [eventually_count_pos] with T hT
    have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
    change (_ / (Ncount 0 T : ℝ)) * (_ / _) = _
    field_simp [hn]
    rfl
  obtain ⟨K,c,_,hc,he⟩ := eventually_retainedContainedMean_relative
  have hz : Tendsto (fun T : ℝ => K/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have err : Tendsto (fun T : ℝ => retainedContainedMean T (q T / unfoldingScale T) (s T) / q T -
      ((retainedDistinctOrdinates T (s T)).card : ℝ)/(T*unfoldingScale T)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hz
    filter_upwards [he, hq, hw.eventually_le_const hc] with T hT hqT hcT
    exact hT (q T) hqT hcT (s T)
  simpa only [sub_add_cancel, zero_add] using err.add hcard

end RiemannResearch.Analysis.PrimeCountingWindow
