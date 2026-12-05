/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PositiveGapFourierTruncation
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.SignedPrimeContourGapTrace

/-! # The zero Fourier sum in the signed prime contour

The Fourier power of the projected occurrences integrates against the tent
transform. Subtracting the full ordinate collision count centers this
integral. The right secant of half the centered integral recovers the
sharp positive-gap count at every finite height as soon as the other
endpoint lies in the next constant region of the count. Gaps exactly
at the upper endpoint are included. Separate left and right secants
at fixed widths give bounds without a height-dependent choice.

The Fourier amplitude has one summand per analytic zero occurrence. Its
phase uses the ordinate at every zero, including an off-line zero. The
frequency-independent center counts all ordered pairs having equal
ordinates. The calculation uses the project's whole-line Fourier tent
inversion and the argument-principle identity in
`MontgomerySignedCesaroTrace`.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy ActualZeroCollisionCertificate
  MontgomeryPositiveGap PositiveGapFourierTruncation

/-- The whole-line Fourier tent power after removing every tie. -/
def zeroSumTriangle (T q : ℝ) : ℝ :=
  centeredTriangle T q (normalizedOrdinateCollision T)

/-- The factor two counts the two orientations of every unequal pair. -/
def zeroSumSecant (T a b : ℝ) : ℝ :=
  (zeroSumTriangle T b - zeroSumTriangle T a) / (2 * (b-a))

theorem zeroSumSecant_eq_gap_average {T a b : ℝ}
    (hT : 1 < T) (ha : 0 ≤ a) (hab : a < b) :
    zeroSumSecant T a b = (∫ u in a..b, positiveGapMass T u) / (b-a) := by
  have hi (x y : ℝ) : IntervalIntegrable (positiveGapMass T) volume x y :=
    (positiveGapMass_mono hT).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)
  unfold zeroSumSecant zeroSumTriangle normalizedOrdinateCollision
  rw [centeredTriangle_exact hT (ha.trans hab.le), centeredTriangle_exact hT ha, ← hadd]
  field_simp [(sub_pos.mpr hab).ne'] <;> ring

/-- Bounds at two fixed widths allow the height limit to be taken first. -/
theorem zeroSumSecant_bounds {T a b : ℝ}
    (hT : 1 < T) (ha : 0 ≤ a) (hab : a < b) :
    positiveGapMass T a ≤ zeroSumSecant T a b ∧ zeroSumSecant T a b ≤ positiveGapMass T b := by
  rw [zeroSumSecant_eq_gap_average hT ha hab]
  have hm := positiveGapMass_mono hT
  have hi : IntervalIntegrable (positiveGapMass T) volume a b := hm.intervalIntegrable
  have hlo : (∫ _ in a..b, positiveGapMass T a) ≤ ∫ u in a..b, positiveGapMass T u :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hi (fun _ hx => hm hx.1)
  have hu : (∫ u in a..b, positiveGapMass T u) ≤ ∫ _ in a..b, positiveGapMass T b :=
    intervalIntegral.integral_mono_on hab.le hi intervalIntegrable_const (fun _ hx => hm hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b-a)] at hlo hu
  exact ⟨(le_div_iff₀ (sub_pos.mpr hab)).2 hlo, (div_le_iff₀ (sub_pos.mpr hab)).2 hu⟩

/-- At fixed height the finite strict positive-gap count is constant in a
right neighborhood of every width, including at its jumps. -/
theorem positiveGapMass_eventually_right_eq (T q : ℝ) :
    ∀ᶠ b in 𝓝[>] q, positiveGapMass T b = positiveGapMass T q := by
  classical
  let d := fun i j : Copies T => Real.log T / (2 * Real.pi) * (copyOrdinate T j-copyOrdinate T i)
  let f := fun i j : Copies T => fun b : ℝ => if 0 < d i j ∧ d i j ≤ b then (1 : ℝ) else 0
  have he : ∀ᶠ b in 𝓝[>] q, ∀ i ∈ (Finset.univ : Finset (Copies T)),
      ∀ j ∈ (Finset.univ : Finset (Copies T)), f i j b = f i j q := by
    apply (Filter.eventually_all_finset _).mpr
    intro i _
    apply (Filter.eventually_all_finset _).mpr
    intro j _
    by_cases hq : d i j ≤ q
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have hb' : d i j ≤ b := hq.trans (show q < b from hb).le
      simp only [f, hq, hb', and_true]
    · filter_upwards [(eventually_lt_nhds (lt_of_not_ge hq)).filter_mono nhdsWithin_le_nhds] with b hb
      simp only [f, hq, not_le.mpr hb, and_false, if_false]
  filter_upwards [he] with b hb
  have hs : (∑ i : Copies T, ∑ j : Copies T, f i j b) = ∑ i : Copies T, ∑ j : Copies T, f i j q :=
    Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hb i hi j hj))
  exact congrArg (fun v : ℝ => v / (T * Real.log T / (2 * Real.pi))) hs

/-- Exact sharp Fourier formula with one-sided widths. The neighborhood
in this theorem may depend on the height. -/
theorem zeroSumSecant_eventually_eq_gap {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    ∀ᶠ b in 𝓝[>] q, zeroSumSecant T q b = positiveGapMass T q := by
  filter_upwards [self_mem_nhdsWithin, positiveGapMass_eventually_right_eq T q] with b hb he
  obtain ⟨hl, hu⟩ := zeroSumSecant_bounds hT hq (show q < b from hb)
  exact le_antisymm (hu.trans_eq he) hl

/-- The finite zeta-zero Fourier sum determines the full signed trace and
the horizontal endpoints. The gamma and right-line contributions are exact. -/
theorem signedTrace_and_horizontal_eq_zeroSumSecant {T q : ℝ} (hT : 1 < T) (hq : 0 < q) :
    ∀ᶠ b in 𝓝[>] q,
      sampledArgumentIncrement T q + primeProbeEnergy T q =
        zeroSumSecant T q b - sampledHeightIncrement smoothCount T q + primeProbeEnergy T q ∧
      sampledHorizontalArgument T q =
        zeroSumSecant T q b - sampledHeightIncrement smoothCount T q - 2 * sampledRightLandauLine T q := by
  filter_upwards [zeroSumSecant_eventually_eq_gap hT hq.le] with b hb
  rw [hb]
  have h := sampledArgumentIncrement_eq_gap_sub_smooth hT hq
  have hv := sampledArgumentIncrement_eq_horizontal_add_right hT hq.le
  constructor <;> linarith only [h, hv]

/-- A two-sided finite bound at fixed widths, needing no quantitative gap
separation and no interchange of limits. -/
theorem signedTrace_zeroSumSecant_bounds {T a q b : ℝ} (hT : 1 < T)
    (ha : 0 ≤ a) (haq : a < q) (hqb : q < b) :
    zeroSumSecant T a q - sampledHeightIncrement smoothCount T q + primeProbeEnergy T q ≤
        sampledArgumentIncrement T q + primeProbeEnergy T q ∧
    sampledArgumentIncrement T q + primeProbeEnergy T q ≤
        zeroSumSecant T q b - sampledHeightIncrement smoothCount T q + primeProbeEnergy T q := by
  have hq := ha.trans_lt haq
  have hlo := (zeroSumSecant_bounds hT ha haq).2
  have hhi := (zeroSumSecant_bounds hT hq.le hqb).1
  rw [sampledArgumentIncrement_eq_gap_sub_smooth hT hq]
  constructor <;> linarith only [hlo, hhi]

/-- With any specified positive step tending to zero, the Fourier secant
limits at rational widths are equivalent to strict pair correlation.
The step can be chosen before examining the zeros. -/
theorem positiveGapPCC_iff_zeroSumSecant_limits (d : ℝ → ℝ)
    (hp : ∀ᶠ T in atTop, 0 < d T) (hz : Tendsto d atTop (𝓝 0)) :
    PositiveGapPCC ↔ ∀ q : ℚ, 0 < q →
      Tendsto (fun T : ℝ => zeroSumSecant T q ((q : ℝ) + d T)) atTop (𝓝 (sineGapMass q)) := by
  rw [positiveGapPCC_iff_rationalWidthLimits]
  constructor <;> intro h q hq
  · have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    apply tendsto_order.2
    constructor
    · intro l hl
      filter_upwards [(h q hq).eventually_const_lt hl, hp, eventually_gt_atTop (1:ℝ)] with T hTq hstep hT
      exact hTq.trans_le (zeroSumSecant_bounds hT hq'.le (lt_add_of_pos_right _ hstep)).1
    · intro u hu
      obtain ⟨b, hqb, hb⟩ := exists_rat_btwn
        (show (q:ℝ) < (q:ℝ) + (u-sineGapMass q) by linarith only [hu])
      have hbu : sineGapMass (b:ℝ) < u := by
        linarith only [(sineGapMass_increment_bounds hqb.le).2,hb]
      have hb' := hq'.trans hqb
      filter_upwards [(h b (by exact_mod_cast hb')).eventually_lt_const hbu,
        hz.eventually_lt_const (sub_pos.mpr hqb), hp, eventually_gt_atTop (1:ℝ)] with T hTb hsmall hstep hT
      have hs : (q:ℝ) + d T ≤ (b:ℝ) := by linarith only [hsmall]
      exact (zeroSumSecant_bounds hT hq'.le (lt_add_of_pos_right _ hstep)).2.trans_lt
        ((positiveGapMass_mono hT hs).trans_lt hTb)
  · have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    apply tendsto_order.2
    constructor
    · intro l hl
      obtain ⟨a, ha, haq⟩ := exists_rat_btwn
        (show max 0 ((q:ℝ) - (sineGapMass q-l)) < (q:ℝ) from max_lt hq' (by linarith only [hl]))
      have ha' := (le_max_left _ _).trans_lt ha
      have hla : l < sineGapMass (a:ℝ) := by
        linarith only [(sineGapMass_increment_bounds haq.le).2,(le_max_right _ _).trans_lt ha]
      filter_upwards [(h a (by exact_mod_cast ha')).eventually_const_lt hla,
        hz.eventually_lt_const (sub_pos.mpr haq), hp, eventually_gt_atTop (1:ℝ)] with T hTa hsmall hstep hT
      have hs : (a:ℝ) + d T ≤ (q:ℝ) := by linarith only [hsmall]
      exact (hTa.trans_le (zeroSumSecant_bounds hT ha'.le (lt_add_of_pos_right _ hstep)).2).trans_le
        (positiveGapMass_mono hT hs)
    · intro u hu
      filter_upwards [(h q hq).eventually_lt_const hu, hp, eventually_gt_atTop (1:ℝ)] with T hTq hstep hT
      exact (zeroSumSecant_bounds hT hq'.le (lt_add_of_pos_right _ hstep)).1.trans_lt hTq

/-- All rational-width signed cancellations are equivalent to the limits
of a prescribed sequence of zero-sum Fourier secants. -/
theorem signedTrace_limits_iff_zeroSumSecant_limits (d : ℝ → ℝ)
    (hp : ∀ᶠ T in atTop, 0 < d T) (hz : Tendsto d atTop (𝓝 0)) :
    (∀ q : ℚ, 0 < q → Tendsto (fun T : ℝ => sampledArgumentIncrement T q + primeProbeEnergy T q)
      atTop (𝓝 0)) ↔ ∀ q : ℚ, 0 < q →
      Tendsto (fun T : ℝ => zeroSumSecant T q ((q:ℝ) + d T)) atTop (𝓝 (sineGapMass q)) :=
  positiveGapPCC_iff_primeProbeTrace.symm.trans (positiveGapPCC_iff_zeroSumSecant_limits d hp hz)

/-- The uncentered Fourier power of the finite projected zero list. -/
def rawZeroSumTriangle (T q : ℝ) : ℝ := centeredTriangle T q 0

private theorem rawZeroSumTriangle_split {q : ℝ} (hq : 0 ≤ q) (T : ℝ) :
    rawZeroSumTriangle T q = zeroSumTriangle T q + q * normalizedOrdinateCollision T := by
  unfold rawZeroSumTriangle zeroSumTriangle
  rw [centeredTriangle_eq_power_sub hq, centeredTriangle_eq_power_sub hq]
  ring

private theorem positiveGapMass_at_zero (T : ℝ) : positiveGapMass T 0 = 0 := by
  classical
  let d := fun i j : Copies T => Real.log T / (2 * Real.pi) * (copyOrdinate T j-copyOrdinate T i)
  change (∑ i : Copies T, ∑ j : Copies T, if 0 < d i j ∧ d i j ≤ 0 then (1:ℝ) else 0) / _ = 0
  have hn (i j : Copies T) : ¬ (0 < d i j ∧ d i j ≤ 0) := fun h => (not_le.mpr h.1) h.2
  simp only [hn, if_false, Finset.sum_const_zero, zero_div]

/-- At finite height, three uncentered powers suffice for the sharp
positive-gap count. Every tie cancels identically from the numerator.
The statement takes the small-step limit at fixed height. -/
theorem three_zeroSumTriangles_eventually_eq_gap {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      (rawZeroSumTriangle T (q+h) - rawZeroSumTriangle T q - rawZeroSumTriangle T h) / (2*h) =
        positiveGapMass T q := by
  have hs : Tendsto (fun h : ℝ => q + h) (𝓝[>] (0:ℝ)) (𝓝[>] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have ht : Tendsto (fun h : ℝ => q + h) (𝓝 (0:ℝ)) (𝓝 (q+0)) :=
        ((continuous_const.add continuous_id).tendsto 0)
      simpa only [add_zero] using (ht.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact lt_add_of_pos_right _ (show 0 < h from hh)
  have ht0 : zeroSumTriangle T 0 = 0 := by
    unfold zeroSumTriangle normalizedOrdinateCollision
    rw [centeredTriangle_exact hT (le_refl 0), intervalIntegral.integral_same, mul_zero]
  filter_upwards [hs.eventually (zeroSumSecant_eventually_eq_gap hT hq),
    zeroSumSecant_eventually_eq_gap hT (le_refl 0), self_mem_nhdsWithin] with h he he0 hh
  have hp : 0 < h := hh
  rw [positiveGapMass_at_zero T] at he0
  calc
    _ = zeroSumSecant T q (q+h) - zeroSumSecant T 0 h := by
      rw [rawZeroSumTriangle_split (add_nonneg hq hp.le) T, rawZeroSumTriangle_split hq T,
        rawZeroSumTriangle_split hp.le T]
      unfold zeroSumSecant
      rw [ht0, show q + h - q = h by ring]; simp only [sub_zero]
      ring
    _ = positiveGapMass T q := by rw [he, he0, sub_zero]

end RiemannResearch.Analysis.MontgomeryPrimeTrace
