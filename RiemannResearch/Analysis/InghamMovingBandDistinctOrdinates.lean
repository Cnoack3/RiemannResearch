/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.InghamMovingBandZeroGaps
import RiemannResearch.Analysis.GLSSZeroCounts

/-!
# Distinct ordinates retained in the Ingham moving band

Count each occupied ordinate once, even if several distinct complex zeros or
several copies of a multiple zero occupy it. The deficit from the full
occurrence count splits exactly into deletions and retained consecutive ties.
The ordered excess in the horizontal multiplicity hypothesis pays at least
twice for every such tie. The HMH normalization follows Goldston, Lee,
Schettler and Suriajaya, arXiv:2503.15449, §7.
-/

noncomputable section
open Filter Zeta23 Asymptotics
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualMontgomeryExceptionalPairs
open OrdinateCollisionCertificate

open scoped Classical in
/-- Each ordinate represented by the retained occurrence labels appears once. -/
def retainedDistinctOrdinates (T : ℝ) (s : Finset (Copies T)) : Finset ℝ :=
  s.image (copyOrdinate T)

/-- At every cutoff, including an empty one, the missing distinct heights are
accounted for by deleted labels and duplicate retained labels. -/
theorem retainedDistinctOrdinate_deficit_exact (T : ℝ) (s : Finset (Copies T)) :
    (retainedDistinctOrdinates T s).card + retainedZeroGapCount T s +
      (Finset.univ \ s).card = Ncount 0 T := by
  classical
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
  rw [Finset.card_univ, card_copies] at h
  have hle : (s.image (copyOrdinate T)).card ≤ s.card := Finset.card_image_le
  unfold retainedDistinctOrdinates retainedZeroGapCount
  omega

/-- Each adjacent equal-height gap costs at least two ordered ties, even
when only part of a height fibre is retained. -/
theorem twice_retainedZeroGapCount_le_orderedExcess (T : ℝ) (s : Finset (Copies T)) :
    2 * retainedZeroGapCount T s ≤ occurrenceExcess (copyOrdinate T) := by
  classical
  have hrow (m : ℕ) : 2 * m ≤ 2 + m * (m - 1) := by
    cases m with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ k =>
        simp only [Nat.succ_sub_one]
        nlinarith only [Nat.zero_le (k * k), Nat.zero_le k]
  have hs := Finset.sum_le_sum
    (s := actualOrdinateSupport T)
    (fun τ _ => hrow (actualOrdinateMultiplicity T τ))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← actualCount_eq_sum_ordinateMultiplicity] at hs
  change 2 * Ncount 0 T ≤ (actualOrdinateSupport T).card * 2 +
    ∑ τ ∈ actualOrdinateSupport T, actualOrdinateMultiplicity T τ *
      (actualOrdinateMultiplicity T τ - 1) at hs
  have hcollision := actualCollision_eq_count_add_excess T
  have hexcess : actualCollision T = Ncount 0 T + occurrenceExcess (copyOrdinate T) := by
    simpa only [actualCollision, card_copies] using
      occurrenceCollision_eq_card_add_excess (copyOrdinate T)
  have hfull := zeroInteriorGapCount_add_support T
  have hretained := (retainedZeroGapCount_deletion T s).1
  omega

/-- Closed symmetric Ingham band at the occurrence-density edge. -/
def inghamDensityBandCopies (T margin : ℝ) : Finset (Copies T) :=
  centralStrip T (Real.log T * (inghamDensityBandEdge T margin - 1/2))

/-- For every diverging margin, the labels deleted by the closed symmetric
Ingham band have vanishing density among all actual occurrences. -/
theorem tendsto_deletedFraction_inghamDensityBandEdge (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    Tendsto (fun T : ℝ => ((Finset.univ \ inghamDensityBandCopies T (g T)).card : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  have hbound := (tendsto_inclusiveFraction_inghamDensityBandEdge g hg).const_mul (2 : ℝ)
  simp only [mul_zero] at hbound
  apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) _ hbound
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hg.eventually_ge_atTop 0] with T ht hl hgT
  let r := inghamDensityBandEdge T (g T) - 1/2
  have hr : 0 ≤ r := by
    dsimp [r, inghamDensityBandEdge]
    rw [add_sub_cancel_left]
    exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hl))
      (mul_nonneg (by norm_num) hgT)) (Real.log_pos ht).le
  change ((Finset.univ \ centralStrip T (Real.log T * r)).card : ℝ) / _ ≤ _
  rw [horizontal_strip_outside_card ht r, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have he : 1/2 + r = inghamDensityBandEdge T (g T) := by dsimp [r]; ring
  simpa only [he] using strictTail_le_twice_inclusive T r hr

/-- The retained distinct-ordinate density is one exactly when the retained
adjacent ties are negligible, provided the deleted labels have density zero. -/
theorem retainedDistinctOrdinateDensity_iff_zeroGaps (s : (T : ℝ) → Finset (Copies T))
    (hdel : Tendsto (fun T : ℝ => ((Finset.univ \ s T).card : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ((retainedDistinctOrdinates T (s T)).card : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
    Tendsto (fun T : ℝ => (retainedZeroGapCount T (s T) : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  let O := fun T : ℝ => ((retainedDistinctOrdinates T (s T)).card : ℝ) / (Ncount 0 T : ℝ)
  let J := fun T : ℝ => (retainedZeroGapCount T (s T) : ℝ) / (Ncount 0 T : ℝ)
  let K := fun T : ℝ => ((Finset.univ \ s T).card : ℝ) / (Ncount 0 T : ℝ)
  change Tendsto K atTop (𝓝 0) at hdel
  change Tendsto O atTop (𝓝 1) ↔ Tendsto J atTop (𝓝 0)
  have hsum : ∀ᶠ T : ℝ in atTop, O T + J T + K T = 1 := by
    filter_upwards [eventually_count_pos] with T hT
    have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
    have h := congrArg (fun n : ℕ => (n : ℝ)) (retainedDistinctOrdinate_deficit_exact T (s T))
    push_cast at h
    dsimp only [O, J, K]
    rw [← add_div, ← add_div, h, div_self hn]
  constructor
  · intro h
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (h.add hdel)
    simp only [add_zero, sub_self] at hlim
    exact hlim.congr' (hsum.mono fun T he => by linarith)
  · intro h
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (h.add hdel)
    simp only [zero_add, sub_zero] at hlim
    exact hlim.congr' (hsum.mono fun T he => by linarith)

/-- At the Ingham edge this criterion has no deletion premise. -/
theorem inghamRetainedDistinctOrdinateDensity_iff_zeroGaps (g : ℝ → ℝ)
    (hg : Tendsto g atTop atTop) :
    Tendsto (fun T : ℝ => ((retainedDistinctOrdinates T
      (inghamDensityBandCopies T (g T))).card : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
    Tendsto (fun T : ℝ => (retainedZeroGapCount T
      (inghamDensityBandCopies T (g T)) : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) :=
  retainedDistinctOrdinateDensity_iff_zeroGaps _
    (tendsto_deletedFraction_inghamDensityBandEdge g hg)

/-- HMH suffices for the distinct ordinates remaining in the Ingham band
to have density one relative to the full occurrence count. -/
theorem inghamRetainedDistinctOrdinateDensity_of_horizontalMultiplicity (g : ℝ → ℝ)
    (hg : Tendsto g atTop atTop)
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T,
      (actualOrdinateMultiplicity T τ : ℝ)^2) ~[atTop] (fun T => (Ncount 0 T : ℝ))) :
    Tendsto (fun T : ℝ => ((retainedDistinctOrdinates T
      (inghamDensityBandCopies T (g T))).card : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply (inghamRetainedDistinctOrdinateDensity_iff_zeroGaps g hg).2
  apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) _ (horizontalMultiplicity_iff_excess_ratio.mp hm)
  filter_upwards with T
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := twice_retainedZeroGapCount_le_orderedExcess T (inghamDensityBandCopies T (g T))
  exact_mod_cast (show retainedZeroGapCount T (inghamDensityBandCopies T (g T)) ≤
    occurrenceExcess (copyOrdinate T) by omega)

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.retainedDistinctOrdinate_deficit_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedDistinctOrdinate_deficit_exact

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.twice_retainedZeroGapCount_le_orderedExcess' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twice_retainedZeroGapCount_le_orderedExcess

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.tendsto_deletedFraction_inghamDensityBandEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_deletedFraction_inghamDensityBandEdge

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.inghamRetainedDistinctOrdinateDensity_iff_zeroGaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inghamRetainedDistinctOrdinateDensity_iff_zeroGaps

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.inghamRetainedDistinctOrdinateDensity_of_horizontalMultiplicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inghamRetainedDistinctOrdinateDensity_of_horizontalMultiplicity

end RiemannResearch.Analysis.PrimeCountingWindow
