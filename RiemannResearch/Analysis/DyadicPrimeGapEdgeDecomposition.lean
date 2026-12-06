import RiemannResearch.Analysis.DyadicPrimeGapContourTail
import RiemannResearch.Analysis.BandContourSplit
import RiemannResearch.Analysis.SampledHorizontalArgument
import RiemannResearch.Analysis.PrimeRectangleTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed contour edges on closed dyadic gap intervals

At Euler cutoff two the common bottom cancels when taking the difference of the
two rectangles. The reflected zero-count identity splits the exact occurrence
mean into a smooth primitive, the difference of the one-sided horizontal
arguments, and the self-label subtraction. Clipping is applied before taking
the left limit, even at either dyadic endpoint. No zero-statistics limit enters.

The contour identity used here is the project theorem `primePrefix_sub_bulk`.
The dyadic factorial sine target follows Arias de Reyna and Rodgers,
https://arxiv.org/abs/2311.13441, Conjecture 1 at order two. -/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicPrimeGapZeroMode
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace PrimeCountingWindow

/-- Horizontal integral with its left-to-right orientation, prior to attaching
the negative sign for an upper edge. -/
def across (s : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I) : ℂ) *
    ∫ σ in (-1 : ℝ)..2, logDeriv riemannZeta ((σ : ℂ) + s * Complex.I)

/-- Right vertical reading at cutoff two, common base one and frequency zero. -/
def twoEuler (t : ℝ) : ℂ :=
  -((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑ n ∈ Finset.range 3,
    (mangoldtSquareCoeff n : ℂ) * finitePhaseKernel 1 t (-Real.log n)

/-- The bottom edge cancels exactly before taking real parts or any one-sided limits. -/
theorem cutoffTwo_edge_difference (a b : ℝ) :
    truncatedPrimeRectangle 2 1 b 0 - truncatedPrimeRectangle 2 1 a 0 =
      (twoEuler b - twoEuler a) - (leftLandauLine 1 b 0 - leftLandauLine 1 a 0) +
      (across a - across b) := by
  simp only [truncatedPrimeRectangle, horizontalLandauCorrection, twoEuler, across,
    mul_zero, zero_div, Real.exp_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_mul, zero_sub]
  ring

/-- Uniform average over occurrence ranks decoded by the signed prefix. -/
def anchorMean (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ i ∈ signedRanks T, f (primeLabelHeight 1 (2 * T) i)) / ((signedRanks T).card : ℝ)

theorem anchorMean_add (T : ℝ) (f g : ℝ → ℝ) :
    anchorMean T (fun x => f x + g x) = anchorMean T f + anchorMean T g := by
  simp [anchorMean, Finset.sum_add_distrib, add_div]

theorem anchorMean_sub (T : ℝ) (f g : ℝ → ℝ) :
    anchorMean T (fun x => f x - g x) = anchorMean T f - anchorMean T g := by
  simp [anchorMean, Finset.sum_sub_distrib, sub_div]

theorem anchorMean_mul (T c : ℝ) (f : ℝ → ℝ) :
    anchorMean T (fun x => c * f x) = c * anchorMean T f := by
  simp only [anchorMean, ← Finset.mul_sum, mul_div_assoc]

theorem anchorMean_mono (T : ℝ) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    anchorMean T f ≤ anchorMean T g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => h _)) (by positivity)

theorem anchorMean_const {T : ℝ} (hT : (signedRanks T).Nonempty) (c : ℝ) :
    anchorMean T (fun _ => c) = c := by
  have hn : (0 : ℝ) < (signedRanks T).card := by exact_mod_cast hT.card_pos
  simp [anchorMean, hn.ne', mul_div_cancel_left₀]

theorem ranks_card_eq {T : ℝ} (ht : 0 ≤ T) : (signedRanks T).card = Ncount T (2 * T) := by
  rw [signedRanks_eq, ranks, Nat.card_Ico, Ncount_add ht (show T ≤ 2 * T by linarith)]
  omega

theorem eventually_anchor_nonempty : ∀ᶠ T : ℝ in atTop, (signedRanks T).Nonempty := by
  obtain ⟨c, C, hc, _, he⟩ := DyadicZeroWasserstein.dyadic_mass_bounds
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T h hT
  have hpos : 0 < c * T * Real.log T :=
    mul_pos (mul_pos hc (zero_lt_one.trans hT)) (Real.log_pos hT)
  have hmass : (0 : ℝ) < Ncount T (2 * T) := hpos.trans_le h.1
  apply Finset.card_pos.mp
  rw [ranks_card_eq (by linarith)]
  exact_mod_cast hmass

/-- A closed interval includes the anchor itself exactly when it contains zero. -/
def selfWeight (l r : ℝ) : ℝ := if l ≤ 0 ∧ 0 ≤ r then 1 else 0

/-- The inclusive upper horizontal reading, after clipping the height. -/
def horizontalAt (T y : ℝ) : ℝ := inclusiveHorizontalArgument (clip T y)

/-- Left limit taken after clipping. Clipping can flatten the function at an endpoint. -/
def horizontalBefore (T y : ℝ) : ℝ := limUnder (𝓝[<] y) (horizontalAt T)

/-- Uncentered horizontal increment from the actual reflected contour. -/
def horizontalMean (T l r : ℝ) : ℝ :=
  anchorMean T (fun x => horizontalAt T (x + r / scale T) -
    horizontalBefore T (x + l / scale T))

/-- Increment of the smooth gamma and vertical Euler primitive, with the same endpoints. -/
def smoothEdgeMean (T l r : ℝ) : ℝ :=
  anchorMean T (fun x => bandBulkPrimitive (clip T (x + r / scale T)) -
    bandBulkPrimitive (clip T (x + l / scale T)))

private theorem horizontalAt_eq {T : ℝ} (hT : 1 ≤ T) (y : ℝ) :
    horizontalAt T y = signedCDF T y + (Ncount 0 T : ℝ) - bandBulkPrimitive (clip T y) := by
  have h := primePrefix_sub_bulk (t := clip T y) (hT.trans (le_max_left _ _))
  rw [bandContour_prefix_eq_count] at h
  rw [horizontalAt, signedCDF_clip]
  linarith only [h]

theorem horizontalBefore_eq {T : ℝ} (hT : 1 ≤ T) (y : ℝ) :
    horizontalBefore T y =
      signedBefore T y + (Ncount 0 T : ℝ) - bandBulkPrimitive (clip T y) := by
  have hb : Continuous bandBulkPrimitive :=
    continuous_iff_continuousAt.mpr (fun z => (bandBulkPrimitive_deriv z).continuousAt)
  have hc : Continuous (clip T) := continuous_const.max (continuous_const.min continuous_id)
  have hl : Tendsto (fun v => signedBefore T y + (Ncount 0 T : ℝ) -
      bandBulkPrimitive (clip T v)) (𝓝[<] y)
      (𝓝 (signedBefore T y + (Ncount 0 T : ℝ) - bandBulkPrimitive (clip T y))) :=
    tendsto_const_nhds.sub (((hb.comp hc).tendsto y).mono_left nhdsWithin_le_nhds)
  apply (hl.congr' _).limUnder_eq
  filter_upwards [signedCDF_eventually_left T y] with v hv
  rw [horizontalAt_eq hT, hv]

/-- Finite signed cancellation with both limiting conventions and the actual diagonal. -/
theorem actual_zeroMode_edge_split {T l r : ℝ} (ht : 2 * Real.pi < T) (hlr : l ≤ r)
    (hne : (signedRanks T).Nonempty) :
    actualIntervalMean T l r = horizontalMean T l r + smoothEdgeMean T l r - selfWeight l r := by
  have hT : 1 ≤ T := by linarith [Real.pi_gt_three]
  rw [actualIntervalMean_eq_signed ht hlr]
  change anchorMean T (fun x => signedCDF T (x + r / scale T) -
    signedBefore T (x + l / scale T) - selfWeight l r) = _
  rw [← anchorMean_const hne (selfWeight l r), horizontalMean, smoothEdgeMean,
    ← anchorMean_add, ← anchorMean_sub]
  apply congrArg (anchorMean T)
  funext x
  rw [horizontalAt_eq hT, horizontalBefore_eq hT, anchorMean_const hne]
  ring

/-- The oriented increment left by truncating just the Euler series after two. -/
def cutoffTwoTail (T l r : ℝ) : ℝ :=
  anchorMean T (fun x => (prefixCorrection 2
    (clip T (x + l / scale T)) (clip T (x + r / scale T))).re)

/-- The same finite decomposition for the unrounded cutoff-two rectangle. -/
theorem cutoffTwo_edge_split {T l r : ℝ} (ht : 2 * Real.pi < T) (hlr : l ≤ r)
    (hne : (signedRanks T).Nonempty) :
    truncatedIntervalMean 2 T l r =
      horizontalMean T l r + smoothEdgeMean T l r - selfWeight l r + cutoffTwoTail T l r := by
  have ht' : 1 ≤ T := by linarith [Real.pi_gt_three]
  have h := truncatedIntervalMean_sub_signed (X := 2) (by norm_num) ht' l r
  change truncatedIntervalMean 2 T l r - signedIntervalMean T l r = cutoffTwoTail T l r at h
  rw [← actualIntervalMean_eq_signed ht hlr, actual_zeroMode_edge_split ht hlr hne] at h
  linarith only [h]

/-- At a singleton the smooth increment is zero and every tied partner is retained. -/
theorem cutoffTwo_singleton_horizontal {T : ℝ} (ht : 2 * Real.pi < T)
    (hne : (signedRanks T).Nonempty) (u : ℝ) :
    truncatedIntervalMean 2 T u u = horizontalMean T u u - selfWeight u u := by
  rw [truncatedIntervalMean_singleton (by norm_num) ht, actual_zeroMode_edge_split ht le_rfl hne]
  simp [smoothEdgeMean, anchorMean]

/-- info: 'RiemannResearch.Analysis.DyadicPrimeGapZeroMode.cutoffTwo_edge_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoffTwo_edge_split

end RiemannResearch.Analysis.DyadicPrimeGapZeroMode
