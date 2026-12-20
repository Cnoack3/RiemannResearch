import RiemannResearch.Analysis.FZCappedWindow
import RiemannResearch.Analysis.FZAnnularCapped
import RiemannResearch.Analysis.MontgomeryGapMesh
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.BandSpectral
import RiemannResearch.Analysis.FZAnnularHistogram
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.ZeroSumFilterBand
import Mathlib.Tactic

/-!
# Capped counts on the actual zeros

The cap alone solves some shells. Under RH the window estimate also
removes the extra collision hypothesis from the converse to PCC.
For the other shells we isolate the frequency endpoint and upper tail.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open MontgomeryPrimeTrace ActualZeroCollisionCertificate

theorem cap_ceiling {a b : ℝ} {J : ℕ} (hj : 2 * (J : ℝ) + 1 ≤ modelBand a b)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (α δ s : ℝ) (Z : Finset ℝ),
      cappedHistogram α T δ s a b Z J ≤ modelBand a b + ε := by
  have h := tendsto_count_div_mainTerm.const_mul (2 * (J : ℝ) + 1)
  rw [mul_one] at h
  filter_upwards [h.eventually_le_const (hj.trans_lt (lt_add_of_pos_right _ he)),
    eventually_gt_atTop (1:ℝ)] with T ht ht'
  intro α δ s Z
  refine le_trans ?_ ht
  rw [cappedHistogram,← mul_div_assoc,mul_div_assoc T]
  apply div_le_div_of_nonneg_right _ (mul_pos (zero_lt_one.trans ht') (scale_pos ht')).le
  refine (Finset.sum_le_sum (fun i _ => min_le_left _ _)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

theorem model_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    b-a-1/2+(if a = 0 then (1:ℝ) else 0) ≤ modelBand a b := by
  have h := (sineGapMass_increment_bounds ha).2
  rw [show sineGapMass 0 = 0 by simp [sineGapMass]] at h
  unfold modelBand
  linarith only [h,sineGapMass_lower (ha.trans hab.le)]

theorem cap_wide {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {J : ℕ}
    (hj : 2 * (J : ℝ) + 3 / 2 ≤ b - a + (if a = 0 then 1 else 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (α δ s : ℝ) (Z : Finset ℝ),
      cappedHistogram α T δ s a b Z J ≤ modelBand a b + ε :=
  cap_ceiling (by linarith only [hj,model_lower ha hab]) he

theorem cap_origin_one {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (α δ s : ℝ) (Z : Finset ℝ),
      cappedHistogram α T δ s 0 b Z 0 ≤ modelBand 0 b + ε := by
  apply cap_ceiling _ he
  rw [modelBand,if_pos rfl,Nat.cast_zero,mul_zero,zero_add]
  linarith only [(sineGapMass_increment_bounds hb.le).1]

/-- The short-window hypothesis in the GLSS implication follows from RH. -/
theorem capped_iff_pcc (hRH : RiemannHypothesis) {α : ℝ} (ha : 0 < α)
    {d : ℝ → ℕ} (hd : Tendsto (fun T => (d T : ℝ) / Real.log T) atTop (𝓝 0))
    (hd₁ : ∀ᶠ T in atTop, 1 ≤ d T) :
    CappedUpper α d ↔ PositiveGapPCC := by
  rw [capped_iff_histogram hRH ha hd hd₁,histogram_iff hRH ha hd hd₁]
  exact ⟨And.left,fun h =>
    ⟨h,collision_limit_of_positiveGapPCC h (short_window_of_RH hRH)⟩⟩

/-- A possible accumulation just to the left of one needs separate control. -/
def EdgeUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    ∀ᶠ T : ℝ in atTop, (∫ x in c..1, foldedZeroPower T x) ≤ ε

theorem low_of_edge (hRH : RiemannHypothesis) (h : EdgeUpper) : LowZeroPowerUpper := by
  intro a b ha hab hb ε he
  rcases hb.eq_or_lt with rfl|hb
  · obtain ⟨c,hc,hc₁,hc'⟩ := h _ (half_pos he)
    let z := max c ((a+1)/2)
    have hz : z < 1 := max_lt hc₁ (by linarith)
    have haz : a < z := lt_max_of_lt_right (by linarith)
    filter_upwards [subunit_of_RH hRH hz a z ha haz le_rfl _ (half_pos he),hc',
      eventually_gt_atTop (1:ℝ)] with T ht hu hT
    have hi := fun x y => (folded_continuous T).intervalIntegrable (μ:=volume) x y
    have hp : (0:ℝ) ≤ ∫ x in c..z, foldedZeroPower T x := by
      apply intervalIntegral.integral_nonneg (le_max_left _ _)
      intro x _
      rw [fold_power]
      exact div_nonneg (by positivity) (flatBandMass_pos hT).le
    rw [intervalIntegral.integral_const_mul,integral_id] at ht ⊢
    have hz' : z^2 ≤ 1^2 := pow_le_pow_left₀ (ha.trans haz.le) hz.le _
    linarith only [ht,hu,hp,hz',intervalIntegral.integral_add_adjacent_intervals
      (hi a z) (hi z 1),intervalIntegral.integral_add_adjacent_intervals (hi c z) (hi z 1)]
  · exact subunit_of_RH hRH hb a b ha hab le_rfl ε he

/-- A sufficient spectral condition. Neither of the two spectral premises
is supplied by the subunit theorem. -/
theorem capped_of_edge_high (hRH : RiemannHypothesis) {α : ℝ} (ha : 0 < α)
    {d : ℝ → ℕ} (hd : Tendsto (fun T => (d T : ℝ) / Real.log T) atTop (𝓝 0))
    (hd₁ : ∀ᶠ T in atTop, 1 ≤ d T) (he : EdgeUpper) (hh : HighZeroPowerUpper) :
    CappedUpper α d :=
  (capped_iff_pcc hRH ha hd hd₁).mpr (positiveGapPCC_of_sineWindowMoment
    (zeroSumFilterBandUpper_iff_sineWindowMoment.mp
      (zeroSumFilterBandUpper_of_spectralIntervals (low_of_edge hRH he) hh)))

/-- info: 'RiemannResearch.Analysis.AnnularPairs.cap_wide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cap_wide

/-- info: 'RiemannResearch.Analysis.AnnularPairs.cap_origin_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cap_origin_one

/-- info: 'RiemannResearch.Analysis.AnnularPairs.capped_iff_pcc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capped_iff_pcc

/-- info: 'RiemannResearch.Analysis.AnnularPairs.capped_of_edge_high' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capped_of_edge_high

end RiemannResearch.Analysis.AnnularPairs
