import RiemannResearch.Analysis.FZCappedFejer
import RiemannResearch.Analysis.FZAnnularCapped
import RiemannResearch.Analysis.FZAnnularHistogram
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.FZAnnularPairCuts
import Mathlib.Tactic

/-!
# A cap estimate at the origin

Select a sufficiently fine grid at each finite height. Coincident
occurrences must still be counted. The extra cost above the unit
diagonal is bounded by one third plus arbitrary slack.
-/
noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap
open MontgomeryPrimeTrace DyadicAnchoredSinePairs

private theorem clear_mesh (T : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, positiveGapMass T (2*δ) = 0 := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j : Copies T,
      strictHit T (2*δ) (copyOrdinate T i) (copyOrdinate T j) = 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    let z := unfoldingScale T * (copyOrdinate T j-copyOrdinate T i)
    by_cases hz : 0 < z
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hz))] with δ hd
      change δ < z/2 at hd
      exact if_neg (fun h' => (show ¬ z ≤ 2*δ by linarith) h'.2)
    · exact Eventually.of_forall fun _ => if_neg (fun h' => hz h'.1)
  filter_upwards [h] with δ hd
  rw [← strict_mean,pairMean]
  simp [hd]

theorem collision_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 1-ε ≤ (actualCollision T : ℝ) / flatBandMass T := by
  filter_upwards [tendsto_count_div_mainTerm.eventually_const_le
    (show 1-ε < 1 by linarith),eventually_gt_atTop (1:ℝ)] with T h ht
  have hc : Ncount 0 T ≤ actualCollision T := by
    rw [actualCollision_eq_count_add_excess]
    exact Nat.le_add_right _ _
  exact h.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (flatBandMass_pos ht).le)

/-- The bound works for all caps simultaneously. The mesh can depend on
height and the shell, and is independent of both cap and cut family. -/
theorem cap_small_of_RH (hRH : RiemannHypothesis) {a b ε : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : 1 < 2 * gapCredit b) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (α s : ℝ) (Z : Finset ℝ) (J : ℕ), cappedHistogram α T δ s a b Z J ≤
        (if a = 0 then 1 else 0) + 1/3 + ε := by
  have hc : Continuous (fun q => 2 * gapCredit q) := by unfold gapCredit; fun_prop
  have hc₀ : Tendsto (fun q => 2 * gapCredit q) (𝓝[>] b) (𝓝 (2 * gapCredit b)) :=
    hc.continuousAt.continuousWithinAt
  have hq : ∀ᶠ q : ℝ in 𝓝[>] b, 1 < 2 * gapCredit q := hc₀.eventually (Ioi_mem_nhds hb)
  obtain ⟨q,hbq,hk⟩ := ((show ∀ᶠ q : ℝ in 𝓝[>] b, b < q from self_mem_nhdsWithin).and hq).exists
  filter_upwards [collision_gap_of_RH hRH q (half_pos he),collision_lower (half_pos he),
    eventually_gt_atTop (1:ℝ)] with T hc' hl ht
  have h0 : ∀ᶠ δ : ℝ in 𝓝[>] 0, max 0 (a-2*δ) = 0 ↔ a = 0 := by
    rcases ha.eq_or_lt with rfl|hp
    · filter_upwards [self_mem_nhdsWithin] with δ hd
      change 0 < δ at hd
      exact iff_of_true (max_eq_left (by linarith)) rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hp))] with δ hd
    change δ < a/2 at hd
    exact iff_of_false (ne_of_gt (lt_max_of_lt_right (by linarith))) hp.ne'
  obtain ⟨δ,⟨hd,hd₁,hdq⟩,hclear,hz⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < δ ∧ δ < 1 ∧ δ < (q-b)/2 from by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)),
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos (sub_pos.mpr hbq)))]
          with δ h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩).and ((clear_mesh T).and h0)).exists
  refine ⟨δ,hd,hd₁.le,?_⟩
  intro α s Z J
  have hcap := (clipping_le_rank ht ha (ha.trans hab.le) hd hd₁.le α s Z J).1
  have hu := histogram_le_band (b:=b) ht ha hd α s Z
  rw [band_exact (le_max_left _ _) (max_lt (by linarith) (by linarith)),hclear,add_zero,
    if_congr hz rfl rfl] at hu
  have hp := positiveGapMass_nonneg ht (max 0 (a-2*δ))
  have hmon := positiveGapMass_mono ht (show b+2*δ ≤ q by linarith)
  have hk' := mul_le_mul_of_nonneg_right hk.le (positiveGapMass_nonneg ht q)
  unfold flatBandMass at hc' hl
  split_ifs at hu ⊢ <;> linarith only [hc',hl,hp,hmon,hk',hcap,hu,he]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.cap_small_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cap_small_of_RH

end RiemannResearch.Analysis.AnnularPairs
