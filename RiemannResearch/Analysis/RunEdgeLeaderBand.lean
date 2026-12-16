import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.RunCubeSpectrum
import RiemannResearch.Analysis.RunEdgeStrip
import RiemannResearch.Analysis.RunEdgeSum
import RiemannResearch.Analysis.RunEdgeTail
import RiemannResearch.Analysis.RunRiseDensity
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTwoPositions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A common set of leading zeros over a quadratic band of prime slopes

Ties and repeated leaders are allowed. A zero is counted once in the union
over the band, even when it leads at many slopes. The height bound and the
fixed-abscissa density estimate then control the whole union.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

open scoped Classical in
def edgeLeaderBand (M : ℕ) : Finset ℂ :=
  (Finset.Icc M (M^2)).biUnion (fun j => leaders j (slopeRate j))

theorem edgeLeaderBand_count {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ M : ℕ in atTop, ((edgeLeaderBand M).card : ℝ) ≤
      rightInclusiveCount (2 * (M:ℝ)) (1/2 + b) := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.mp (slopeRate_tendsto.eventually_const_lt hd)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (4:ℕ)] with M ha h4
  let Z := (cutoff (2 * (M:ℝ))).filter (fun w : ℂ => 1/2 + b ≤ w.re)
  have hi : edgeLeaderBand M ⊆ Z := by
    intro w hw
    unfold edgeLeaderBand at hw
    obtain ⟨j,hj,hwj⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hwj
    have hp : b < rate j w := (hA j (ha.trans hl)).trans_eq he.symm
    have ht := mode_height_of_pos_rate (h4.trans hl) hu hm (hb.trans_lt hp)
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg M)] at ht
    exact Finset.mem_filter.mpr ⟨ht,by linarith only [hp,rate_lt (h4.trans hl) hm]⟩
  have hm : (Z.card : ℝ) ≤ rightInclusiveCount (2 * (M:ℝ)) (1 / 2 + b) := by
    have hm' : Z.card ≤ ∑ w ∈ Z, zeroMult w :=
      (Finset.card_eq_sum_ones _).le.trans (Finset.sum_le_sum fun _ hw =>
        multiplicity_pos (Finset.mem_filter.mp hw).1)
    refine (Nat.cast_le.mpr hm').trans_eq ?_
    rw [Nat.cast_sum, rightInclusiveCount, realSum]
    unfold Z
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    split <;> simp
  exact (Nat.cast_le.mpr (Finset.card_le_card hi)).trans hm

theorem edgeLeaderBand_power_zero {b s : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (hu : b < 1/2) (hq : 3 * (1 - (1/2+b)) / (2 - (1/2+b)) < s) :
    Tendsto (fun M : ℕ => ((edgeLeaderBand M).card : ℝ) / (2*(M:ℝ))^s) atTop (𝓝 0) := by
  let F := fun M => Finset.range (edgeLeaderBand M).card
  have hc : ∀ᶠ M : ℕ in atTop, ((F M).card:ℝ) ≤
      3 * rightInclusiveCount (2 * (M:ℝ)) (1/2+b) := by
    filter_upwards [edgeLeaderBand_count hb hd] with M hM
    unfold F
    rw [Finset.card_range]
    exact hM.trans (le_mul_of_one_le_left (rightInclusiveCount_nonneg _ _) (by norm_num))
  simpa only [F, Finset.card_range] using charged_power_zero hb F hc hu hq

theorem edgeLeaderBand_ratio_zero :
    Tendsto (fun M : ℕ => ((edgeLeaderBand M).card : ℝ) / (2*(M:ℝ))) atTop (𝓝 0) := by
  classical
  rcases maximalDisplacement_nonneg.eq_or_lt with hd | hd
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (4:ℕ)] with M hM
    have he : edgeLeaderBand M = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      unfold edgeLeaderBand at hz
      obtain ⟨j,hj,hzj⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hzj
      have hj' := hM.trans (Finset.mem_Icc.mp hj).1
      have hlt := (rate_lt hj' hm).trans_le
        ((le_abs_self _).trans (displacement_le_maximal hm))
      exact hlt.not_ge (hd.symm.le.trans ((slopeRate_nonneg j).trans_eq hr.symm))
    simp [he]
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hd (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨hd',hu⟩ := lt_min_iff.mp hb'
  have hq : 3 * (1 - (1/2+b)) / (2 - (1/2+b)) < 1 := by
    rw [div_lt_iff₀ (by linarith : 0 < 2 - (1/2+b))]
    linarith
  simpa only [Real.rpow_one] using edgeLeaderBand_power_zero hb.le hd' hu hq

theorem edge_signed_band_bound (k : ℕ) (hk : 0 < k) :
    ∀ᶠ M : ℕ in atTop, ∀ j ∈ Finset.Icc M (M^2), (signedLeaders j).card ≤ M/k := by
  classical
  have he : (0:ℝ) < 1/(4*(k:ℝ)) := by positivity
  filter_upwards [edgeLeaderBand_ratio_zero.eventually_lt_const he,
    eventually_gt_atTop (0:ℕ)] with M hM hp
  have h := (div_lt_div_iff₀ (by positivity : 0 < 2*(M:ℝ))
    (by positivity : 0 < 4*(k:ℝ))).mp hM
  have hr : ((edgeLeaderBand M).card:ℝ) * 2 * (k:ℝ) ≤ (M:ℝ) := by
    nlinarith only [h]
  have hn : (edgeLeaderBand M).card * 2 * k ≤ M := by exact_mod_cast hr
  intro j hj
  have hi : leaders j (slopeRate j) ⊆ edgeLeaderBand M := by
    unfold edgeLeaderBand
    exact fun _ hz => Finset.mem_biUnion.mpr ⟨j,hj,hz⟩
  rw [signedLeaders_card, Nat.le_div_iff_mul_le hk]
  exact (Nat.mul_le_mul_right k (Nat.mul_le_mul_right 2 (Finset.card_le_card hi))).trans hn

/-- One slope in the upper half of each of arbitrarily large quadratic
bands suffices. The count M/k is at most sqrt(2j)/k there. -/
theorem edge_root_band_iff_RH {C : ℝ} (hC : 0 < C) (k : ℕ) (hk : 0 < k) :
    (∃ᶠ M : ℕ in atTop, ∃ j ∈ Finset.Icc M (M^2), M^2 ≤ 2*j ∧
      EdgeUpper C 0 (edgeTail j (M/k - 1))) ↔ RiemannHypothesis := by
  constructor
  · intro hs
    apply maximalDisplacement_eq_zero_iff_RH.mp
    refine le_antisymm (le_of_not_gt fun hd => ?_) maximalDisplacement_nonneg
    obtain ⟨A,hA⟩ := eventually_atTop.mp (slopeRate_tendsto.eventually_const_lt hd)
    obtain ⟨M,⟨j,hj,_,h⟩,hm,ha,h5⟩ :=
      (hs.and_eventually ((edge_signed_band_bound k hk).and
        ((eventually_ge_atTop A).and (eventually_ge_atTop 5)))).exists
    have hl := (Finset.mem_Icc.mp hj).1
    exact (hA j (ha.trans hl)).not_ge (h.tail_rate_le (h5.trans hl) le_rfl (hm j hj))
  intro hr
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
  have hsq : M ≤ M^2 := by nlinarith
  refine ⟨M^2,Finset.mem_Icc.mpr ⟨hsq,le_rfl⟩,by omega,?_⟩
  intro N
  obtain ⟨a,L,_,hn,hh⟩ := (edgeRise_sparse_iff_RH hC).mpr hr
    _ (edgeTail_pos (M^2) (M/k - 1)) 0 N
  exact ⟨a,L,hn.le,hh.le⟩

#print axioms edgeLeaderBand_count
#print axioms edgeLeaderBand_power_zero
#print axioms edgeLeaderBand_ratio_zero
#print axioms edge_signed_band_bound
#print axioms edge_root_band_iff_RH
end RiemannResearch.Analysis.PrimeRuns
