import RiemannResearch.Analysis.FZWordLabels
import RiemannResearch.Analysis.FZWordDiagonal
import RiemannResearch.Analysis.FZMixedCriterion
import RiemannResearch.Analysis.FZMixedLimit
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZShiftBalance
import RiemannResearch.Analysis.FZShiftSecond
import RiemannResearch.Analysis.BandSpectral
import Mathlib.Tactic

/-!
# The signed criterion for distinct occurrences

The equal-label term tends to one. A pair at a repeated ordinate
belongs to the remaining sum whenever the labels differ. Both
eventual bounds are proved before taking a real limsup.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace


theorem distinct_shift_limit (hRH : RiemannHypothesis) {r c : ℝ}
    (hr : 0 < r) (hu : r ≤ 1) (hc : r ≤ c) :
    Tendsto (fun T => distinctWords T r c - (shiftedPairs T r c - 1)) atTop (𝓝 0) := by
  have hh : Tendsto (fun T => shiftedPairs T r c - mixedTest T r c) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [mixed_close hRH hr hu (half_pos he)] with T ht
    rw [Real.dist_eq,sub_zero]
    exact (ht c hc).trans_lt (half_lt_self he)
  have h := (sameWords_limit hr hc).add hh
  have h' := (tendsto_const_nhds (x:=(1 : ℝ))).sub h
  rw [add_zero,sub_self] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  rw [mixed_labels_exact ht]
  ring

theorem distinct_ramp (hRH : RiemannHypothesis) {r c : ℝ}
    (hr : 0 < r) (hl : r ≤ c) (hu : c + r ≤ 1) :
    Tendsto (fun T => distinctWords T r c) atTop (𝓝 (c-1)) := by
  refine ((mixed_ramp hRH hr hl hu).sub (sameWords_limit hr hl)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  rw [mixed_labels_exact ht,add_sub_cancel_left]

theorem distinct_bounds (hRH : RiemannHypothesis) {r c : ℝ}
    (hr : 0 < r) (hu : r ≤ 1) (hc : r ≤ c) :
    ∀ᶠ T : ℝ in atTop, -2 ≤ distinctWords T r c ∧ distinctWords T r c ≤ 1/r+r/3+1 := by
  have hd := distinct_shift_limit hRH hr hu hc
  filter_upwards [hd.eventually_const_le (by norm_num : (-1:ℝ) < 0),
    hd.eventually_le_const zero_lt_one,translated_upper hRH hr hu zero_lt_one,
    eventually_gt_atTop (1 : ℝ)] with T hl hu' hb ht
  have hh := hb c
  rw [highTriangle_exact _ _ hr] at hh
  constructor
  · linarith only [hl,shifted_nonneg ht hr c]
  linarith only [hu',hh]

def distinctTop (r c : ℝ) := limsup (fun T => distinctWords T r c) atTop

theorem distinctTop_iff (hRH : RiemannHypothesis) {r c : ℝ}
    (hr : 0 < r) (hu : r ≤ 1) (hc : r ≤ c) (a : ℝ) :
    distinctTop r c ≤ a ↔ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, distinctWords T r c ≤ a + ε := by
  have h := distinct_bounds hRH hr hu hc
  have hi : IsBoundedUnder (· ≤ ·) atTop (fun T => distinctWords T r c) :=
    ⟨1/r+r/3+1,h.mono fun _ ht => ht.2⟩
  have lo : IsCoboundedUnder (· ≤ ·) atTop (fun T => distinctWords T r c) :=
    isCoboundedUnder_le_of_eventually_le _ (x:=-2) (h.mono fun _ ht => ht.1)
  unfold distinctTop
  constructor
  · intro hb ε he
    exact (eventually_lt_of_limsup_lt (hb.trans_lt (lt_add_of_pos_right _ he)) hi).mono
      fun _ ht => ht.le
  intro hb
  exact le_of_forall_pos_le_add fun ε he =>
    limsup_le_of_le lo (hb ε he)

theorem mixed_iff_distinct (hRH : RiemannHypothesis) :
    MixedWordUpper ↔ ∀ r : ℝ, 0 < r → r < 1 → ∀ c : ℝ, 1 ≤ c → distinctTop r c ≤ 0 := by
  constructor
  · intro h r hr hu c hc
    have hrc := hu.le.trans hc
    rw [distinctTop_iff hRH hr hu.le hrc]
    intro ε he
    filter_upwards [h r hr hu c hc _ (half_pos he),
      (sameWords_limit hr hrc).eventually_const_le (sub_lt_self _ (half_pos he)),
      eventually_gt_atTop (0 : ℝ)] with T h₁ h₂ ht
    rw [mixed_labels_exact ht] at h₁
    linarith only [h₁,h₂]
  intro h r hr hu c hc ε he
  have hrc := hu.le.trans hc
  have hd := (distinctTop_iff hRH hr hu.le hrc 0).mp (h r hr hu c hc)
  filter_upwards [hd _ (half_pos he),
    (sameWords_limit hr hrc).eventually_le_const (lt_add_of_pos_right _ (half_pos he)),
    eventually_gt_atTop (0 : ℝ)] with T h₁ h₂ ht
  rw [mixed_labels_exact ht]
  linarith only [h₁,h₂]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.distinct_shift_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_shift_limit

/-- info: 'RiemannResearch.Analysis.AnnularPairs.distinct_ramp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_ramp

/-- info: 'RiemannResearch.Analysis.AnnularPairs.distinctTop_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinctTop_iff

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixed_iff_distinct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_iff_distinct

end RiemannResearch.Analysis.AnnularPairs
