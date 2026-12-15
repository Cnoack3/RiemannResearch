import RiemannResearch.Analysis.SignedVoidSmallGapDeficit
import RiemannResearch.Analysis.ActualVoidGapTransfer
import RiemannResearch.Analysis.ActualPrimeContourVoidSlope
import RiemannResearch.Analysis.SineFredholmSmallWidth
import RiemannResearch.Analysis.ActualConsecutiveTieDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The signed void comparison in terms of height limsups

Source: the user-selected Compact Orbit statement on void probabilities.
The eventual unit interval bound makes both real-valued limsups legitimate.
Keep the exact sine remainder before taking the quartic estimate.
-/

noncomputable section
open Filter Set Zeta23 MeasureTheory
open scoped Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap

/-- The zero-free window event is contained in the interval of starting
heights. This probability bound needs no assumption on the base height. -/
theorem unfoldedVoid_mem_unit {T q : ℝ} (A : ℝ) (hT : 1 < T) (hq : 0 ≤ q) :
    unfoldedVoid A T q ∈ Icc (0 : ℝ) 1 := by
  have ht : 0 < T := zero_lt_one.trans hT
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hw := div_nonneg hq hs.le
  unfold unfoldedVoid primeVoidFraction
  refine ⟨div_nonneg measureReal_nonneg ht.le, (div_le_one ht).mpr ?_⟩
  have hsub : {t : ℝ | t ∈ Ioo 0 (T - q / unfoldingScale T) ∧
      primePrefix A (t + q / unfoldingScale T) = primePrefix A t} ⊆ Ioo 0 T := by
    intro t h
    exact ⟨h.1.1, h.1.2.trans_le (sub_le_self _ hw)⟩
  have hfin : volume (Ioo 0 T) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  exact (measureReal_mono (μ := volume) hsub hfin).trans_eq (by
    rw [Real.volume_real_Ioo, sub_zero, max_eq_left ht.le])

/-- The exact signed sine remainder bounds the upper height limit. -/
theorem limsup_sineVoid_deficit_le_remainder {A q : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hq : 0 ≤ q) :
    limsup (fun T : ℝ => sineFredholmVoid q - unfoldedVoid A T q) atTop ≤
      sineFredholmVoid q - (1 - q) := by
  have hlo : IsBoundedUnder (· ≥ ·) atTop
      (fun T : ℝ => sineFredholmVoid q - unfoldedVoid A T q) := by
    refine ⟨sineFredholmVoid q - 1, eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact sub_le_sub_left (unfoldedVoid_mem_unit A hT hq).2 _
  have hhi : IsBoundedUnder (· ≤ ·) atTop
      (fun T : ℝ => sineFredholmVoid q - unfoldedVoid A T q) := by
    refine ⟨sineFredholmVoid q, eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact sub_le_self _ (unfoldedVoid_mem_unit A hT hq).1
  apply (limsup_le_iff hlo.isCoboundedUnder_le hhi).mpr
  intro b hb'
  filter_upwards [eventually_unfoldedVoid_gt_linear hA hb hq
    (sub_pos.mpr hb')] with T ht
  linarith only [ht]

/-- The quartic bound in the height-limsup formulation. -/
theorem limsup_sineVoid_deficit_le_quartic {A q : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hq : 0 < q) (hq₁ : q ≤ 1) :
    limsup (fun T : ℝ => sineFredholmVoid q - unfoldedVoid A T q) atTop ≤
      (Real.pi ^ 2 / 3) * Real.exp (Real.pi ^ 2 / 3) * q ^ 4 :=
  (limsup_sineVoid_deficit_le_remainder hA hb hq.le).trans
    (abs_le.mp (sineFredholmVoid_sub_linear_bound hq hq₁)).2

/-- Only the opposite, upper comparison on a set of positive rational
widths accumulating at zero is assumed. -/
theorem simpleCriticalDensity_of_limsup_sineVoid {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅)
    (hvoid : ∀ δ : ℝ, 0 < δ → ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < δ ∧
      limsup (fun T : ℝ => unfoldedVoid A T q) atTop ≤ sineFredholmVoid q) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply simpleCriticalDensity_of_smallRationalSineVoidUpper hA hb
  intro δ hδ
  obtain ⟨q, hq, hδq, hu⟩ := hvoid δ hδ
  refine ⟨q, hq, hδq, ?_⟩
  intro ε hε
  have hbd : IsBoundedUnder (· ≤ ·) atTop (fun T : ℝ => unfoldedVoid A T q) := by
    refine ⟨1, eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact (unfoldedVoid_mem_unit A hT hq.le).2
  exact eventually_lt_of_limsup_lt (hu.trans_lt (lt_add_of_pos_right _ hε)) hbd

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.limsup_sineVoid_deficit_le_remainder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limsup_sineVoid_deficit_le_remainder

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.limsup_sineVoid_deficit_le_quartic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limsup_sineVoid_deficit_le_quartic

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.simpleCriticalDensity_of_limsup_sineVoid'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCriticalDensity_of_limsup_sineVoid

end RiemannResearch.Analysis.PrimeCountingWindow
