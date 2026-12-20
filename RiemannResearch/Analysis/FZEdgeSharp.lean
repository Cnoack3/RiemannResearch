import RiemannResearch.Analysis.FZEdgeSmooth
import RiemannResearch.Analysis.FZEdgeCutoff
import RiemannResearch.Analysis.FZCappedUpper
import RiemannResearch.Analysis.FZCappedResonance
import RiemannResearch.Analysis.BandSpectral
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.FZAnnularCapped
import Mathlib.Tactic

/-!
# No spectral concentration at the left endpoint of the high band

The bound is proved on the actual sharp cutoff through T. It extends
to the right of one by any fixed multiple of 1/log T. Neither
simplicity nor a pair-correlation assertion is used.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap

theorem edge_extension_of_RH (hRH : RiemannHypothesis) {B ε : ℝ}
    (hb : 0 ≤ B) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ T : ℝ in atTop,
      (∫ x in c..1 + B / Real.log T, foldedZeroPower T x) ≤ ε := by
  let δ := ε / (16*Real.pi)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨d,hd,hd',hloss⟩ := sharp_loss hδ
  obtain ⟨c,hc,hc',hmean⟩ := smooth_edge hRH hd hd' hb hδ
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hloss,hmean,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop B] with T h₁ h₂ ht hB
  let b := 1+B/Real.log T
  have hp := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hcb : c ≤ b := hc'.le.trans (le_add_of_nonneg_right (by positivity))
  have hb' : b ≤ 2 := by
    unfold b
    linarith [(div_le_one hl).mpr hB]
  let U := fun x => ordinateSum T (x*Real.log T)
  let V := fun x => trimmedWave T (d*T) (x*Real.log T)
  have hu : Continuous U := flatProjected_continuous T
  have hv : Continuous V :=
    (trimmedWave_cont T (d*T) (mul_pos hd hp) (mul_le_of_le_one_left hp.le hd')).comp
      (continuous_id.mul (continuous_const (y:=Real.log T)))
  have hi : IntervalIntegrable (fun x => ‖U x - V x‖^2) volume c b :=
    ((hu.sub hv).norm.pow 2).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x => ‖V x‖^2) volume c b :=
    (hv.norm.pow 2).intervalIntegrable _ _
  have hpt : (∫ x in c..b, ‖U x‖^2) ≤
      ∫ x in c..b, 2*(‖U x-V x‖^2 + ‖V x‖^2) := by
    apply intervalIntegral.integral_mono_on hcb
      ((hu.norm.pow 2).intervalIntegrable _ _) ((hi.add hj).const_mul _)
    intro x _
    have h := norm_add_le (U x-V x) (V x)
    rw [sub_add_cancel] at h
    apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    linarith only [sq_nonneg (‖U x-V x‖-‖V x‖)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hj] at hpt
  simp_rw [fold_power]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    div_le_iff₀ (flatBandMass_pos ht)]
  have ha : 8*(δ*(T*Real.log T)) = ε*flatBandMass T := by
    unfold δ flatBandMass
    ring
  change 2*(∫ x in c..b, ‖U x‖^2) ≤ _
  have h₃ : (∫ x in c..b, ‖U x-V x‖^2) ≤ δ*(T*Real.log T) := h₁ c b hc.le hcb hb'
  change (∫ x in c..b, ‖V x‖^2) ≤ δ*(T*Real.log T) at h₂
  linarith only [hpt,h₂,h₃,ha]

theorem edgeUpper_of_RH (hRH : RiemannHypothesis) : EdgeUpper := by
  intro ε he
  simpa using edge_extension_of_RH hRH (le_refl (0:ℝ)) he

theorem lowZeroPowerUpper_of_RH (hRH : RiemannHypothesis) : LowZeroPowerUpper :=
  low_of_edge hRH (edgeUpper_of_RH hRH)

theorem high_boundary_of_RH (hRH : RiemannHypothesis) {B : ℝ} (hb : 0 ≤ B) :
    Tendsto (fun T => ∫ x in (1:ℝ)..1 + B / Real.log T, foldedZeroPower T x)
      atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    have hl := Real.log_pos ht
    refine ha.trans_le (intervalIntegral.integral_nonneg
      (le_add_of_nonneg_right (by positivity)) ?_)
    intro x _
    rw [fold_power]
    exact div_nonneg (by positivity) (flatBandMass_pos ht).le
  · intro ε he
    obtain ⟨c,_,hc,h⟩ := edge_extension_of_RH hRH hb (half_pos he)
    filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T ht hT
    have hl := Real.log_pos hT
    refine lt_of_le_of_lt ?_ (ht.trans_lt (half_lt_self he))
    refine intervalIntegral.integral_mono_interval hc.le
      (le_add_of_nonneg_right (by positivity)) le_rfl ?_
      ((folded_continuous T).intervalIntegrable _ _)
    filter_upwards with x
    change 0 ≤ foldedZeroPower T x
    rw [fold_power]
    exact div_nonneg (by positivity) (flatBandMass_pos hT).le

/-- Conditional reduction. The only remaining spectral input is the
upper bound on each fixed high interval. -/
theorem capped_of_high (hRH : RiemannHypothesis) {α : ℝ} (ha : 0 < α)
    {d : ℝ → ℕ} (hd : Tendsto (fun T => (d T : ℝ) / Real.log T) atTop (𝓝 0))
    (hd₁ : ∀ᶠ T in atTop, 1 ≤ d T) (hh : HighZeroPowerUpper) :
    CappedUpper α d :=
  capped_of_edge_high hRH ha hd hd₁ (edgeUpper_of_RH hRH) hh

/-- info: 'RiemannResearch.Analysis.AnnularPairs.edge_extension_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge_extension_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.edgeUpper_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeUpper_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.lowZeroPowerUpper_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowZeroPowerUpper_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.high_boundary_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms high_boundary_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.capped_of_high' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capped_of_high

end RiemannResearch.Analysis.AnnularPairs
