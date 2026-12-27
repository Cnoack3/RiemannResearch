/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergVanishing
import RiemannResearch.Analysis.QuadraticSelbergEdgeLaw
import RiemannResearch.Analysis.QuadraticSelbergEdge
import RiemannResearch.Analysis.QuadraticSelbergSingularity
import RiemannResearch.Analysis.QuadraticSelbergSeparation
import RiemannResearch.Analysis.QuadraticSelbergCauchy
import RiemannResearch.Analysis.QuadraticSelbergPairSeries
import RiemannResearch.Analysis.QuadraticSelbergSampling
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergLowFrequency
import RiemannResearch.Analysis.QuadraticSelbergSmallPrimes
import RiemannResearch.Analysis.QuadraticSelbergMass
import RiemannResearch.Analysis.SelbergSharp
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Exact endpoint of the arithmetic sine series

Under RH the upper endpoint of the positive singularities recovers
the total Mellin charge. The simple case gives the zero series. In the
other case the endpoint itself is singular, even for continuation from
one side. No assertion is made about the interior of the segment.

The final sign criterion concerns the germ at one specific point. Its
existence there is a further assertion, left open here.
-/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

open ArithmeticFunction Zeta23 SelbergSharp

/-- The shifted Dirichlet series of the limiting arithmetic samples.
The germ condition tests agreement only for positive real part. -/
def sineDirichlet (z : ℂ) : ℂ :=
  ∑' n : ℕ, (vonMangoldt n : ℂ) * (sineLimit n : ℂ) / (n : ℂ) ^ (1 + z)

theorem sineDirichlet_zero (rh : RiemannHypothesis) (hs : Simple) :
    sineDirichlet = fun _ => 0 := by
  have hp := (prime_decay_iff_localized rh).mpr ((simple_iff_localized rh).mp hs)
  have hz (n : ℕ) : sineLimit n = 0 :=
    tendsto_nhds_unique (tendsto_sineLimit rh n) (all_sine_zero_of_prime_decay rh hp n)
  funext z
  simp [sineDirichlet, hz]

local notation "J" => Set.Icc (-totalCharge) totalCharge

private theorem arithmetic_split (rh : RiemannHypothesis)
    (μ : Measure J) [IsProbabilityMeasure μ]
    (hs : ∀ n : ℕ, sineLimit n = sineSignal μ (Real.log n)) :
    ∃ A : ℂ → ℂ, (∀ z : ℂ, -(1 : ℝ) / 2 < z.re → AnalyticAt ℂ A z) ∧
      ∀ z : ℂ, 0 < z.re → sineDirichlet z = A z + poleTransform μ z := by
  obtain ⟨A,ha,he⟩ := sine_series_separation rh μ
  refine ⟨A,ha, fun z hz => ?_⟩
  rw [← he z hz, sampleDirichlet_eq, sineDirichlet]
  exact tsum_congr fun n => by rw [hs n]

theorem sineDirichlet_above (rh : RiemannHypothesis) {b : ℝ} (hb : totalCharge < b) :
    RightGerm sineDirichlet b := by
  obtain ⟨μ,hs,_⟩ := edge_law rh
  obtain ⟨A,ha,he⟩ := arithmetic_split rh (μ : Measure J) hs
  refine ⟨fun z => A z + poleTransform (μ : Measure J) z, ?_,
    Eventually.of_forall fun z hz => (he z hz).symm⟩
  exact (ha _ (by norm_num)).add (pole_above _ _ (by simpa using hb))

/-- A repeated zero forces a singularity at the actual endpoint. -/
theorem sineDirichlet_singular (rh : RiemannHypothesis) (hq : 0 < totalCharge) :
    ¬ RightGerm sineDirichlet totalCharge := by
  obtain ⟨μ,hs,_,_,hm⟩ := edge_law rh
  obtain ⟨A,ha,he⟩ := arithmetic_split rh (μ : Measure J) hs
  rintro ⟨F,hf,heq⟩
  apply no_rightGerm_of_moments (μ : Measure J) hq hm
  refine ⟨fun z => F z - A z, hf.sub (ha _ (by norm_num)), ?_⟩
  filter_upwards [heq] with z hz hp
  rw [hz hp, he z hp, add_sub_cancel_left]

/-- The singularities above any nonnegative threshold determine exactly
whether the dilation cap holds there. -/
theorem cap_iff_germs (rh : RiemannHypothesis) {h : ℝ} (hh : 0 ≤ h) :
    DilationCap residual h ↔ ∀ b : ℝ, h < b → RightGerm sineDirichlet b := by
  rw [sharp_threshold rh]
  exact ⟨fun hq _ hb => sineDirichlet_above rh (hq.trans_lt hb),
    fun hg => le_of_not_gt fun hlt => sineDirichlet_singular rh (hh.trans_lt hlt) (hg _ hlt)⟩

/-- The prime-two sign is equivalent to continuation at one point. -/
theorem two_iff_germ (rh : RiemannHypothesis) :
    sineLimit 2 ≤ 0 ↔ RightGerm sineDirichlet totalCharge := by
  rw [← simple_iff_two_nonpositive rh]
  constructor
  · intro hs
    rw [sineDirichlet_zero rh hs]
    exact ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun _ _ => rfl⟩
  · intro hg
    rw [simple_iff_localized rh, sharp_threshold rh]
    exact le_of_not_gt fun h => sineDirichlet_singular rh h hg

/-- Quantitative form. It suffices to check the interval below 1/2. -/
theorem two_le_of_germs (rh : RiemannHypothesis) {h : ℝ} (hh : 0 ≤ h)
    (hg : ∀ b : ℝ, h < b → b < 1/2 → RightGerm sineDirichlet b) :
    sineLimit 2 ≤ Real.log 2 * h ^ 2 := by
  have hq : totalCharge ≤ h := le_of_not_gt fun hlt =>
    sineDirichlet_singular rh (hh.trans_lt hlt) (hg _ hlt (totalCharge_lt_half rh))
  exact (two_le_charge_sq rh (tendsto_sineLimit rh 2)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ totalCharge_nonneg hq _)
      (Real.log_nonneg (by norm_num)))

/-- Under RH the two cases are mutually exclusive. The second case has
strictly positive response and a genuine local obstruction. -/
theorem endpoint_dichotomy (rh : RiemannHypothesis) :
    (Simple ∧ totalCharge = 0 ∧ sineLimit 2 = 0 ∧ sineDirichlet = fun _ => 0) ∨
    (¬ Simple ∧ 0 < totalCharge ∧ totalCharge < 1/2 ∧ 0 < sineLimit 2 ∧
      sineLimit 2 ≤ Real.log 2 * totalCharge ^ 2 ∧
      ¬ RightGerm sineDirichlet totalCharge) := by
  by_cases hs : Simple
  · have hl := (simple_iff_localized rh).mp hs
    have hq := (sharp_threshold rh 0).mp hl
    have hp := (prime_decay_iff_localized rh).mpr hl
    exact Or.inl ⟨hs, le_antisymm hq totalCharge_nonneg,
      tendsto_nhds_unique (tendsto_sineLimit rh 2) (all_sine_zero_of_prime_decay rh hp 2),
      sineDirichlet_zero rh hs⟩
  · have hq := lt_of_not_ge (mt ((sharp_threshold rh 0).mpr) (mt
      (simple_iff_localized rh).mpr hs))
    exact Or.inr ⟨hs, hq, totalCharge_lt_half rh,
      lt_of_not_ge (mt (simple_iff_two_nonpositive rh).mpr hs),
      two_le_charge_sq rh (tendsto_sineLimit rh 2), sineDirichlet_singular rh hq⟩

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sineDirichlet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineDirichlet

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sineDirichlet_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineDirichlet_zero

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sineDirichlet_above' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineDirichlet_above

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sineDirichlet_singular'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineDirichlet_singular

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.cap_iff_germs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cap_iff_germs

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.two_iff_germ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_iff_germ

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.two_le_of_germs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_le_of_germs

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.endpoint_dichotomy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_dichotomy

end RiemannResearch.Analysis.QuadraticSelbergWindow
