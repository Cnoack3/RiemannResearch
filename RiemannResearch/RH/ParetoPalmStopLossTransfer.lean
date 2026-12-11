import RiemannResearch.Analysis.StopLossExteriorPairs
import RiemannResearch.RH.ParetoPalmMultipleQuartic

/-! # A sufficient comparison with the prescribed reduced-Palm window

The exterior zero-pair count is unnormalized. A comparison at this scale,
on a fixed finite family of critical anchors, would detect every off-line
zero. This file proves the transfer implication and leaves the comparison
as an explicit hypothesis.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.SparseComposite
open QFullDivisorProjection ResidueMellin
open MellinFrequency (criticalPoint)
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.MontgomeryFormFactor
open RiemannResearch.Analysis.PrimeCountingWindow

/-- Sum on one window and a finite set of anchors independent of the stage. -/
def smallWindowSum (F : Finset ℝ) (j : ℕ) : ℝ :=
  ∑ c ∈ F, lcmPalmDeficit j c (Icc 0 (1 / 64))

private theorem smallWindowSum_tendsto {F : Finset ℝ}
    (hv : ∀ c ∈ F, Tendsto (fun j => lcmPalmDeficit j c (Icc 0 (1 / 64))) atTop (𝓝 0)) :
    Tendsto (smallWindowSum F) atTop (𝓝 0) := by
  classical
  unfold smallWindowSum
  simpa using tendsto_finsetSum F hv

/-- An error bounded strictly below two leaves a fixed margin. Cofinal
comparison with vanishing fixed-window traces then gives RH. -/
theorem rh_of_exterior_smallWindow_comparison {T d : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (hd : Tendsto d atTop (𝓝 0))
    {F : Finset ℝ} {b K : ℝ} (hb : b < 2)
    (hv : ∀ c ∈ F, Tendsto (fun j => lcmPalmDeficit j c (Icc 0 (1 / 64))) atTop (𝓝 0))
    (hcomp : ∃ᶠ j in atTop,
      (omittedCollisions (T j) (outsideStrip (d j)) : ℝ) ≤ b + K * smallWindowSum F j) :
    RiemannHypothesis := by
  have hsum : Tendsto (fun j => b + K * smallWindowSum F j) atTop (𝓝 b) := by
    simpa using (smallWindowSum_tendsto hv).const_mul K |>.const_add b
  apply (frequently_omittedCollisions_lt_two_iff_RH T d hT hd).mp
  apply (hcomp.and_eventually (hsum.eventually_lt_const hb)).mono
  intro j hj
  exact_mod_cast hj.1.trans_lt hj.2

/-- Under the same arithmetic comparison, a single off-line root forces a
positive fixed-window deficit infinitely often at one fixed critical anchor. -/
theorem offLine_fixed_window_of_exterior_comparison {T d : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (hd : Tendsto d atTop (𝓝 0))
    {F : Finset ℝ} (hF : ∀ c ∈ F, riemannZeta (criticalPoint c) = 0)
    {b K : ℝ} (hb : b < 2)
    (hcomp : ∃ᶠ j in atTop,
      (omittedCollisions (T j) (outsideStrip (d j)) : ℝ) ≤ b + K * smallWindowSum F j)
    {ρ : ℂ} {H : ℝ} (hρ : ρ ∈ cutoff H) (hoff : ρ.re ≠ 1 / 2) :
    ∃ c ∈ F, ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ j in atTop, ε ≤ lcmPalmDeficit j c (Icc 0 (1 / 64)) := by
  classical
  by_contra h
  have hv (c : ℝ) (hc : c ∈ F) :
      Tendsto (fun j => lcmPalmDeficit j c (Icc 0 (1 / 64))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hnf : ¬ ∃ᶠ j in atTop, ε ≤ lcmPalmDeficit j c (Icc 0 (1 / 64)) :=
      fun hh => h ⟨c, hc, ε, hε, hh⟩
    filter_upwards [not_frequently.mp hnf] with j hj
    have hp : 0 ≤ lcmPalmDeficit j c (Icc 0 (1 / 64)) :=
      integral_nonneg fun x => sub_nonneg.mpr (legal_le_palm_diagonal (hF c hc) (compositeIndex j) x)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hp] using lt_of_not_ge hj
  have hr := rh_of_exterior_smallWindow_comparison hT hd hb hv hcomp
  exact hoff ((cofinal_fejer_critical_line_iff.mp (cofinal_fejer_critical_line_iff_RH.mpr hr)) H ρ hρ)

/-- info: 'RiemannResearch.RH.Pareto.SparseComposite.offLine_fixed_window_of_exterior_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms offLine_fixed_window_of_exterior_comparison

end RiemannResearch.RH.Pareto.SparseComposite
