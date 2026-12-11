import RiemannResearch.Analysis.StopLossExteriorPairs
import RiemannResearch.Analysis.WeightedCollisions
import RiemannResearch.RH.SparseParetoZeroMarks
import RiemannResearch.RH.ParetoPalmMultipleQuartic

/-! # A sufficient comparison with the prescribed reduced-Palm window

The exterior zero-pair count is unnormalized. A comparison at this scale,
on a fixed finite family of critical anchors, would detect every off-line
zero. This file proves the transfer implication and leaves the comparison
as an explicit hypothesis. For weighted collisions we also quantify the
charge at one fixed anchor and allow a vanishing additive error.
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

/-- The weighted floor depends on displacement. An additive error
tending to zero suffices. The anchors and coefficient stay fixed. -/
theorem rh_of_weighted_smallWindow_comparison {T e : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (he : Tendsto e atTop (𝓝 0))
    {F : Finset ℝ} {K : ℝ}
    (hv : ∀ c ∈ F, Tendsto (fun j => lcmPalmDeficit j c (Icc 0 (1 / 64))) atTop (𝓝 0))
    (hcomp : ∃ᶠ j in atTop, weightedCollisions (T j) ≤ e j + K * smallWindowSum F j) :
    RiemannHypothesis := by
  have hs : Tendsto (fun j => e j + K * smallWindowSum F j) atTop (𝓝 0) := by
    simpa using he.add ((smallWindowSum_tendsto hv).const_mul K)
  apply (cofinal_weightedCollisions_iff_RH hT).mp
  intro ε hε
  exact (hcomp.and_eventually (hs.eventually_lt_const hε)).mono
    fun _ h => h.1.trans_lt h.2

/-- Explicit charge at a single fixed anchor along a cofinal subsequence.
The factor two in the reflected charge pays for the additive error. -/
theorem reflected_weighted_smallWindow_floor {T e : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (he : Tendsto e atTop (𝓝 0))
    {F : Finset ℝ} (hF : F.Nonempty) {K : ℝ} (hK : 0 < K)
    (hcomp : ∃ᶠ j in atTop, weightedCollisions (T j) ≤ e j + K * smallWindowSum F j)
    {ρ : ℂ} {H : ℝ} (hρ : ρ ∈ cutoff H) (hoff : ρ.re ≠ 1 / 2) :
    ∃ c ∈ F, ∃ᶠ j in atTop,
      (zeroMult ρ : ℝ)^2 * |ρ.re - 1 / 2|^2 / (K * F.card) ≤
        lcmPalmDeficit j c (Icc 0 (1 / 64)) := by
  classical
  let q := (zeroMult ρ : ℝ)^2 * |ρ.re - 1 / 2|^2
  have hq : 0 < q := mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (multiplicity_pos hρ)))
    (sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hoff)))
  have hn : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  by_contra h
  have hsmall : ∀ᶠ j in atTop, ∀ c ∈ F, lcmPalmDeficit j c (Icc 0 (1 / 64)) <
      q / (K * F.card) := by
    apply (eventually_all_finset F).mpr
    intro c hc
    have hnf : ¬ ∃ᶠ j in atTop, q / (K * F.card) ≤
        lcmPalmDeficit j c (Icc 0 (1 / 64)) := fun hp => h ⟨c, hc, hp⟩
    exact (not_frequently.mp hnf).mono fun _ hx => lt_of_not_ge hx
  obtain ⟨j,hj,hheight,herr,hs⟩ := (hcomp.and_eventually
    ((hT.eventually_ge_atTop H).and ((he.eventually_lt_const hq).and hsmall))).exists
  have hfloor : 2*q ≤ weightedCollisions (T j) := by
    rw [show 2*q = 2 * (zeroMult ρ : ℝ)^2 * |ρ.re - 1 / 2|^2 by unfold q; ring]
    exact (reflected_floor_weightedCollisions hρ hoff).trans (weightedCollisions_mono hheight)
  have hcost : K * smallWindowSum F j ≤ q := by
    calc
      _ ≤ K * ∑ _c ∈ F, q / (K * F.card) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c hc => (hs c hc).le) hK.le
      _ = q := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  linarith only [hfloor, hj, herr, hcost]

open SparseMellin.ZeroQuadrature

/-- It also suffices to compare the scaled determinant to the window sum
directly. This avoids multiplying a vanishing Palm error by a row logarithm. -/
theorem rh_of_marked_smallWindow_comparison {T e : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (he : Tendsto e atTop (𝓝 0))
    {F : Finset ℝ} {K u : ℝ} (hu : u ≠ 0)
    (hv : ∀ c ∈ F, Tendsto (fun j => lcmPalmDeficit j c (Icc 0 (1 / 64))) atTop (𝓝 0))
    (hcomp : ∃ᶠ j in atTop, markedMass (T j) u ≤ e j + K * smallWindowSum F j) :
    RiemannHypothesis := by
  have hs : Tendsto (fun j => e j + K * smallWindowSum F j) atTop (𝓝 0) := by
    simpa using he.add ((smallWindowSum_tendsto hv).const_mul K)
  apply (cofinal_markedMass_iff_RH hu).mp
  intro ε hε H
  obtain ⟨j, hj, hh, heps⟩ := (hcomp.and_eventually
    ((hT.eventually_ge_atTop H).and (hs.eventually_lt_const hε))).exists
  exact ⟨T j, hh, hj.trans_lt heps⟩

/-- info: 'RiemannResearch.RH.Pareto.SparseComposite.offLine_fixed_window_of_exterior_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms offLine_fixed_window_of_exterior_comparison

end RiemannResearch.RH.Pareto.SparseComposite
