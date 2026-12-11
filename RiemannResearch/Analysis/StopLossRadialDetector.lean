import RiemannResearch.Analysis.StopLossExteriorPairs
import RiemannResearch.Analysis.DyadicMovingRadialDetector

/-! # The signed moving-radius detector and exterior factorial pairs

Both tests include roots on the vertical edges and exclude the lower height.
A dyadic scan tests its own block. A cofinal sequence of cumulative scans
tests every fixed positive ordinate.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate SignedPrimeRadialCount MontgomeryFormFactor

/-- Inclusive vertical boundary, open lower height. The upper height is
imposed by the prefix argument to omittedCollisions. -/
def inclusiveWindowExterior (a d : ℝ) : Set ℂ :=
  {z | a < z.im ∧ d ≤ |z.re - 1 / 2|}

theorem exteriorWindow_lt_two_iff (a b : ℝ) {d : ℝ} (hd : 0 < d) :
    omittedCollisions b (inclusiveWindowExterior a d) < 2 ↔
      ∀ ρ ∈ cutoff b, a < ρ.im → |ρ.re - 1 / 2| < d := by
  classical
  constructor
  · intro hh ρ hρ hi
    by_contra! he
    have hoff : ρ.re ≠ 1 / 2 := by
      intro hl
      rw [hl, sub_self, abs_zero] at he
      exact hd.not_ge he
    have pair := reflected_floor_omittedCollisions hρ hoff
      (show ρ ∈ inclusiveWindowExterior a d from ⟨hi, he⟩)
    have hm : 1 ≤ (zeroMult ρ)^2 := Nat.succ_le_of_lt (pow_pos (multiplicity_pos hρ) 2)
    omega
  · intro h
    have no (z : ℂ) (hz : z ∈ cutoff b) : z ∉ inclusiveWindowExterior a d :=
      fun he => (h z hz he.1).not_ge he.2
    have hz : omittedCollisions b (inclusiveWindowExterior a d) = 0 := by
      unfold omittedCollisions
      apply Finset.sum_eq_zero
      intro z hzc
      apply Finset.sum_eq_zero
      intro t ht
      simp [no z hzc, no t ht]
    omega

/-- The same finite exterior rectangle triggers both tests. Taking radii
just above the target respects multiple roots on its boundary. -/
theorem eventually_detector_lt_one_iff_exteriorPairs {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (detectorRadius d), ‖windowDetector a b r‖ < 1 ↔
      omittedCollisions b (inclusiveWindowExterior a d) < 2 := by
  filter_upwards [eventually_windowDetector_lt_one_iff hab hd] with r hr
  exact hr.trans (exteriorWindow_lt_two_iff a b hd).symm

/-- This is an absolute detector reading at a moving radius. The use of
prefixes ensures that a fixed off-line root cannot exit through the lower edge. -/
theorem frequently_prefixDetector_lt_one_iff_RH (T d : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (hd : Tendsto d atTop (𝓝 0)) (hdp : ∀ᶠ j in atTop, 0 < d j) :
    (∃ᶠ j in atTop, ∀ᶠ r in 𝓝[>] (detectorRadius (d j)), ‖windowDetector 0 (T j) r‖ < 1) ↔
      RiemannHypothesis := by
  have hcrit := cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH
  rw [← hcrit]
  classical
  constructor
  · intro hf H ρ hρ
    by_contra hoff
    have hdist := abs_pos.mpr (sub_ne_zero.mpr hoff)
    obtain ⟨j, hj, hcut, h0, hp, hthin⟩ :=
      (hf.and_eventually ((hT.eventually_ge_atTop H).and ((hT.eventually_ge_atTop 0).and
        (hdp.and (hd.eventually_lt_const hdist))))).exists
    obtain ⟨r, hr, he⟩ := (hj.and (eventually_windowDetector_lt_one_iff h0 hp)).exists
    obtain ⟨hz, hi, hH⟩ := mem_cutoff.mp hρ
    exact (he.mp hr ρ (mem_cutoff.mpr ⟨hz, hi, hH.trans hcut⟩) hi).not_ge hthin.le
  · intro hall
    apply Filter.Eventually.frequently
    filter_upwards [hT.eventually_ge_atTop 0, hdp] with j h0 hp
    filter_upwards [eventually_windowDetector_lt_one_iff h0 hp] with r hr
    apply hr.mpr
    intro ρ hρ _
    simpa [hall (T j) ρ hρ] using hp

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.frequently_prefixDetector_lt_one_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frequently_prefixDetector_lt_one_iff_RH

end RiemannResearch.Analysis.PrimeCountingWindow
