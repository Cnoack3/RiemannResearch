/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergLowFrequency
import RiemannResearch.Analysis.QuadraticSelbergMass
import RiemannResearch.Analysis.QuadraticSelbergFixedPrime
import RiemannResearch.Analysis.QuadraticSelbergExcess
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.QuadraticSelbergSamples
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.SelbergSharp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# A one-sided simplicity test at the prime two

The total charge estimate places the late phases at log 2 inside
[-π/2, π/2]. The arithmetic sine average therefore measures the
second moment up to explicit positive constants. A one-sided upper
estimate at this single, unscaled frequency suffices for simplicity
and for vanishing at every individual prime logarithm. The same
implication holds at log 3 by the full first-lobe inequality.

RH is used for the Mellin expansion and the total charge bound.
The required one-sided upper estimate is left as an explicit input.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open SelbergSharp

private theorem two_phase (rh : RiemannHypothesis) :
    Real.log 2 * totalCharge < Real.pi / 2 := by
  refine (mul_lt_mul_of_pos_left (totalCharge_lt rh)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))).trans ?_
  linarith only [Real.log_two_lt_d9, Real.pi_gt_d2]

/-- At the ordinary prime-two frequency the comparison constants are
independent of the zeros, including their multiplicities. -/
theorem two_response_bounds (rh : RiemannHypothesis) {r : ℝ}
    (ht : Tendsto (sineResponse residual 2) atTop (𝓝 r)) :
    2 * Real.log 2 / Real.pi * energy ≤ r ∧ r ≤ Real.log 2 * energy := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := Real.pi / (2 * Real.log 2)
  have hb : totalCharge < B := by
    apply (lt_div_iff₀ (by positivity : 0 < 2 * Real.log 2)).mpr
    linarith only [two_phase rh]
  have he : Real.log 2 * B = Real.pi / 2 := by
    unfold B
    field_simp
  have hc : Real.sin (Real.log 2 * B) / B = 2 * Real.log 2 / Real.pi := by
    rw [he, Real.sin_pi_div_two, one_div]
    exact inv_div _ _
  have h (ε : ℝ) (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop,
      2 * Real.log 2 / Real.pi * energy - ε ≤ sineResponse residual 2 M ∧
      sineResponse residual 2 M ≤ Real.log 2 * energy + ε := by
    have hu := low_bounds rh hp hb (he.trans_le (half_lt_self Real.pi_pos).le) hε
    rw [hc] at hu
    simpa only [sineResponse, frequencyMean, Nat.cast_ofNat] using hu
  constructor
  · by_contra! hlt
    have hpos := half_pos (sub_pos.mpr hlt)
    obtain ⟨M, ⟨hlo, _⟩, hm⟩ := ((h _ hpos).and
      (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hpos)))).exists
    linarith only [hlo, hm]
  · by_contra! hlt
    have hpos := half_pos (sub_pos.mpr hlt)
    obtain ⟨M, ⟨_, hhi⟩, hm⟩ := ((h _ hpos).and
      (ht.eventually (lt_mem_nhds (sub_lt_self _ hpos)))).exists
    linarith only [hhi, hm]

theorem two_iff_localized (rh : RiemannHypothesis) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ M : ℕ in atTop, sineResponse residual 2 M ≤ ε) ↔
      DilationCap residual 0 := by
  apply log_iff_localized rh (by norm_num)
  norm_num only [Nat.cast_ofNat]
  exact (two_phase rh).trans (half_lt_self Real.pi_pos)

theorem three_iff_localized (rh : RiemannHypothesis) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ M : ℕ in atTop, sineResponse residual 3 M ≤ ε) ↔
      DilationCap residual 0 := by
  apply log_iff_localized rh (by norm_num)
  norm_num only [Nat.cast_ofNat]
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 2 * 2)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h
  refine (mul_lt_mul_of_pos_left (totalCharge_lt rh)
    (Real.log_pos (by norm_num : (1 : ℝ) < 3))).trans ?_
  linarith only [h, Real.log_two_lt_d9, Real.pi_gt_d2]

theorem simple_of_two (rh : RiemannHypothesis)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ᶠ M : ℕ in atTop, sineResponse residual 2 M ≤ ε) :
    Simple :=
  simple_of_localized rh ((two_iff_localized rh).mp hc)

/-- The single hypothesis at two forces full convergence to zero
at all integer logarithms, in particular at every fixed prime. -/
theorem all_sines_of_two (rh : RiemannHypothesis)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ᶠ M : ℕ in atTop, sineResponse residual 2 M ≤ ε)
    (p : ℕ) : Tendsto (sineResponse residual p) atTop (𝓝 0) := by
  have hz := residual_zero rh ((localized_iff_simple rh).mp ((two_iff_localized rh).mp hc))
  have ht := (Complex.continuous_im.tendsto _).comp (zero_primeResponse hz p)
  rw [Complex.zero_im] at ht
  exact ht.congr' (Eventually.of_forall fun M => (sineResponse_eq residual p M).symm)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.two_response_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_response_bounds

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.two_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_iff_localized

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.three_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_iff_localized

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.simple_of_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_two

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.all_sines_of_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_sines_of_two

end RiemannResearch.Analysis.QuadraticSelbergWindow
