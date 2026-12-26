/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualDyadicInghamOccupiedBoundary
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.OrbitDyadicFourier
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The inclusive Selberg tilt under RH

The Compact Orbit statement “All positive tilts attain their maximum at the boundary”
on https://riemann-compact-orbit.dreamymeter1.chatgpt.site/current-proofs
uses the normalization of `eventually_quarter_tilt_lt_lamzouri`. Here RH gives
the exact profile at every nonempty cutoff. Conversely, at a single fixed
positive displacement, exact vanishing along unbounded heights forces RH.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The inclusive half-plane count as a fraction of all zero occurrences,
with exponential tilt in the scaled displacement. -/
def normalizedSelbergTilt (T b y : ℝ) : ℝ :=
  (rightInclusiveCount T (1 / 2 + y / Real.log T) / (Ncount 0 T : ℝ)) *
    Real.exp (b * y)

/-- RH keeps the entire multiplicity at the boundary and removes it at every
positive displacement. No sign condition on the tilt is needed. -/
theorem normalizedSelbergTilt_eq_of_RH (hRH : RiemannHypothesis) {T : ℝ}
    (hN : 0 < Ncount 0 T) (b : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    normalizedSelbergTilt T b y = if y = 0 then 1 else 0 := by
  rw [normalizedSelbergTilt, orbit_inclusive_exact hRH]
  rcases hy.eq_or_lt with h | h
  · subst y
    have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    simp [div_self hn]
  · have hσ : (1 : ℝ) / 2 < 1 / 2 + y / Real.log T :=
      lt_add_of_pos_right _ (div_pos h (Real.log_pos (one_lt_height_of_count_pos hN)))
    rw [if_neg (not_le.mpr hσ), zero_div, zero_mul, if_neg h.ne']

/-- The maximum on the closed half-line is one and is attained only at zero.
This applies in particular to the slopes 1/4 and 169/210. -/
theorem normalizedSelbergTilt_max_of_RH (hRH : RiemannHypothesis) {T : ℝ}
    (hN : 0 < Ncount 0 T) (b : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    normalizedSelbergTilt T b y ≤ 1 ∧ (normalizedSelbergTilt T b y = 1 ↔ y = 0) := by
  rw [normalizedSelbergTilt_eq_of_RH hRH hN b hy]
  by_cases h : y = 0 <;> simp [h]

/-- The strict quarter-tilt bound at each nonempty height, in the notation
of the displayed estimate. -/
theorem quarter_tilt_lt_of_RH (hRH : RiemannHypothesis) {T y : ℝ}
    (hN : 0 < Ncount 0 T) (hy : 0 < y) :
    Real.exp (y / 4) * (rightInclusiveCount T (1 / 2 + y / Real.log T) /
      (Ncount 0 T : ℝ)) < 271749 / 1000000 := by
  rw [mul_comm, show y / 4 = 1 / 4 * y by ring]
  change normalizedSelbergTilt T (1 / 4) y < _
  rw [normalizedSelbergTilt_eq_of_RH hRH hN _ hy.le, if_neg hy.ne']
  norm_num

/-- Exact vanishing at one fixed positive displacement, even just along
unbounded heights, is equivalent to RH. The tilt may vary with height. -/
theorem frequently_normalizedSelbergTilt_zero_iff_RH (b : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    (∃ᶠ T : ℝ in atTop, normalizedSelbergTilt T (b T) y = 0) ↔ RiemannHypothesis := by
  constructor
  · intro hf
    have right (H : ℝ) (ρ : ℂ) (hm : ρ ∈ cutoff H) : ρ.re ≤ 1 / 2 := by
      by_contra! ht
      have hlarge : ∀ᶠ T : ℝ in atTop, y / (ρ.re - 1 / 2) < Real.log T :=
        Real.tendsto_log_atTop.eventually (eventually_gt_atTop _)
      obtain ⟨T, hz, hN, hHT, hlog⟩ := (hf.and_eventually
        (eventually_count_pos.and ((eventually_ge_atTop H).and hlarge))).exists
      have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      have hc : rightInclusiveCount T (1 / 2 + y / Real.log T) = 0 := by
        simpa [normalizedSelbergTilt, mul_eq_zero, div_eq_zero_iff, hn, Real.exp_ne_zero] using hz
      obtain ⟨hρ, him, htop⟩ := mem_cutoff.mp hm
      have hlt := (rightInclusiveCount_eq_zero_iff _ _).mp hc ρ
        (mem_cutoff.mpr ⟨hρ, him, htop.trans hHT⟩)
      have hsmall : y / Real.log T < ρ.re - 1 / 2 := by
        apply (div_lt_iff₀ (Real.log_pos (one_lt_height_of_count_pos hN))).mpr
        rw [mul_comm]
        exact (div_lt_iff₀ (sub_pos.mpr ht)).mp hlog
      linarith only [hlt, hsmall]
    apply (MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH).mp
    intro H ρ hρ
    have hl := right H _ (reflect_mem hρ)
    rw [reflect_re] at hl
    exact le_antisymm (right H ρ hρ) (by linarith only [hl])
  · intro hRH
    refine (eventually_count_pos.mono ?_).frequently
    intro T hN
    rw [normalizedSelbergTilt_eq_of_RH hRH hN _ hy.le, if_neg hy.ne']

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.normalizedSelbergTilt_eq_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalizedSelbergTilt_eq_of_RH

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.normalizedSelbergTilt_max_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalizedSelbergTilt_max_of_RH

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.quarter_tilt_lt_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarter_tilt_lt_of_RH

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.frequently_normalizedSelbergTilt_zero_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frequently_normalizedSelbergTilt_zero_iff_RH

end RiemannResearch.Analysis.ActualZeroOrdinate
