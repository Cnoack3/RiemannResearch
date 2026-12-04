/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import RiemannResearch.Analysis.MontgomeryFejerCertificate

/-!
# Detecting an individual Mellin mark with two real harmonics

For the reflected and projected prime rows of the atlas, divide out the common
factor √2. At log-frequency u their difference is (cosh(ud)-1)cos(uγ).
Observe this real difference at log p and 2 log p, and square before summing
over actual occurrences. The second coordinate is the power p² of the same
prime. It is an auxiliary test of the sampled occurrence, not an independent
cell of the passage array.

This addresses single-mark detection in sections 6–8 of the December 4, 2026
note “Tracy–Widom, Airy/KPZ, and Mellin Rigidity”. The arithmetic estimate
that the unnormalised energy is cofinally small is an explicit RH equivalent.
-/

noncomputable section
open Zeta23
open scoped BigOperators

namespace RiemannResearch.Analysis.PrimePowerReflectedMarkDetector
open ActualZeroOrdinate ActualZeroCoshMass ZeroOrdinate MontgomeryFormFactor

/-- The actual reflected cosine row minus its projection, in cosine units. -/
def rowDefect (u : ℝ) (ρ : ℂ) : ℝ :=
  coshDefect u ρ * Real.cos (ρ.im * u)

/-- On the prime cells of the atlas this is the actual difference of the two observations. -/
theorem shared_step_sub_orbit (m j r : ℕ) (ρ : ℂ) :
    PrimePhasePassage.SharedArray.step .pareto m j r (ρ.re-1/2) ρ.im -
      PrimePhasePassage.SharedArray.step .orbit m j r (ρ.re-1/2) ρ.im =
      Real.sqrt 2 * rowDefect (PrimePhasePassage.SharedArray.logCell m j r) ρ := by
  simp only [PrimePhasePassage.SharedArray.step, PrimePhasePassage.SharedArray.View.amplitude,
    PrimePhasePassage.primeStep, PrimePhasePassage.SharedArray.logCell, rowDefect, coshDefect]
  rw [mul_comm (ρ.re - 1/2)]
  ring

/-- This polynomial identity minimizes the combined phase sensitivity of two harmonics. -/
theorem two_cosine_floor (t : ℝ) :
    (127 : ℝ)/256 ≤ Real.cos t ^ 2 + 16 * Real.cos (2*t) ^ 2 := by
  rw [Real.cos_two_mul]
  nlinarith only [sq_nonneg (128 * Real.cos t ^ 2 - 63)]

/-- The reflected pair from the functional equation yields the same real observation. -/
theorem rowDefect_reflect (u : ℝ) (ρ : ℂ) : rowDefect u (reflect ρ) = rowDefect u ρ := by
  unfold rowDefect coshDefect
  rw [reflect_im, reflect_re, show 1-ρ.re-1/2 = -(ρ.re-1/2) by ring, mul_neg, Real.cosh_neg]

def rowEnergy (u : ℝ) (ρ : ℂ) : ℝ := rowDefect u ρ ^ 2 + rowDefect (2*u) ρ ^ 2

theorem rowEnergy_nonneg (u : ℝ) (ρ : ℂ) : 0 ≤ rowEnergy u ρ := by
  unfold rowEnergy
  positivity

/-- With u = log p the two readings can equivalently use log p and log (p²). -/
theorem rowEnergy_prime_square (p : ℕ) (ρ : ℂ) :
    rowEnergy (Real.log (p : ℝ)) ρ = rowDefect (Real.log (p : ℝ)) ρ ^ 2 +
      rowDefect (Real.log ((p^2 : ℕ) : ℝ)) ρ ^ 2 := by
  simp only [rowEnergy, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]

/-- Damping of the fundamental cosine at a phase node cannot suppress the doubled probe. -/
theorem cosh_floor_le_rowEnergy (u : ℝ) (ρ : ℂ) :
    (127 : ℝ)/256 * coshDefect u ρ ^ 2 ≤ rowEnergy u ρ := by
  let A := coshDefect u ρ
  let B := coshDefect (2*u) ρ
  have hA : 0 ≤ A := coshDefect_nonneg _ _
  have hB : 4*A ≤ B := by
    dsimp [A,B,coshDefect]
    rw [mul_assoc, Real.cosh_two_mul]
    nlinarith only [Real.cosh_sq (u*(ρ.re-1/2)), sq_nonneg (Real.cosh (u*(ρ.re-1/2))-1)]
  have hBsq := mul_self_le_mul_self (by positivity : 0 ≤ 4*A) hB
  have hp := mul_le_mul_of_nonneg_right hBsq (sq_nonneg (Real.cos (2*(ρ.im*u))))
  have hc := mul_le_mul_of_nonneg_right (two_cosine_floor (ρ.im*u)) (sq_nonneg A)
  change _ ≤ (A * Real.cos (ρ.im*u)) ^ 2 + (B * Real.cos (ρ.im*(2*u))) ^ 2
  rw [show ρ.im*(2*u) = 2*(ρ.im*u) by ring]
  change (127 : ℝ)/256 * A^2 ≤ _
  nlinarith only [hp,hc]

/-- The exact energy readings of a zero and its reflection agree. -/
theorem rowEnergy_reflect (u : ℝ) (ρ : ℂ) : rowEnergy u (reflect ρ) = rowEnergy u ρ := by
  simp only [rowEnergy, rowDefect_reflect]

/-- Raw finite sum over every analytic occurrence at heights 0 < γ ≤ T. -/
def energy (T u : ℝ) : ℝ := realSum T (rowEnergy u)

theorem energy_monotone (u : ℝ) : Monotone (fun T => energy T u) := by
  intro S T hST
  unfold energy realSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (cutoff_subset_of_le hST)
  intro ρ _ _
  exact mul_nonneg (Nat.cast_nonneg _) (rowEnergy_nonneg _ _)

/-- An off-line root and its distinct functional-equation partner make two
nonnegative contributions with the same analytic multiplicity. -/
theorem reflected_pair_le_energy {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff T)
    (hoff : ρ.re ≠ 1/2) (u : ℝ) :
    2 * (zeroMult ρ : ℝ) * rowEnergy u ρ ≤ energy T u := by
  classical
  have hne : ρ ≠ reflect ρ := by
    intro h
    have hr := congrArg Complex.re h
    rw [reflect_re] at hr
    apply hoff
    linarith only [hr]
  have hs : ({ρ, reflect ρ} : Finset ℂ) ⊆ cutoff T :=
    Finset.insert_subset hρ (Finset.singleton_subset_iff.mpr (reflect_mem hρ))
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z : ℂ => (zeroMult z : ℝ)*rowEnergy u z)
    hs (fun z _ _ => mul_nonneg (Nat.cast_nonneg _) (rowEnergy_nonneg _ _))
  simp only [Finset.sum_insert (by simpa using hne : ρ ∉ ({reflect ρ} : Finset ℂ)),
    Finset.sum_singleton, rowEnergy_reflect, zetaSeam.mult_reflect ρ (mem_cutoff.mp hρ).1] at h
  change _ ≤ ∑ z ∈ cutoff T, (zeroMult z : ℝ)*rowEnergy u z
  linarith only [h]

/-- A uniform quartic floor independent of height, phase and the rest of the
configuration. Squaring the two labelled defects creates no inter-zero terms. -/
theorem off_line_quartic_floor {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff T)
    (hoff : ρ.re ≠ 1/2) (u : ℝ) :
    (127 : ℝ)/512 * (zeroMult ρ : ℝ) * (u*(ρ.re-1/2))^4 ≤ energy T u := by
  let x := u*(ρ.re-1/2)
  have hsq := Real.sq_div_two_le_cosh_sub_one x
  have h4 := mul_self_le_mul_self (by positivity : 0 ≤ x^2/2) hsq
  change x^2/2*(x^2/2) ≤ coshDefect u ρ * coshDefect u ρ at h4
  have hr : (127 : ℝ)/1024 * x^4 ≤ rowEnergy u ρ := by
    nlinarith only [h4, cosh_floor_le_rowEnergy u ρ]
  calc
    _ = 2 * (zeroMult ρ : ℝ) * ((127/1024 : ℝ)*x^4) := by dsimp [x]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hr (by positivity)).trans
      (reflected_pair_le_energy hρ hoff u)

/-- At a single fixed prime, cofinal smallness of the two labelled, real
prime-power discrepancies is equivalent to Mathlib's RH. -/
theorem cofinal_prime_energy_iff_RH {p : ℕ} (hp : p.Prime) :
    (∀ ε : ℝ, 0 < ε → ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ energy T (Real.log (p:ℝ)) < ε) ↔
      RiemannHypothesis := by
  have hcrit := cofinal_fejer_critical_line_iff_RH.symm.trans cofinal_fejer_critical_line_iff
  constructor
  · intro h
    apply hcrit.mpr
    intro H ρ hρ
    by_contra hoff
    have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hm : (0 : ℝ) < zeroMult ρ := by exact_mod_cast multiplicity_pos hρ
    have hx := mul_ne_zero hlog.ne' (sub_ne_zero.mpr hoff)
    let c := (127 : ℝ)/512 * (zeroMult ρ : ℝ) * (Real.log (p:ℝ)*(ρ.re-1/2))^4
    have hc : 0 < c := by dsimp [c]; positivity
    obtain ⟨T,hT,he⟩ := h c hc H
    exact (not_lt_of_ge (off_line_quartic_floor (cutoff_subset_of_le hT hρ) hoff _)) he
  · intro hRH ε hε B
    refine ⟨B,le_rfl,?_⟩
    have hz : energy B (Real.log (p : ℝ)) = 0 := by
      unfold energy realSum
      apply Finset.sum_eq_zero
      intro ρ hρ
      simp [rowEnergy,rowDefect,coshDefect,hcrit.mp hRH B ρ hρ]
    simpa only [hz] using hε

/--
info: 'RiemannResearch.Analysis.PrimePowerReflectedMarkDetector.cosh_floor_le_rowEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cosh_floor_le_rowEnergy

/--
info: 'RiemannResearch.Analysis.PrimePowerReflectedMarkDetector.off_line_quartic_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms off_line_quartic_floor

/--
info: 'RiemannResearch.Analysis.PrimePowerReflectedMarkDetector.cofinal_prime_energy_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_prime_energy_iff_RH

end RiemannResearch.Analysis.PrimePowerReflectedMarkDetector
