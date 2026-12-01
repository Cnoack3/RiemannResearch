/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualSquareRootHorizontalTransfer
import RiemannResearch.Analysis.ActualZeroHorizontalRemainder
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import RiemannResearch.Analysis.OrdinateLagPhase

/-!
# Moving half-turns for actual zeta-zero occurrences

At square-root logarithmic frequency the horizontal correction is determined by
the marked quadratic Fourier sum. Reindex that sum by any permutation of the
zero occurrences. This gives an exact signed difference of marks and a residual
phase sum. Vanishing of the weighted phase error makes cancellation of the
signed difference equivalent to vanishing of the horizontal correction.
-/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

/-- Normalized quadratic horizontal displacement of one actual zero occurrence. -/
def quadraticCopyMark (T : ℝ) (i : Copies T) : ℝ :=
  (Real.log T / T) * (i.1.1.re - 1 / 2) ^ 2

/-- The signed mark difference after reindexing at the partner phase. -/
def halfTurnImbalance (T u : ℝ) (p : Equiv.Perm (Copies T)) : ℂ :=
  ∑ i, ((quadraticCopyMark T (p i) - quadraticCopyMark T i : ℝ) : ℂ) *
    phase u (copyOrdinate T (p i))

/-- The weighted phase error. Absolute marks keep the bound valid at every cutoff. -/
def halfTurnPhaseError (T u : ℝ) (p : Equiv.Perm (Copies T)) : ℝ :=
  ∑ i, |quadraticCopyMark T i| *
    ‖phase u (copyOrdinate T (p i)) + phase u (copyOrdinate T i)‖

theorem quadraticCopyMark_nonneg {T : ℝ} (hT : 1 ≤ T) (i : Copies T) :
    0 ≤ quadraticCopyMark T i :=
  mul_nonneg (div_nonneg (Real.log_nonneg hT) (by linarith)) (sq_nonneg _)

theorem normalized_quadratic_moment_eq_copies (T u : ℝ) :
    ((Real.log T / T : ℝ) : ℂ) * evenHorizontalMoment T u 1 =
      ∑ i : Copies T, (quadraticCopyMark T i : ℂ) * phase u (copyOrdinate T i) := by
  classical
  rw [evenHorizontalMoment, sum_eq_copies, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [quadraticCopyMark, copyOrdinate, Complex.ofReal_mul, Complex.ofReal_pow]
  norm_num
  ring

/-- The signed decomposition before bounding the phase remainder. -/
theorem halfTurn_signed_identity (T u : ℝ) (p : Equiv.Perm (Copies T)) :
    2 * (((Real.log T / T : ℝ) : ℂ) * evenHorizontalMoment T u 1) =
      halfTurnImbalance T u p +
        ∑ i, (quadraticCopyMark T i : ℂ) *
          (phase u (copyOrdinate T (p i)) + phase u (copyOrdinate T i)) := by
  classical
  let f (i : Copies T) := (quadraticCopyMark T i : ℂ) * phase u (copyOrdinate T i)
  have hp : ∑ i, f (p i) = ∑ i, f i := Equiv.sum_comp p f
  rw [normalized_quadratic_moment_eq_copies, two_mul]
  change (∑ i, f i) + (∑ i, f i) = _
  rw [← hp]
  conv_lhs => rhs; rw [hp]
  rw [halfTurnImbalance, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only [f]
  rw [Complex.ofReal_sub]
  ring

/-- Quantitative error in replacing twice the marked moment by the signed imbalance. -/
theorem halfTurn_residual_norm_le (T u : ℝ) (p : Equiv.Perm (Copies T)) :
    ‖2 * (((Real.log T / T : ℝ) : ℂ) * evenHorizontalMoment T u 1) -
      halfTurnImbalance T u p‖ ≤ halfTurnPhaseError T u p := by
  classical
  rw [halfTurn_signed_identity, add_sub_cancel_left]
  unfold halfTurnPhaseError
  exact (_root_.norm_sum_le _ _).trans_eq (by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs])

/-- The absolute matching cost is a sufficient bound on the signed imbalance. -/
theorem halfTurnImbalance_norm_le (T u : ℝ) (p : Equiv.Perm (Copies T)) :
    ‖halfTurnImbalance T u p‖ ≤
      ∑ i, |quadraticCopyMark T (p i) - quadraticCopyMark T i| := by
  classical
  unfold halfTurnImbalance
  exact (_root_.norm_sum_le _ _).trans_eq (by
    simp only [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs])

/-- A same-height permutation has phase error twice the full unsigned mark mass. -/
theorem halfTurnPhaseError_of_same_ordinate (T u : ℝ) (p : Equiv.Perm (Copies T))
    (hp : ∀ i, copyOrdinate T (p i) = copyOrdinate T i) :
    halfTurnPhaseError T u p = 2 * ∑ i, |quadraticCopyMark T i| := by
  classical
  unfold halfTurnPhaseError
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hp, ← two_mul, norm_mul, phase_norm]
  simp [mul_comm]

/-- An approximately translated ordinate realizes an antipodal phase, with an
explicit error linear in the ordinate mismatch. The translation may have either
sign, for instance plus or minus a half-period. -/
theorem halfTurn_phase_error_le (u a b h : ℝ) (hh : phase u h = -1) :
    ‖phase u b + phase u a‖ ≤ |u| * |b - (a + h)| := by
  have hadd : phase u (a + h) = phase u a * phase u h := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hh, mul_neg, mul_one] at hadd
  have hbound := OrdinateLagPhase.phase_norm_sub_le u b (a + h)
  have heq (t : ℝ) : OrdinateLagPhase.phase u t = phase u t := by
    simp only [OrdinateLagPhase.phase, phase, mul_comm Complex.I]
  simpa only [heq, hadd, sub_neg_eq_add] using hbound

/-- The target translation is the signed half-period in ordinate units. -/
theorem phase_half_period {u : ℝ} (hu : u ≠ 0) : phase u (Real.pi / u) = -1 := by
  have h : u * (Real.pi / u) = Real.pi := by field_simp
  rw [phase, h, Complex.exp_pi_mul_I]

/-- Given a moving occurrence permutation with negligible weighted antipodal
phase error, the square-root logarithmic endpoint is equivalent to cancellation
of its signed mark imbalance. The permutation hypothesis is explicit. -/
theorem sqrtLog_horizontal_transfer_iff_halfTurnImbalance {c : ℝ} {u : ℝ → ℝ}
    (hc : c ≠ 0)
    (hu : Tendsto (fun T => u T / Real.sqrt (Real.log T)) atTop (𝓝 c))
    (p : (T : ℝ) → Equiv.Perm (Copies T))
    (herr : Tendsto (fun T => halfTurnPhaseError T (u T) (p T)) atTop (𝓝 0)) :
    Tendsto (fun T => (landauSum T (u T) - ordinateSum T (u T)) / (T : ℂ))
        atTop (𝓝 0) ↔
      Tendsto (fun T => halfTurnImbalance T (u T) (p T)) atTop (𝓝 0) := by
  let Q (T : ℝ) := ((Real.log T / T : ℝ) : ℂ) * evenHorizontalMoment T (u T) 1
  let D (T : ℝ) := halfTurnImbalance T (u T) (p T)
  have hr : Tendsto (fun T => 2 * Q T - D T) atTop (𝓝 0) :=
    squeeze_zero_norm (fun T => halfTurn_residual_norm_le T (u T) (p T)) herr
  have htransfer := sqrtLog_horizontal_transfer_iff hc (0 : ℂ) hu
  simp only [mul_zero] at htransfer
  rw [htransfer]
  change Tendsto Q atTop (𝓝 0) ↔ Tendsto D atTop (𝓝 0)
  constructor
  · intro hQ
    have ht : Tendsto (fun T => 2 * Q T) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℂ))).mul hQ
    simpa only [sub_sub_cancel, sub_zero] using ht.sub hr
  · intro hD
    have ht : Tendsto (fun T => 2 * Q T) atTop (𝓝 0) := by
      simpa only [sub_add_cancel, zero_add] using hr.add hD
    have hh := (tendsto_const_nhds (x := (2 : ℂ)⁻¹)).mul ht
    simpa only [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
      one_mul, mul_zero] using hh

end RiemannResearch.Analysis.ActualZeroOrdinate
