/-
Copyright (c) 2026 Christian Noack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Noack
-/
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Exact algebra of a compressed spectral projection

The RH/DPP consumer takes `P` to be a full spectral projection and `M` to
be multiplication by the indicator of an observation window. The compression
is generally a positive contraction rather than another projection. The exact
defect is the square of the leakage operator; no boundary term is dropped.

These are standard projection identities. Their DPP interpretation is the
window-number variance in Hough--Krishnapur--Peres--Virag, *Determinantal
Processes and Independence*, Probability Surveys 3 (2006), 206--229,
https://doi.org/10.1214/154957806000000078.

This sibling complements `ProjectionCompressionDefect.lean`, which owns the
real-Hilbert-space vector-energy identities. It does not identify any operator
with zeta zeros, nor assert that compression preserves idempotence.
-/

namespace RiemannResearch.Analysis.SpectralProjectionCompressionAlgebra

section Algebra

variable {R : Type*} [Ring R] [StarRing R]

/-- Compression by a window projection. -/
def compression (M P : R) : R := M * P * M

/-- The component sent outside the observation window. -/
def leakage (M P : R) : R := (1 - M) * P * M

omit [StarRing R] in
theorem leakage_eq_difference (M P : R) :
    leakage M P = P * M - compression M P := by
  unfold leakage compression
  noncomm_ring

theorem star_compression (M P : R)
    (hMstar : star M = M) (hPstar : star P = P) :
    star (compression M P) = compression M P := by
  simp only [compression, star_mul, hMstar, hPstar, mul_assoc]

omit [StarRing R] in
theorem complement_mul_self (M : R) (hM : M * M = M) :
    (1 - M) * (1 - M) = 1 - M := by
  calc
    (1 - M) * (1 - M) = 1 - M - M + M * M := by noncomm_ring
    _ = 1 - M := by rw [hM]; noncomm_ring

/-- Exact factorization retaining the full leakage term. -/
theorem compression_defect_eq_star_leakage_mul_leakage (M P : R)
    (hM : M * M = M) (hP : P * P = P)
    (hMstar : star M = M) (hPstar : star P = P) :
    compression M P - compression M P * compression M P =
      star (leakage M P) * leakage M P := by
  have hC : compression M P * compression M P = (M * P * M) * (P * M) := by
    unfold compression
    calc
      (M * P * M) * (M * P * M) = (M * P) * (M * M) * (P * M) := by
        noncomm_ring
      _ = (M * P * M) * (P * M) := by rw [hM]
  symm
  calc
    star (leakage M P) * leakage M P =
        (M * P * (1 - M)) * ((1 - M) * P * M) := by
      simp only [leakage, star_mul, star_sub, star_one, hMstar, hPstar, mul_assoc]
    _ = (M * P) * ((1 - M) * (1 - M)) * P * M := by noncomm_ring
    _ = (M * P) * (1 - M) * P * M := by rw [complement_mul_self M hM]
    _ = M * (P * P) * M - (M * P * M) * (P * M) := by noncomm_ring
    _ = M * P * M - (M * P * M) * (P * M) := by rw [hP]
    _ = compression M P - compression M P * compression M P := by
      rw [hC]
      rfl

/-- The precise algebraic dependency needed to turn a zero defect into zero
leakage is stated explicitly. C-star rings satisfy this faithful-star property. -/
theorem compression_idempotent_iff_commute_of_faithful_star (M P : R)
    (hM : M * M = M) (hP : P * P = P)
    (hMstar : star M = M) (hPstar : star P = P)
    (hfaithful : ∀ x : R, star x * x = 0 → x = 0) :
    compression M P * compression M P = compression M P ↔ M * P = P * M := by
  constructor
  · intro hC
    have hLsquare : star (leakage M P) * leakage M P = 0 := by
      rw [← compression_defect_eq_star_leakage_mul_leakage M P hM hP hMstar hPstar,
        hC, sub_self]
    have hL : leakage M P = 0 := hfaithful _ hLsquare
    have hPM : P * M = compression M P := by
      rw [leakage_eq_difference] at hL
      exact sub_eq_zero.mp hL
    have hMP : M * P = compression M P := by
      have hs := congrArg star hPM
      simpa only [star_mul, hMstar, hPstar,
        star_compression M P hMstar hPstar] using hs
    exact hMP.trans hPM.symm
  · intro hcomm
    have hC : compression M P = P * M := by
      unfold compression
      rw [hcomm, mul_assoc, hM]
    have hL : leakage M P = 0 := by
      rw [leakage_eq_difference, hC, sub_self]
    have hdef := compression_defect_eq_star_leakage_mul_leakage
      M P hM hP hMstar hPstar
    rw [hL, star_zero, zero_mul] at hdef
    exact (sub_eq_zero.mp hdef).symm

end Algebra

section CStar

variable {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]

/-- Faithfulness is derived from the C-star norm identity, rather than imposed
as an extra assumption in the operator-algebra specialization. -/
theorem cstar_star_mul_self_eq_zero (x : R) (hx : star x * x = 0) : x = 0 := by
  have hn : ‖x‖ * ‖x‖ = 0 := by
    calc
      ‖x‖ * ‖x‖ = ‖star x * x‖ := (CStarRing.norm_star_mul_self (x := x)).symm
      _ = 0 := by rw [hx, norm_zero]
  rcases mul_eq_zero.mp hn with h | h <;> exact norm_eq_zero.mp h

/-- For C-star rings, idempotence of the
compression is equivalent to commutation of the two projections. -/
theorem compression_idempotent_iff_commute (M P : R)
    (hM : M * M = M) (hP : P * P = P)
    (hMstar : star M = M) (hPstar : star P = P) :
    compression M P * compression M P = compression M P ↔ M * P = P * M :=
  compression_idempotent_iff_commute_of_faithful_star
    M P hM hP hMstar hPstar cstar_star_mul_self_eq_zero

/-- Bundled spectral-projection form of the commutation criterion. -/
theorem compression_isStarProjection_iff_commute (M P : R)
    (hM : IsStarProjection M) (hP : IsStarProjection P) :
    IsStarProjection (compression M P) ↔ Commute M P := by
  rcases isStarProjection_iff'.mp hM with ⟨hMsq, hMstar⟩
  rcases isStarProjection_iff'.mp hP with ⟨hPsq, hPstar⟩
  constructor
  · intro hC
    change M * P = P * M
    exact (compression_idempotent_iff_commute M P hMsq hPsq hMstar hPstar).mp
      (isStarProjection_iff'.mp hC).1
  · intro hcomm
    refine isStarProjection_iff'.mpr ⟨?_, star_compression M P hMstar hPstar⟩
    exact (compression_idempotent_iff_commute M P hMsq hPsq hMstar hPstar).mpr hcomm

end CStar

end RiemannResearch.Analysis.SpectralProjectionCompressionAlgebra
