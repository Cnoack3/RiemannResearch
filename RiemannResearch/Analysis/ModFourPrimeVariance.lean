import RiemannResearch.Analysis.FiniteWindowEnergy
import RiemannResearch.NumberTheory.ChiFourCorrelation
import Mathlib.Analysis.Complex.Basic

/-!
# Finite-window bounds for the actual conductor-four prime sum

The character embedding is exactly the canonical ringHomComp expression used
to define ModFourTrial.chiFour in Analysis/ModFourMellinTrial. No analytic
L-function module is needed for these finite arithmetic statements.

Input i corresponds to the positive integer i+1. The variance retains all
zero-extended windows. An assumed energy upper bound gives an explicit bound
for the actual signed von Mangoldt partial sum; no such upper bound is asserted.
-/

open scoped BigOperators ArithmeticFunction

namespace RiemannResearch.Analysis.ModFourPrimeVariance

open RiemannResearch.NumberTheory.ChiFourCorrelation
open RiemannResearch.Analysis.FiniteWindowEnergy

theorem value_eq_actual_character (n : ℕ) :
    (value n : ℂ) =
      (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (n : ZMod 4) := by
  change ((ZMod.χ₄ (n : ZMod 4) : ℝ) : ℂ) =
    (Int.castRingHom ℂ) (ZMod.χ₄ (n : ZMod 4))
  simp

noncomputable def coefficients (N : ℕ) (i : Fin N) : ℝ :=
  Λ (i.val + 1) * value (i.val + 1)

noncomputable def psi (N : ℕ) : ℝ :=
  ∑ i : Fin N, coefficients N i

noncomputable def variance (N H : ℕ) : ℝ :=
  windowEnergy (coefficients N) H

theorem psi_cauchy (N H : ℕ) :
    (H : ℝ)^2 * psi N ^ 2 ≤
      ((N + H - 1 : ℕ) : ℝ) * variance N H :=
  mass_sq_le_windowEnergy (coefficients N) H

theorem psi_sq_le_of_variance_le {N H : ℕ} (B : ℝ)
    (hH : 0 < H) (hHN : H ≤ N)
    (hV : variance N H ≤ (N : ℝ) * (H : ℝ) * B) :
    (H : ℝ) * psi N ^ 2 ≤ 2 * (N : ℝ)^2 * B :=
  mass_sq_le_of_windowEnergy_le (coefficients N) B hH hHN hV

end RiemannResearch.Analysis.ModFourPrimeVariance
