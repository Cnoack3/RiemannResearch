/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoFourierTwins
import RiemannResearch.Analysis.PrimeWordTowerMoments
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TiltedPrimorial
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Pareto Fourier power and the tilted prime rate

The same dyadic block with the same two endpoints is used in both tests.
The trial coefficients and screen cutoff can depend on the block.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.ParetoTiltedPrime
open ParetoFourierTwins TiltedPrimeOrdinate TiltedPrimorial CalibratedTwins

def gain (X R : ℕ) (v : ℕ → ℝ) := dyadicPower X R v halfTurn - dyadicPower X R v 0

theorem gain_rate {X R : ℕ} (hx : 1 ≤ X) (hr : R ≤ X) (v : ℕ → ℝ) :
    (Real.log X)^2 / (4*X) * gain X R v = rate twin X := by
  rw [gain, dyadic_power_count hx hr, twin_rate, PrimeWordSampling.twinCount]
  ring

theorem gain_detector {X R : ℕ} (hx : 1 ≤ X) (hr : R ≤ X) (v g : ℕ → ℝ) :
    (Real.log X)^2 / (4*X) * gain X R v = TwinPowerTransfer.detector X g := by
  rw [gain_rate hx hr, twin_rate, TwinPowerTransfer.detector_exact]
  rfl

theorem gain_expansion {c : ℝ} (h : Comparison c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ R ≤ X, ∀ v : ℕ → ℝ,
      |(Real.log X)^2 / (4*X) * gain X R v - (mainTerm X + residual X)| ≤
        K * Real.exp (-c * M X) := by
  obtain ⟨K,hK,h⟩ := expansion h
  refine ⟨K,hK,?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with X hX hx
  intro R hr v
  rw [gain_rate hx hr]
  exact hX

theorem gain_iff (R : ℕ → ℕ) (v : ℕ → ℕ → ℝ) (hr : ∀ᶠ X in atTop, R X ≤ X) :
    Twins ↔ ∃ᶠ X in atTop, 0 < gain X (R X) (v X) := by
  rw [TwinPowerTransfer.positive_iff g]
  have he : ∀ᶠ X : ℕ in atTop, 0 < TwinPowerTransfer.detector X (g X) ↔
      0 < gain X (R X) (v X) := by
    filter_upwards [hr, eventually_gt_atTop 1] with X hR hx
    have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
    rw [← gain_detector hx.le hR (v X), mul_pos_iff_of_pos_left (by positivity)]
  exact ⟨fun h => (h.and_eventually he).mono fun _ hh => hh.2.mp hh.1,
    fun h => (h.and_eventually he).mono fun _ hh => hh.2.mpr hh.1⟩

end RiemannResearch.Analysis.ParetoTiltedPrime
