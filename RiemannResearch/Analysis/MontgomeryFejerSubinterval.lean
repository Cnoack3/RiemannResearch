import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FejerBandwidthAverage
import RiemannResearch.Analysis.MontgomeryFejerAliasGrid
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting a physical bandwidth in a prescribed subinterval

The nonnegative surplus on any inner interval costs at most its inverse
relative length times the mean on the full dyadic interval.
Source: the user-provided Fejér grid criteria and RH_MELLIN_FEJER_GRID.md §8.
-/

noncomputable section
open Zeta23 MeasureTheory Set
open scoped Interval

namespace RiemannResearch.Analysis.FejerBandwidthAverage

/-- A continuous nonnegative function has a small value on every inner interval. -/
theorem exists_le_of_mean_subinterval {f : ℝ → ℝ} (hc : Continuous f)
    (hn : ∀ x, 0 ≤ f x) {W u v ε : ℝ} (hw : 0 < W) (hu : W ≤ u)
    (huv : u < v) (hv : v ≤ 2 * W) (hm : bandwidthMean W f ≤ ε) :
    ∃ x ∈ Icc u v, f x * (v - u) ≤ ε * W := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr huv.le) hc.continuousOn
  have ha : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc W (2 * W))] f :=
    Filter.Eventually.of_forall hn
  refine ⟨x, hx, ?_⟩
  calc
    _ = ∫ _t in u..v, f x := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ t in u..v, f t := intervalIntegral.integral_mono_on huv.le
      (continuous_const.intervalIntegrable ..) (hc.intervalIntegrable ..) (fun _ ht => hmin ht)
    _ ≤ ∫ t in W..2 * W, f t :=
      intervalIntegral.integral_mono_interval hu huv.le hv ha (hc.intervalIntegrable ..)
    _ ≤ _ := (div_le_iff₀ hw).mp hm

end RiemannResearch.Analysis.FejerBandwidthAverage

namespace RiemannResearch.Analysis.MontgomeryFormFactor
open ActualZeroOrdinate FejerBandwidthAverage

/-- Retain the full mean estimate before selecting a point or integrating chords. -/
theorem exists_fejer_bandwidthMean_mesh :
    ∃ C : ℝ, 0 < C ∧ ∀ T W ε : ℝ, ∀ M : ℕ, 9 ≤ T → 1 ≤ W → 0 < ε → 0 < M →
      Real.sqrt (C * (Ncount 0 T : ℝ) * Real.log T * W / ε) ≤ (M : ℝ) →
      bandwidthMean W (bandwidthSurplus (copyOrdinate T) M) ≤ ε := by
  obtain ⟨A, hA, hrow⟩ := MontgomeryLocalMass.exists_actual_cauchy_row_bound
  let a := Real.pi ^ 2 / 12
  let b := 200 / Real.pi
  let C := 2 * A * (a + b)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro T W ε M hT hW hε hM hmesh
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hw := zero_lt_one.trans_le hW
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog : Real.log (T + 3) ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T * T) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul ht.ne' ht.ne']; ring
  have hcoef : a + b * W ≤ (a + b) * W := by
    nlinarith only [mul_le_mul_of_nonneg_left hW ha]
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hmesh
  rw [← sq, ← sq, Real.sq_sqrt (by positivity)] at hsq
  have hbound := bandwidthMean_surplus_le (copyOrdinate T) hM hW (hrow T ht.le)
  rw [card_copies] at hbound
  calc
    _ ≤ (Ncount 0 T : ℝ) * (A * Real.log (T + 3)) / (M : ℝ) ^ 2 * (a + b * W) := hbound
    _ = ((Ncount 0 T : ℝ) * A / (M : ℝ) ^ 2) * (Real.log (T + 3) * (a + b * W)) := by ring
    _ ≤ ((Ncount 0 T : ℝ) * A / (M : ℝ) ^ 2) * ((2 * Real.log T) * ((a + b) * W)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hlog hcoef (by positivity) (by positivity))
        (by positivity)
    _ = C * (Ncount 0 T : ℝ) * Real.log T * W / (M : ℝ) ^ 2 := by dsimp [C]; ring
    _ ≤ ε := (div_le_iff₀ (by positivity)).mpr (by linarith only [(div_le_iff₀ hε).mp hsq])

/-- The same absolute constant as in the average mesh proof controls selection
on any prescribed inner interval. No assumption on zero multiplicities. -/
theorem exists_fejer_subinterval_mesh :
    ∃ C : ℝ, 0 < C ∧ ∀ T W ε : ℝ, ∀ M : ℕ, 9 ≤ T → 1 ≤ W → 0 < ε → 0 < M →
      Real.sqrt (C * (Ncount 0 T : ℝ) * Real.log T * W / ε) ≤ (M : ℝ) →
      ∀ u v : ℝ, W ≤ u → u < v → v ≤ 2 * W →
      ∃ x ∈ Icc u v, 0 ≤ fejerPhysicalBandwidthSurplus T M x ∧
        fejerPhysicalBandwidthSurplus T M x * (v - u) ≤ ε * W := by
  obtain ⟨C, hC, hm⟩ := exists_fejer_bandwidthMean_mesh
  refine ⟨C, hC, ?_⟩
  intro T W ε M hT hW hε hM hmesh u v hu huv hv
  have hw := zero_lt_one.trans_le hW
  have hmean := hm T W ε M hT hW hε hM hmesh
  obtain ⟨x, hx, hval⟩ := exists_le_of_mean_subinterval (continuous_bandwidthSurplus _ _)
    (bandwidthSurplus_nonneg _ hM) hw hu huv hv hmean
  refine ⟨x, hx, ?_⟩
  rw [fejerPhysicalBandwidthSurplus_eq (by linarith : 1 < T) ((hw.trans_le hu).trans_le hx.1)]
  exact ⟨bandwidthSurplus_nonneg _ hM x, hval⟩

end RiemannResearch.Analysis.MontgomeryFormFactor
