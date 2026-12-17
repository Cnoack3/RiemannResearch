/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunEdgeZeroFree
import RiemannResearch.Analysis.RunExceptionalSlopes
import RiemannResearch.Analysis.RunPrimeCriterion
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSparseStrip
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Simultaneous rises from exceptional prime readings

At an exceptional source every future offset outside the divisibility
class lands in the controlled band. This allows arbitrary choices of
offset, without bounding their sizes or requiring distinct destinations.
The exponential threshold uses the source center throughout.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

def forcedRise (e D : ℕ) (b : ℝ) (n : ℕ) : Prop :=
  3 + e < runSlope n ∧ ∀ h : ℕ, ¬ D ∣ h →
    Real.exp (runCenter n * b) < sampled runReading (n+h) - sampled runReading n

def possibleRise (e D : ℕ) (b : ℝ) (n : ℕ) : Prop :=
  3 + e < runSlope n ∧ ∃ h : ℕ, ¬ D ∣ h ∧
    Real.exp (runCenter n * b) < sampled runReading (n+h) - sampled runReading n

variable {e D : ℕ}

/-- A single starting index works for all admissible offsets. -/
theorem future_lag_band (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 3 + e < runSlope n → ∀ h : ℕ, ¬ D ∣ h →
      |sampled runReading (n+h) - 1/2| < δ := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (prime_band_through_618 hδ)
  filter_upwards [eventually_ge_atTop A] with n hn hs h hh
  apply hA (n+h) (by omega)
  by_contra! hbad
  have ha : D ∣ n := by
    rw [hD]
    exact largeSlope_dvd hs
  have hb : D ∣ n+h := by
    rw [hD]
    exact largeSlope_dvd (e := e) (by omega)
  have ht := Nat.dvd_sub hb ha
  rw [show n+h-n = h by omega] at ht
  exact hh ht

theorem forcedRise_of_low (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1)) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, sampled runReading n < -Real.exp (runCenter n * b) →
      forcedRise e D b n := by
  filter_upwards [prime_band_through_618 (by norm_num : (0:ℝ) < 1/4),
    future_lag_band he hD (by norm_num : (0:ℝ) < 1/4)] with n hb hf hn
  have hs : 3 + e < runSlope n := by
    by_contra! h
    have hl := (abs_lt.mp (hb (by omega))).1
    linarith only [hl, hn, Real.exp_pos (runCenter n * b)]
  refine ⟨hs, ?_⟩
  intro h hh
  have hl := (abs_lt.mp (hf hs h hh)).1
  linarith only [hl, hn]

theorem forcedRise_gaps (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    BoundedGaps (forcedRise e D b) :=
  (both_prime_gaps hb hd).1.eventually_mono (forcedRise_of_low he hD b)

theorem possibleRise_long (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    {b : ℝ} (hb : 0 ≤ b) (hd : maximalDisplacement ≤ b) :
    LongRuns (fun n => ¬ possibleRise e D b n) := by
  have hl : LongRuns (fun n => -(1/4:ℝ) * Real.exp (runCenter n * b) ≤
      sampled runReading n) := by
    apply longRuns_fixed (p := fun j t => -(1/4:ℝ) * Real.exp (t*b) ≤ runReading j t)
    intro j hj
    have hz := runTrace_small hj hd
    filter_upwards [hz.eventually_const_lt (by norm_num : -(1/4:ℝ) < 0),
      (prime_comparison j hj).eventually_const_lt (by norm_num : (0:ℝ) < 1/2)] with t ht hc
    rw [Real.exp_neg, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)] at ht
    linarith only [ht, hc]
  obtain ⟨A,hA⟩ := eventually_atTop.mp (future_lag_band he hD (by norm_num : (0:ℝ) < 1/4))
  intro L
  obtain ⟨a,ha,hw⟩ := hl.after A L
  refine ⟨a, ?_⟩
  intro n hn hu hp
  obtain ⟨hs,h,hh,hj⟩ := hp
  have ht := (abs_lt.mp (hA n (ha.trans hn) hs h hh)).2
  have h1 : 1 ≤ Real.exp (runCenter n * b) :=
    Real.one_le_exp_iff.mpr (mul_nonneg ((Nat.cast_nonneg n).trans (le_runCenter n)) hb)
  linarith only [ht, h1, hj, hw n hn hu]

/-- Any test between simultaneous and existential rises detects the same strip. -/
theorem lag_test_iff_strip (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    {b : ℝ} (hb : 0 ≤ b) {P : ℕ → Prop}
    (lo : ∀ n, forcedRise e D b n → P n) (hi : ∀ n, P n → possibleRise e D b n) :
    SparseIntervals P ↔ maximalDisplacement ≤ b := by
  unfold SparseIntervals
  rw [← longRuns_iff_sparse_intervals]
  constructor
  · intro h
    by_contra! hd
    exact gaps_not_long ((forcedRise_gaps he hD hb hd).eventually_mono
      (Eventually.of_forall lo)) h
  · intro hd L
    obtain ⟨a,ha⟩ := possibleRise_long he hD hb hd L
    exact ⟨a, fun n hl hu hp => ha n hl hu (hi n hp)⟩

theorem forcedRise_iff_strip (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    (hlarge : 1 < D) {b : ℝ} (hb : 0 ≤ b) :
    SparseIntervals (forcedRise e D b) ↔ maximalDisplacement ≤ b := by
  apply lag_test_iff_strip he hD hb
  · exact fun _ h => h
  · intro n h
    have h1 : ¬ D ∣ 1 := fun hd => (not_le.mpr hlarge) (Nat.le_of_dvd (by decide : 0 < 1) hd)
    exact ⟨h.1, 1, h1, h.2 1 h1⟩

theorem chosenLag_iff_strip (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1))
    {b : ℝ} (hb : 0 ≤ b) (τ : ℕ → ℕ) (hτ : ∀ n, 3 + e < runSlope n → ¬ D ∣ τ n) :
    SparseIntervals (fun n => 3 + e < runSlope n ∧
      Real.exp (runCenter n * b) < sampled runReading (n + τ n) - sampled runReading n) ↔
      maximalDisplacement ≤ b := by
  apply lag_test_iff_strip he hD hb
  · intro n h
    exact ⟨h.1, h.2 (τ n) (hτ n h.1)⟩
  · intro n h
    exact ⟨h.1, τ n, hτ n h.1, h.2⟩

theorem forcedRise_iff_RH (he : e ≤ 615) (hD : D = 2 ^ (2 ^ e - 1)) (hlarge : 1 < D) :
    SparseIntervals (forcedRise e D 0) ↔ RiemannHypothesis := by
  rw [forcedRise_iff_strip he hD hlarge le_rfl, ← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => le_antisymm h maximalDisplacement_nonneg, fun h => h.le⟩

#print axioms forcedRise_gaps
#print axioms possibleRise_long
#print axioms chosenLag_iff_strip
#print axioms forcedRise_iff_RH

end RiemannResearch.Analysis.PrimeRuns
