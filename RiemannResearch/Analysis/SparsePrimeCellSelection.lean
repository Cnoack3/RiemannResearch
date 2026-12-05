/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import RiemannResearch.Analysis.PrimeOrbitPairLawDistinction
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The four least primes used in the sparse-cell passage criterion

The prime rounding error in logarithmic coordinates tends to zero by the
unconditional consecutive-prime ratio limit. Dirichlet approximation with
denominator at most four gives the sharp lower bound before rounding.
-/

noncomputable section
open Filter
open scoped Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open RiemannResearch.NumberTheory.PrimeNumberTheorem
open RiemannResearch.Analysis.PrimeOrbitPairLawDistinction

private theorem nthPrime_mono : StrictMono nth_prime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem exists_crossing (u : ℝ) : ∃ i : ℕ, Real.exp u ≤ (nth_prime i : ℝ) :=
  ⟨⌈Real.exp u⌉₊, (Nat.le_ceil _).trans (Nat.cast_le.mpr (nthPrime_mono.id_le _))⟩

private def crossingIndex (u : ℝ) : ℕ := Nat.find (exists_crossing u)

/-- The least prime greater than or equal to the exponential of the argument. -/
def nextPrimeAt (u : ℝ) : ℕ := nth_prime (crossingIndex u)

theorem nextPrimeAt_prime (u : ℝ) : (nextPrimeAt u).Prime := Nat.prime_nth_prime _

theorem exp_le_nextPrimeAt (u : ℝ) : Real.exp u ≤ (nextPrimeAt u : ℝ) :=
  Nat.find_spec (exists_crossing u)

theorem nextPrimeAt_min {u : ℝ} {p : ℕ} (hp : p.Prime) (hx : Real.exp u ≤ (p : ℝ)) :
    nextPrimeAt u ≤ p := by
  obtain ⟨i, hi⟩ := Nat.subset_range_nth hp
  change nth_prime i = p at hi
  rw [← hi] at hx ⊢
  exact nthPrime_mono.monotone (Nat.find_min' (exists_crossing u) hx)

theorem le_log_nextPrimeAt (u : ℝ) : u ≤ Real.log (nextPrimeAt u : ℝ) :=
  (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (nextPrimeAt_prime u).pos)).mpr
    (exp_le_nextPrimeAt u)

private theorem crossingIndex_tendsto : Tendsto crossingIndex atTop atTop := by
  apply tendsto_atTop.mpr
  intro i
  filter_upwards [Real.tendsto_exp_atTop.eventually_gt_atTop (nth_prime i : ℝ)] with u hu
  by_contra! h
  have hb : (nextPrimeAt u : ℝ) ≤ (nth_prime i : ℝ) :=
    Nat.cast_le.mpr (nthPrime_mono.monotone h.le)
  exact (not_le.mpr hu) ((exp_le_nextPrimeAt u).trans hb)

private theorem precedingIndex_tendsto :
    Tendsto (fun u : ℝ => crossingIndex u - 1) atTop atTop := by
  apply tendsto_atTop.mpr
  intro i
  filter_upwards [crossingIndex_tendsto.eventually_ge_atTop (i+1)] with u hu
  change i ≤ crossingIndex u - 1
  omega

/-- The displacement in log coordinates tends to zero for the least prime. -/
theorem nextPrimeAt_log_error :
    Tendsto (fun u : ℝ => Real.log (nextPrimeAt u : ℝ) - u) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 1 < Real.exp ε := (Real.one_lt_exp_iff.mpr hε)
  have hr := (successivePrimeRatio_tendsto_one.comp precedingIndex_tendsto).eventually_lt_const hε'
  filter_upwards [hr, crossingIndex_tendsto.eventually_ge_atTop 1] with u hu hi
  let k := crossingIndex u - 1
  have hk : k + 1 = crossingIndex u := by dsimp [k]; omega
  have hlt : k < crossingIndex u := by omega
  have hprev : (nth_prime k : ℝ) < Real.exp u :=
    lt_of_not_ge (Nat.find_min (exists_crossing u) hlt)
  change (nth_prime (k+1) : ℝ) / (nth_prime k : ℝ) < Real.exp ε at hu
  have hp : 0 < (nth_prime k : ℝ) := Nat.cast_pos.mpr (Nat.prime_nth_prime _).pos
  have hupper : (nextPrimeAt u : ℝ) < Real.exp (u + ε) := by
    rw [nextPrimeAt, ← hk, Real.exp_add, mul_comm (Real.exp u)]
    exact ((div_lt_iff₀ hp).mp hu).trans (mul_lt_mul_of_pos_left hprev (Real.exp_pos _))
  have hlog := (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr (nextPrimeAt_prime u).pos)).mpr hupper
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (le_log_nextPrimeAt u))]
  linarith

def spikeScale (T : ℝ) : ℝ := Real.log T * Real.sqrt (Real.log (rows T : ℝ))

def spikeLog (T : ℝ) (j : ℕ) : ℝ :=
  Real.log (nextPrimeAt (((j+1 : ℕ) : ℝ) * spikeScale T) : ℝ)

theorem spikeScale_tendsto : Tendsto spikeScale atTop atTop := by
  have hr : Tendsto (fun T : ℝ => (rows T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (rowCount_tendsto (by norm_num : (0:ℝ) < 1/5))
  exact Real.tendsto_log_atTop.atTop_mul_atTop₀
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hr))

theorem le_spikeLog (T : ℝ) (j : ℕ) :
    ((j+1 : ℕ) : ℝ) * spikeScale T ≤ spikeLog T j :=
  le_log_nextPrimeAt _

theorem spikeLog_error (j : ℕ) :
    Tendsto (fun T => spikeLog T j - ((j+1 : ℕ) : ℝ) * spikeScale T) atTop (𝓝 0) :=
  nextPrimeAt_log_error.comp (spikeScale_tendsto.const_mul_atTop (by positivity))

/-- One of four multiples has cosine at least cos(2π/5), for each real phase. -/
theorem exists_four_cos (θ : ℝ) :
    ∃ j : Fin 4, Real.cos (2 * Real.pi / 5) ≤ Real.cos (((j.val+1 : ℕ) : ℝ) * θ) := by
  obtain ⟨k, hk, hk4, h⟩ := Real.exists_nat_abs_mul_sub_round_le
    (θ / (2 * Real.pi)) (n := 4) (by norm_num)
  let m : ℤ := round ((k : ℝ) * (θ / (2 * Real.pi)))
  change |(k : ℝ) * (θ / (2 * Real.pi)) - (m : ℝ)| ≤ 1 / ((4 : ℝ) + 1) at h
  have hpos : 0 < 2 * Real.pi := by positivity
  have hrewrite :
      ((k : ℝ) * (θ / (2 * Real.pi)) - (m : ℝ)) * (2 * Real.pi) =
        (k : ℝ) * θ - (m : ℝ) * (2 * Real.pi) := by
    rw [sub_mul, mul_assoc, div_mul_cancel₀ θ hpos.ne']
  have ha : |(k : ℝ) * θ - (m : ℝ) * (2 * Real.pi)| ≤ 2 * Real.pi / 5 := by
    rw [← hrewrite, abs_mul, abs_of_pos hpos]
    calc
      _ ≤ (1 / ((4 : ℝ) + 1)) * (2 * Real.pi) := mul_le_mul_of_nonneg_right h hpos.le
      _ = _ := by ring
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (show 2 * Real.pi / 5 ≤ Real.pi by linarith [Real.pi_pos]) ha
  rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi] at hc
  refine ⟨⟨k-1, by omega⟩, ?_⟩
  change Real.cos _ ≤ Real.cos (((k-1+1 : ℕ) : ℝ) * θ)
  rwa [show k-1+1 = k by omega]

private theorem sixteenth_le_cos_two_pi_fifths :
    (1/16 : ℝ) ≤ Real.cos (2 * Real.pi / 5) := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hh : (2 : ℝ) ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  nlinarith

/-- After rounding to actual primes, half the sharp five-angle lower bound
survives for every fixed real phase. -/
theorem eventually_exists_spike_cos_half (γ : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∃ j : Fin 4,
      Real.cos (2 * Real.pi / 5) / 2 ≤ Real.cos (γ * spikeLog T j) := by
  let c := Real.cos (2 * Real.pi / 5)
  have hcpos : 0 < c := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/16) sixteenth_le_cos_two_pi_fifths
  have hall : ∀ᶠ T : ℝ in atTop, ∀ j : Fin 4,
      |γ * (spikeLog T j - ((j.val+1 : ℕ) : ℝ) * spikeScale T)| < c/2 := by
    apply eventually_all.mpr
    intro j
    have hlim : Tendsto (fun T => |γ * (spikeLog T j - ((j.val+1 : ℕ) : ℝ) * spikeScale T)|)
        atTop (𝓝 0) := by
      simpa using ((spikeLog_error j).const_mul γ).abs
    exact hlim.eventually_lt_const (half_pos hcpos)
  filter_upwards [hall] with T hT
  obtain ⟨j, hj⟩ := exists_four_cos (γ * spikeScale T)
  refine ⟨j, ?_⟩
  have hc := Real.abs_cos_sub_cos_le (γ * spikeLog T j) (((j.val+1 : ℕ) : ℝ) * (γ * spikeScale T))
  have he : γ * spikeLog T j - ((j.val+1 : ℕ) : ℝ) * (γ * spikeScale T) =
      γ * (spikeLog T j - ((j.val+1 : ℕ) : ℝ) * spikeScale T) := by ring
  rw [he] at hc
  have hm := (abs_le.mp (hc.trans (hT j).le)).1
  dsimp [c] at hm
  linarith only [hj, hm]

/-- A rational lower bound used by the first-moment comparison. -/
theorem eventually_exists_spike_cos (γ : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∃ j : Fin 4, (1/32 : ℝ) ≤ Real.cos (γ * spikeLog T j) := by
  filter_upwards [eventually_exists_spike_cos_half γ] with T hT
  obtain ⟨j, hj⟩ := hT
  exact ⟨j, by linarith only [hj, sixteenth_le_cos_two_pi_fifths]⟩

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
