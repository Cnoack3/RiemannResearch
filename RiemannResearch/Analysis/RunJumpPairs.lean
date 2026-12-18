/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunJumpBand
import RiemannResearch.Analysis.RunHalfFrequency
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Off-diagonal agreement of prime jump tests

Each pair contributes one for agreement and minus one for disagreement.
The finite square identity retains the diagonal. The criterion uses only
distinct positions and permits either direction of bias on each slope.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def jumpSign (j k : ℕ) (d : ℝ) (r : ℕ) : ℝ :=
  1 - 2 * jumpFlag (testValuation j k) d r

/-- Each pair of distinct positions occurs exactly once. -/
def jumpPairs (j k : ℕ) (d : ℝ) (a N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, ∑ r ∈ Finset.range t,
    jumpSign j k d (a+r) * jumpSign j k d (a+t)

theorem jumpSign_sum (j k : ℕ) (d : ℝ) (a N : ℕ) :
    (∑ r ∈ Finset.range N, jumpSign j k d (a+r)) =
      (N:ℝ) - 2 * jumpCount j k d a N := by
  unfold jumpSign jumpCount
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

theorem jumpPairs_identity (j k : ℕ) (d : ℝ) (a N : ℕ) :
    2 * jumpPairs j k d a N + N = ((N:ℝ) - 2 * jumpCount j k d a N)^2 := by
  rw [← jumpSign_sum]
  unfold jumpPairs
  induction N with
  | zero => simp
  | succ n ih =>
    have hs : jumpSign j k d (a+n)^2 = 1 := by
      unfold jumpSign jumpFlag
      split <;> norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_succ
      (fun r => jumpSign j k d (a+r)), ← Finset.sum_mul, Nat.cast_succ]
    nlinarith only [ih, hs]

/-- A pointwise lower bound valid without restrictions on the slope or threshold. -/
theorem jumpPairs_floor (j k : ℕ) (d : ℝ) (a N : ℕ) :
    -(N:ℝ) ≤ 2 * jumpPairs j k d a N := by
  linarith only [jumpPairs_identity j k d a N,
    sq_nonneg ((N:ℝ) - 2 * jumpCount j k d a N)]

private theorem pair_error (j k : ℕ) (d : ℝ) (a N : ℕ) :
    |2 * jumpPairs j k d a N + N - ((N:ℝ) - 2 * (jumpLevel d * N))^2| ≤
      4 * N * |jumpCount j k d a N - jumpLevel d * N| := by
  have h₁ : |(N:ℝ) - 2 * jumpCount j k d a N| ≤ N := by
    rw [← jumpSign_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hu (r : ℕ) : |jumpSign j k d (a+r)| = 1 := by
      unfold jumpSign jumpFlag
      split <;> norm_num
    simp only [hu, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, le_refl]
  have h₂ : |(N:ℝ) - 2 * (jumpLevel d * N)| ≤ N := by
    unfold jumpLevel
    split <;> rw [abs_le] <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [jumpPairs_identity, sq_sub_sq,
    show (N:ℝ) - 2 * jumpCount j k d a N - (N - 2 * (jumpLevel d * N)) =
      (-2) * (jumpCount j k d a N - jumpLevel d * N) by ring,
    abs_mul, abs_mul (-2:ℝ), abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)

/-- Total absolute error across slopes, uniform in window starts.
The window length can depend on M and the progression choices. -/
theorem jumpPairs_band_law {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ k : ℕ → ℕ, ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℕ,
      (∑ j ∈ Finset.Icc M (M ^ 2),
        |2 * jumpPairs j (k j) d (a j) N + N - ((N:ℝ) - 2 * (jumpLevel d * N))^2|)
          ≤ ε * M * (N:ℝ)^2 := by
  filter_upwards [jump_band_law hd (show 0 < ε/4 by positivity)] with M hm
  intro k
  filter_upwards [hm k] with N hn
  intro a
  calc
    _ ≤ 4 * N * bandError M k d (jumpLevel d) a N := by
      unfold bandError
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => pair_error j (k j) d (a j) N
    _ ≤ 4 * N * (ε/4 * M * N) := mul_le_mul_of_nonneg_left (hn a) (by positivity)
    _ = _ := by ring

def prefixPairs (M N : ℕ) (d : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc M (M ^ 2), jumpPairs j 0 d 0 N

private theorem prefixPairs_error {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      |2 * prefixPairs M N d + ((Finset.Icc M (M ^ 2)).card:ℝ) * N -
        ((Finset.Icc M (M ^ 2)).card:ℝ) * ((N:ℝ) - 2 * (jumpLevel d * N))^2| ≤
        ε * M * (N:ℝ)^2 := by
  filter_upwards [jumpPairs_band_law hd he] with M hm
  filter_upwards [hm (fun _ => 0)] with N hn
  have h := (Finset.abs_sum_le_sum_abs
    (fun j => 2 * jumpPairs j 0 d 0 N + N - ((N:ℝ) - 2 * (jumpLevel d * N))^2)
    (Finset.Icc M (M ^ 2))).trans (hn (fun _ => 0))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  exact h

/-- Even a fixed positive multiple of M N² in off-diagonal agreement
surplus suffices, on unbounded bands with unbounded prefix lengths. -/
theorem prefixPairs_iff_strip {d η : ℝ} (hd : 0 ≤ d) (hη : 0 < η) :
    (∃ᶠ M : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      η * M * (N:ℝ)^2 ≤ prefixPairs M N d) ↔ maximalDisplacement ≤ d := by
  have ht := prefixPairs_error hd hη
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨M,hM,hm,hp⟩ := (h.and_eventually (ht.and (eventually_gt_atTop 0))).exists
    obtain ⟨N,hN,hn,hq⟩ := (hM.and_eventually (hm.and (eventually_gt_atTop 0))).exists
    rw [jumpLevel, if_pos hlt, abs_le] at hn
    have hp' : 0 < η * M * (N:ℝ)^2 := by positivity
    have hb : 0 ≤ ((Finset.Icc M (M ^ 2)).card:ℝ) * N := by positivity
    linarith only [hp', hb, hN, hn.2]
  · intro h
    obtain ⟨K,hK⟩ := exists_nat_gt (6 * η)
    apply Eventually.frequently
    filter_upwards [ht,eventually_gt_atTop K] with M hm hM
    apply Eventually.frequently
    filter_upwards [hm,eventually_ge_atTop (2:ℕ)] with N hn hN
    rw [jumpLevel, if_neg (not_lt.mpr h), zero_mul, mul_zero, sub_zero, abs_le] at hn
    have hc : K*M ≤ (Finset.Icc M (M ^ 2)).card := by
      rw [Nat.card_Icc]
      have : (K+1)*M ≤ M^2 := by nlinarith
      rw [add_mul, one_mul] at this
      omega
    have hr : 6*η*M ≤ ((Finset.Icc M (M ^ 2)).card:ℝ) := by
      exact (mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg M)).trans
        (by exact_mod_cast hc)
    have hn' : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hn'' : 2*(N:ℝ) ≤ (N:ℝ)^2 := by nlinarith
    linarith only [hn.1, mul_le_mul_of_nonneg_right hr (sq_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_left hn'' (Nat.cast_nonneg (α := ℝ) (Finset.Icc M (M ^ 2)).card)]

theorem prefixPairs_iff_RH {η : ℝ} (hη : 0 < η) :
    (∃ᶠ M : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      η * M * (N:ℝ)^2 ≤ prefixPairs M N 0) ↔ RiemannHypothesis := by
  exact (prefixPairs_iff_strip le_rfl hη).trans
    ⟨fun h => maximalDisplacement_eq_zero_iff_RH.mp
      (le_antisymm h maximalDisplacement_nonneg),
      fun h => (maximalDisplacement_eq_zero_iff_RH.mpr h).le⟩

#print axioms jumpPairs_identity
#print axioms jumpPairs_band_law
#print axioms prefixPairs_iff_RH

end RiemannResearch.Analysis.PrimeRuns
