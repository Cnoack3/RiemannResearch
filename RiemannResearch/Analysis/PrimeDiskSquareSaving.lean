/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.RH.RationalZeroFreeDisks

/-!
# Fixed and linear squared-radius savings for actual zeta zeros

For each fixed gain `L ≥ 0`, all sufficiently large real centers `c` have a
zero-free open disk of squared radius `(c − 1)² + L`. Finiteness of the
actual zeros in bounded height intervals gives the height threshold. The
cofinal disks of squared radius `(c − 1)² + a c` at integer centers
`c = n + 2`, for every slope `0 < a < 1`, characterize RH via
`RH.RationalZeroFreeDisks`. Each slope can use its own cofinal sequence.
-/

noncomputable section
open Zeta23 Metric Filter Set
namespace RiemannResearch.Analysis.PrimeDiskSquareSaving

open RiemannResearch.RH.RationalZeroFreeDisks

/-- Squared distance to a real center, in the coordinates of an actual zero. -/
def squareDistance (c : ℝ) (z : ℂ) : ℝ := (c - z.re) ^ 2 + z.im ^ 2

theorem squareDistance_eq_dist (c : ℝ) (z : ℂ) :
    squareDistance c z = dist z (c : ℂ) ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  unfold squareDistance
  ring

/-- An arbitrary fixed squared-radius improvement on c−1 holds eventually.
The finite cutoff contains both signs of every low ordinate, including its endpoints. -/
theorem eventually_fixed_square_saving (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, ∀ c ≥ C, ∀ z : ℂ, IsNontrivialZero z →
      (c - 1) ^ 2 + L ≤ squareDistance c z := by
  classical
  let H := Real.sqrt L
  let lows := (zerosIn_finite (-H - 1) H).toFinset
  let threshold := fun z : ℂ => L / (2 * (1 - z.re))
  have hlows : ∀ z ∈ lows, IsNontrivialZero z := by
    intro z hz
    have h : z ∈ zerosIn (-H - 1) H := (Set.Finite.mem_toFinset _).1 hz
    exact h.1
  have hpos : ∀ z ∈ lows, 0 ≤ threshold z := by
    intro z hz
    exact div_nonneg hL (mul_nonneg (by norm_num) (sub_nonneg.mpr (hlows z hz).2.2.le))
  let S := ∑ z ∈ lows, threshold z
  have hS : 0 ≤ S := Finset.sum_nonneg hpos
  refine ⟨1 + S, ?_⟩
  intro c hc z hz
  have hc₁ : 1 ≤ c := by linarith only [hc, hS]
  have hb := hz.2.2
  by_cases him : |z.im| ≤ H
  · have hzmem : z ∈ lows := by
      apply (Set.Finite.mem_toFinset _).2
      change IsNontrivialZero z ∧ -H - 1 < z.im ∧ z.im ≤ H
      exact ⟨hz, by linarith only [(abs_le.mp him).1], (abs_le.mp him).2⟩
    have hpart : threshold z ≤ S := Finset.single_le_sum hpos hzmem
    have hquot : L / (2 * (1 - z.re)) ≤ c - 1 := by
      change L / (2 * (1 - z.re)) ≤ S at hpart
      linarith only [hc, hpart]
    have hlinear := (div_le_iff₀ (mul_pos (by norm_num : 0 < (2 : ℝ)) (sub_pos.mpr hb))).1 hquot
    unfold squareDistance
    nlinarith only [hlinear, sq_nonneg (1 - z.re), sq_nonneg z.im]
  · have hg : H < |z.im| := lt_of_not_ge him
    have hs : L ≤ z.im ^ 2 := by
      have h := sq_le_sq₀ (Real.sqrt_nonneg L) (abs_nonneg z.im) |>.2 hg.le
      simpa only [H, Real.sq_sqrt hL, sq_abs] using h
    have hmul := mul_nonneg (sub_nonneg.mpr hc₁) (sub_nonneg.mpr hb.le)
    unfold squareDistance
    nlinarith only [hs, hmul, sq_nonneg (1 - z.re)]

/-- Cofinal disks with squared-radius gains of every slope below one characterize RH.
At the critical line the squared-radius gain is `c − 3/4`. -/
theorem cofinal_linear_square_saving_iff_RH :
    (∀ a : ℝ, 0 < a → a < 1 → ∀ N : ℕ, ∃ n ≥ N, ∀ z : ℂ,
      IsNontrivialZero z → (((n : ℝ) + 2) - 1) ^ 2 + a * ((n : ℝ) + 2) ≤
        squareDistance ((n : ℝ) + 2) z) ↔
    RiemannHypothesis := by
  have hRH : RiemannHypothesis ↔ ∀ z : ℂ, IsNontrivialZero z → z.re ≤ 1 / 2 := by
    simpa only [show (1 - (1 / 2) : ℝ) = 1 / 2 by norm_num] using
      riemannHypothesis_iff_half_disks.trans (rationalDiskBound_iff (by norm_num : 0 ≤ (1 / 2 : ℝ)))
  rw [hRH]
  constructor
  · intro h z hz
    by_contra! hoff
    let a := (1 + 2 * (1 - z.re)) / 2
    have hpos : 0 < a := by dsimp [a]; linarith only [hz.2.2]
    have hlt : a < 1 := by dsimp [a]; linarith only [hoff]
    have hdiff : 0 < a - 2 * (1 - z.re) := by dsimp [a]; linarith only [hoff]
    obtain ⟨N, hN⟩ := exists_nat_gt ((z.re ^ 2 + z.im ^ 2) / (a - 2 * (1 - z.re)))
    obtain ⟨n, hn, hzbound⟩ := h a hpos hlt N
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcrit : (z.re ^ 2 + z.im ^ 2) / (a - 2 * (1 - z.re)) < (n : ℝ) + 2 := by
      linarith only [hN, hn']
    have hcrit' := (div_lt_iff₀ hdiff).1 hcrit
    have hbad := hzbound z hz
    unfold squareDistance at hbad
    nlinarith only [hbad, hcrit']
  · intro hr a ha ha' N
    obtain ⟨K, hK⟩ := exists_nat_gt ((3 / 4 : ℝ) / (1 - a))
    let n := max N K
    refine ⟨n, le_max_left _ _, ?_⟩
    intro z hz
    have hKn : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N K)
    have hq : (3 / 4 : ℝ) / (1 - a) ≤ (n : ℝ) + 2 := by linarith only [hK, hKn]
    have hm := (div_le_iff₀ (sub_pos.mpr ha')).1 hq
    have hz' := hr z hz
    have hnon : 0 ≤ (n : ℝ) + 2 - 1 / 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hprod := mul_nonneg hnon (sub_nonneg.mpr hz')
    unfold squareDistance
    nlinarith only [hm, hprod, sq_nonneg (1 / 2 - z.re), sq_nonneg z.im]

/--
info: 'RiemannResearch.Analysis.PrimeDiskSquareSaving.eventually_fixed_square_saving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_fixed_square_saving

end RiemannResearch.Analysis.PrimeDiskSquareSaving
