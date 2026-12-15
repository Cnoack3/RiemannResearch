/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeMomentBlocks
import RiemannResearch.Analysis.ActualPrimeTorusFMZ
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.FinitePrimeModeArithmetic
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import RiemannResearch.Analysis.FactorialPrimeMomentTail
import RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Product-Haar evaluation of the finite prime moment tests

The fixed-polynomial theorem in ActualPrimeTorusFMZ supplies the actual
ordinate limit of each linear combination of prime characters. The scale
and finite block are chosen before the height. No estimate uniform in a
growing frequency range is used.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimeMomentBlocks
open FactorialPrimeMomentTail PurePrimeFactorialHeads ScaledFactorialPrimeCutoff
open ActualZeroOrdinate

open ActualPrimeTorusFMZ PrimePhaseTorus PrimeTorusHaar

def primeList (s k : ℕ) := (Finset.range (ratioCutoff s k + 1)).filter Nat.Prime

def mode (p q : ℕ) : ℤ := if q = p then 1 else 0

def weight (s k p : ℕ) : ℂ :=
  ((2 * Real.pi * Real.sqrt p * Real.log p ^ k / k.factorial / (p : ℝ) ^ s : ℝ) : ℂ)

def readout (s : ℕ) (R : ℝ) (k : ℕ) (T : ℝ) : ℂ :=
  let P := primeList s k
  let F := polynomial P P (weight s k) mode
  ((1 / ((s : ℂ) - 1) ^ (k + 1)) +
    (sampleFunctional P T F - (Zeta23.Ncount 0 T : ℂ) * haarIntegral F) / (T : ℂ)) *
    (R : ℂ) ^ (k + 1)

private theorem main_mode (s k p : ℕ) (hp : p ∈ primeList s k) :
    weight s k p * rationalFMZMain (primeNumerator (primeList s k) (mode p))
      (primeDenominator (primeList s k) (mode p)) = -(term s k p : ℂ) := by
  have hP (q : ℕ) (h : q ∈ primeList s k) : q.Prime := (Finset.mem_filter.mp h).2
  have hn : primeNumerator (primeList s k) (mode p) = p := by
    rw [primeNumerator, primeProduct_eq_single _ _ hp (by
      intro q _ hq; simp [mode, hq])]
    simp [mode]
  have hd : primeDenominator (primeList s k) (mode p) = 1 :=
    (primeDenominator_eq_one_iff _ _ hP).mpr fun q _ => by unfold mode; split <;> norm_num
  have h1 := (hP p hp).one_lt
  rw [hn, hd, rationalFMZMain, if_pos h1, rationalLandauMain_eq_vonMangoldt_div_sqrt (by decide) h1]
  simp only [if_pos (one_dvd p), Nat.div_one, Nat.cast_one, div_one, weight, term,
    ← Complex.ofReal_neg,
    ← Complex.ofReal_mul]
  congr 1
  have hpp : 0 < (p : ℝ) := Nat.cast_pos.mpr (hP _ hp).pos
  have hpi := Real.pi_pos
  field_simp

/-- The sample is centered by the actual product Haar integral. Height
tends to infinity only after the center and order have been fixed. -/
theorem haar_limit (s : ℕ) (R : ℝ) (k : ℕ) :
    Tendsto (readout s R k) atTop (𝓝 (deficit s R k : ℂ)) := by
  have h := tendsto_centered_polynomial_div (primeList s k) (primeList s k) (weight s k) mode
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hsum := Finset.sum_congr (show primeList s k = primeList s k from rfl) (main_mode s k)
  rw [hsum, Finset.sum_neg_distrib, ← Complex.ofReal_sum] at h
  have he : (deficit s R k : ℂ) =
      ((1 / ((s : ℂ) - 1) ^ (k + 1)) + -((∑ p ∈ primeList s k, term s k p : ℝ) : ℂ)) *
        (R : ℂ) ^ (k + 1) := by
    simp only [deficit, pureCoefficient, primeList, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    simp only [sub_eq_add_neg]
  rw [he]
  exact (h.const_add (1 / ((s : ℂ) - 1) ^ (k + 1))).mul_const ((R : ℂ) ^ (k + 1))

/-- A common, arbitrarily high observation height for the finite block.
The length and the starting order are fixed before choosing the height. -/
def HaarBlocks (s : ℕ) (R : ℝ) (d : ℕ) : Prop :=
  ∃ B : ℝ, ∀ L : ℕ, ∃ N : ℕ, 0 < N ∧
    ∃ᶠ T : ℝ in atTop, ∀ j ∈ Finset.Icc N (N + L), (readout s R (d * j - 1) T).re ≤ B

theorem haar_blocks_iff (s : ℕ) (R : ℝ) (d : ℕ) :
    HaarBlocks s R d ↔ Blocks s R d := by
  have ht (k : ℕ) : Tendsto (fun T => (readout s R k T).re) atTop (𝓝 (deficit s R k)) :=
    by simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp (haar_limit s R k)
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun L => ?_⟩
    obtain ⟨N, hN, hf⟩ := hB L
    refine ⟨N, hN, fun j hj => ?_⟩
    by_contra! he
    obtain ⟨_, ha, hb⟩ := (hf.and_eventually ((ht _).eventually_const_lt he)).exists
    exact hb.not_ge (ha j hj)
  · rintro ⟨B, hB⟩
    refine ⟨B + 1, fun L => ?_⟩
    obtain ⟨N, hN, ha⟩ := hB L
    refine ⟨N, hN, Eventually.frequently ?_⟩
    rw [eventually_all_finset]
    intro j hj
    exact ((ht _).eventually_lt_const ((ha j hj).trans_lt (by linarith))).mono
      (fun _ h => h.le)

#print axioms haar_limit

#print axioms haar_blocks_iff

end RiemannResearch.Analysis.PrimeMomentBlocks
