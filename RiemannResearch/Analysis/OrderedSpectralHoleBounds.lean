/-
Copyright (c) 2026 Christian Noack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Noack
-/
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp hole-product bounds for ordered positive spectra

The finite telescoping identity is followed by the sharp constant-one bound.
The infinite result is proved for scalar products of summable spectra. To use
it for Fredholm determinants one must separately prove their eigenvalue-product
representations and the eigenvalue order; those operator claims are not hidden
in a scalar definition.

RH/DPP consumer: monotone finite-mode approximation of the actual sparse
Mellin window compression. The omitted local mass bounds the hole error.
The corresponding count-law representation is Theorem 7 of Hough--Krishnapur--
Peres--Virag, *Determinantal Processes and Independence*, Probability Surveys
3 (2006), 206--229, https://doi.org/10.1214/154957806000000078.

This is a standard structural specialization, not a claim of novelty. In
particular it does not assert a constant-one global determinant estimate for
arbitrary perturbations: Bornemann's 2010 erratum to Lemma 4.1 includes a
quadratic remainder for those perturbations.
https://www-m3.ma.tum.de/bornemann/errata/FredDetErratum.pdf
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.OrderedSpectralHoleBounds

variable {ι : Type*}

def holeProduct (s : Finset ι) (a : ι → ℝ) : ℝ :=
  ∏ i ∈ s, (1 - a i)

def massIncrement (s : Finset ι) (a b : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (b i - a i)

/-- The exact one-step identity retains both nonnegative error contributions. -/
theorem holeProduct_insert_difference [DecidableEq ι]
    (i : ι) (s : Finset ι) (hi : i ∉ s) (a b : ι → ℝ) :
    holeProduct (insert i s) a - holeProduct (insert i s) b =
      (1 - b i) * (holeProduct s a - holeProduct s b) +
        (b i - a i) * holeProduct s a := by
  simp only [holeProduct, Finset.prod_insert hi]
  ring

theorem holeProduct_mem_unitInterval (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    0 ≤ holeProduct s a ∧ holeProduct s a ≤ 1 := by
  classical
  revert ha
  induction s using Finset.induction_on with
  | empty =>
      intro ha
      simp [holeProduct]
  | @insert i s hi ih =>
      intro ha
      have hai := ha i (Finset.mem_insert_self i s)
      have has : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1 :=
        fun j hj => ha j (Finset.mem_insert_of_mem hj)
      obtain ⟨hs0, hs1⟩ := ih has
      have hf0 : 0 ≤ 1 - a i := sub_nonneg.mpr hai.2
      have hf1 : 1 - a i ≤ 1 := by linarith [hai.1]
      change 0 ≤ (∏ j ∈ insert i s, (1 - a j)) ∧
        (∏ j ∈ insert i s, (1 - a j)) ≤ 1
      rw [Finset.prod_insert hi]
      change 0 ≤ (1 - a i) * holeProduct s a ∧
        (1 - a i) * holeProduct s a ≤ 1
      refine ⟨mul_nonneg hf0 hs0, ?_⟩
      calc
        (1 - a i) * holeProduct s a ≤ (1 - a i) * 1 :=
          mul_le_mul_of_nonneg_left hs1 hf0
        _ ≤ 1 := by simpa only [mul_one] using hf1

/-- Ordered spectra in `[0,1]` have hole probabilities differing by at most
their total mass increment, with the sharp constant one. -/
theorem holeProduct_difference_bounds (s : Finset ι) (a b : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) :
    0 ≤ holeProduct s a - holeProduct s b ∧
      holeProduct s a - holeProduct s b ≤ massIncrement s a b := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simp [holeProduct, massIncrement]
  | @insert i s hi ih =>
      intro h
      have hai := h i (Finset.mem_insert_self i s)
      have hs : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ 1 :=
        fun j hj => h j (Finset.mem_insert_of_mem hj)
      obtain ⟨hd0, hd1⟩ := ih hs
      have has : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1 := by
        intro j hj
        exact ⟨(hs j hj).1, (hs j hj).2.1.trans (hs j hj).2.2⟩
      obtain ⟨ha0, ha1⟩ := holeProduct_mem_unitInterval s a has
      have hf0 : 0 ≤ 1 - b i := sub_nonneg.mpr hai.2.2
      have hf1 : 1 - b i ≤ 1 := by linarith [hai.1, hai.2.1]
      have hdelta : 0 ≤ b i - a i := sub_nonneg.mpr hai.2.1
      rw [holeProduct_insert_difference i s hi a b]
      refine ⟨add_nonneg (mul_nonneg hf0 hd0) (mul_nonneg hdelta ha0), ?_⟩
      calc
        (1 - b i) * (holeProduct s a - holeProduct s b) +
            (b i - a i) * holeProduct s a ≤
            1 * (holeProduct s a - holeProduct s b) + (b i - a i) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hf1 hd0)
            (mul_le_mul_of_nonneg_left ha1 hdelta)
        _ = (holeProduct s a - holeProduct s b) + (b i - a i) := by ring
        _ ≤ massIncrement s a b + (b i - a i) := by linarith only [hd1]
        _ = massIncrement (insert i s) a b := by
          simp only [massIncrement, Finset.sum_insert hi]
          ring

/-- The constant one cannot be reduced, already for a single spectral mode. -/
theorem singleton_holeProduct_difference
    (i : ι) (a b : ι → ℝ) :
    holeProduct {i} a - holeProduct {i} b = massIncrement {i} a b := by
  classical
  simp only [holeProduct, massIncrement, Finset.prod_singleton, Finset.sum_singleton]
  ring

/-- Exact scalar Bernoulli-variance difference. -/
theorem bernoulliVariance_difference (a b : ℝ) :
    b * (1 - b) - a * (1 - a) = (b - a) * (1 - a - b) := by
  ring

theorem bernoulliVariance_difference_abs_le (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |b * (1 - b) - a * (1 - a)| ≤ b - a := by
  have hd : 0 ≤ b - a := sub_nonneg.mpr hab
  have hf : |1 - a - b| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith
  rw [bernoulliVariance_difference, abs_mul, abs_of_nonneg hd]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hf hd

/-- The same omitted mass controls the finite count-variance error. -/
theorem bernoulliVariance_sum_difference_abs_le (s : Finset ι) (a b : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) :
    |(∑ i ∈ s, b i * (1 - b i)) - (∑ i ∈ s, a i * (1 - a i))| ≤
      massIncrement s a b := by
  calc
    |(∑ i ∈ s, b i * (1 - b i)) - (∑ i ∈ s, a i * (1 - a i))| =
        |∑ i ∈ s, (b i * (1 - b i) - a i * (1 - a i))| := by
      rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ s, |b i * (1 - b i) - a i * (1 - a i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ massIncrement s a b := by
      apply Finset.sum_le_sum
      intro i hi
      exact bernoulliVariance_difference_abs_le (a i) (b i)
        (h i hi).1 (h i hi).2.1 (h i hi).2.2

/-- Passage to limits with every scalar representation kept explicit. -/
theorem ordered_hole_limit_bounds (a b : ℕ → ℝ)
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (A B delta : ℝ)
    (hA : Tendsto (fun n => holeProduct (Finset.range n) a) atTop (𝓝 A))
    (hB : Tendsto (fun n => holeProduct (Finset.range n) b) atTop (𝓝 B))
    (hdelta : Tendsto (fun n => massIncrement (Finset.range n) a b)
      atTop (𝓝 delta)) :
    0 ≤ A - B ∧ A - B ≤ delta := by
  have hf (n : ℕ) := holeProduct_difference_bounds (Finset.range n) a b
    (fun i _ => h i)
  have hnonneg : -(A - B) ≤ 0 := by
    apply le_of_tendsto (hA.sub hB).neg
    exact Eventually.of_forall (fun n => by linarith [(hf n).1])
  have hupper : (A - B) - delta ≤ 0 := by
    apply le_of_tendsto ((hA.sub hB).sub hdelta)
    exact Eventually.of_forall (fun n => by linarith [(hf n).2])
  constructor <;> linarith

def infiniteHoleProduct (a : ℕ → ℝ) : ℝ := ∏' i, (1 - a i)

theorem hole_factors_multipliable (a : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    Multipliable (fun i => 1 - a i) := by
  have hn (i : ℕ) : ‖-a i‖ = a i := by
    simp only [norm_neg, Real.norm_eq_abs, abs_of_nonneg (ha i)]
  have hnorm : Summable (fun i => ‖-a i‖) := by simpa only [hn] using hs
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hnorm

theorem tendsto_holeProduct (a : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    Tendsto (fun n => holeProduct (Finset.range n) a)
      atTop (𝓝 (infiniteHoleProduct a)) := by
  simpa only [holeProduct, infiniteHoleProduct] using
    (hole_factors_multipliable a ha hs).tendsto_prod_tprod_nat

/-- Infinite scalar spectral-hole bound. Fredholm identification is a separate
operator theorem; summability here also rules out undefined-product behavior. -/
theorem infiniteHoleProduct_difference_bounds (a b : ℕ → ℝ)
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (ha : Summable a) (hb : Summable b) :
    0 ≤ infiniteHoleProduct a - infiniteHoleProduct b ∧
      infiniteHoleProduct a - infiniteHoleProduct b ≤ ∑' i, (b i - a i) := by
  apply ordered_hole_limit_bounds a b h
  · exact tendsto_holeProduct a (fun i => (h i).1) ha
  · exact tendsto_holeProduct b (fun i => (h i).1.trans (h i).2.1) hb
  · simpa only [massIncrement] using (hb.sub ha).hasSum.tendsto_sum_nat

end RiemannResearch.Analysis.OrderedSpectralHoleBounds
