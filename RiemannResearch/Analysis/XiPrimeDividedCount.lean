/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeXiResolventReadings

/-!
# Finite-height zero counts from every order of real prime readings

The divided-difference sum is nonnegative term by term. Below a fixed
absolute ordinate, each occurrence contributes an explicit positive
lower weight depending only on the grid and the height cutoff. Both
signs and the true analytic orders give the factor two in N(T).
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.XiPrimeDividedDifferences

open Zeta23 ActualZeroOrdinate ActualZeroHorizontalEnergy InterlacedXiKernels
open RealXiPrimeCountBudget

private theorem spectralPoint_neg_both (d γ : ℝ) :
    spectralPoint (-d) (-γ) = spectralPoint d γ := by
  unfold spectralPoint
  push_cast
  ring

private theorem zeroWeight_oneSub (q : ℕ → ℝ) (n : ℕ) (ρ : ActualZero) :
    zeroProductWeight q n (oneSubEquiv ρ) = zeroProductWeight q n ρ := by
  unfold zeroProductWeight
  rw [oneSub_mult, oneSub_coe]
  simp only [Complex.sub_im, Complex.one_im,
    zero_sub, Complex.sub_re, Complex.one_re]
  rw [show 1 - (ρ : ℂ).re - 1 / 2 = -((ρ : ℂ).re - 1 / 2) by ring]
  simp only [resolventProduct, spectralPoint_neg_both]

/-- An occurrence whose displacement and absolute ordinate have separate
upper bounds pays a corresponding positive grid weight. The displacement
bound B = 0 gives the critical-line weight. -/
theorem zeroProductWeight_lower_of_bounds {q : ℕ → ℝ} {n : ℕ} (hq : Separated q n)
    {B H : ℝ} (ρ : ActualZero) (hβ : |(ρ : ℂ).re - 1 / 2| ≤ B) (hγ : |(ρ : ℂ).im| ≤ H) :
    (zeroMult (ρ : ℂ) : ℝ) * (1 / denominatorProduct q n B H) ≤
      zeroProductWeight q n ρ := by
  let d := (ρ : ℂ).re - 1 / 2
  let γ := (ρ : ℂ).im
  have hd : |d| < 1 / 2 := abs_lt.mpr
    ⟨by dsimp [d]; linarith [ρ.property.2.1], by dsimp [d]; linarith [ρ.property.2.2]⟩
  have hg : γ ^ 2 ≤ H ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (ρ : ℂ).im) hγ 2
  have hprod : denominatorProduct q n |d| γ ≤ denominatorProduct q n B H := by
    apply Finset.prod_le_prod (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    intro i hi
    have hs := hq.1 i (Finset.mem_range.mp hi)
    have ha : 0 ≤ q i + |d| := by linarith only [hs, abs_nonneg d]
    exact add_le_add (pow_le_pow_left₀ ha (add_le_add (le_refl (q i)) hβ) 2) hg
  have hD := denominator_pos hq (d := |d|) (by simpa only [abs_abs] using hd) γ
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (div_le_div_of_nonneg_left zero_le_one hD hprod).trans (product_sector hq hd γ).1

/-- Every strip zero at absolute ordinate at most T pays the uniform weight. -/
theorem cutoff_product_lower {q : ℕ → ℝ} {n : ℕ} (hq : Separated q n)
    {T : ℝ} (ρ : ActualZero) (ht : |(ρ : ℂ).im| ≤ T) :
    (zeroMult (ρ : ℂ) : ℝ) * (1 / denominatorProduct q n (1 / 2) T) ≤
      zeroProductWeight q n ρ := by
  have hd : |(ρ : ℂ).re - 1 / 2| < 1 / 2 :=
    abs_lt.mpr ⟨by linarith [ρ.property.2.1], by linarith [ρ.property.2.2]⟩
  exact zeroProductWeight_lower_of_bounds hq ρ hd.le ht

/-- A selected finite set of positive-ordinate zeros and its negative-image
set fit inside the complete prime reading. Each selected term carries its
own analytic multiplicity and its own real product. -/
theorem positive_zeroWeight_sum_le {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1))
    (P : Finset ActualZero) (hpos : ∀ z ∈ P, 0 < (z : ℂ).im) :
    2 * (∑ z ∈ P, zeroProductWeight q (n + 1) z) ≤
      dividedDifference n q (fun i => primeReading (q i)) := by
  classical
  let Q : Finset ActualZero := P.map oneSubEquiv.toEmbedding
  let w := zeroProductWeight q (n + 1)
  have hdis : Disjoint P Q := Finset.disjoint_left.mpr fun z hp hq => by
    obtain ⟨v, hv, he⟩ := Finset.mem_map.mp hq
    have hz := hpos z hp
    have hval := hpos v hv
    have hi := congrArg (fun r : ActualZero => (r : ℂ).im) he
    change (1 - (v : ℂ)).im = (z : ℂ).im at hi
    simp only [Complex.sub_im, Complex.one_im, zero_sub] at hi
    linarith only [hi, hz, hval]
  have hh := actual_prime_dividedDifference_hasSum hq
  have hs := hh.summable.sum_le_tsum (P ∪ Q) (fun z _ => zeroProductWeight_nonneg hq z)
  rw [Finset.sum_union hdis, hh.tsum_eq] at hs
  have heq : (∑ z ∈ Q, w z) = ∑ z ∈ P, w z := by
    calc
      (∑ z ∈ Q, w z) = ∑ z ∈ P, w (oneSubEquiv z) := Finset.sum_map P oneSubEquiv.toEmbedding w
      _ = _ := Finset.sum_congr rfl fun z _ => zeroWeight_oneSub q (n + 1) z
  change (∑ z ∈ P, w z) + (∑ z ∈ Q, w z) ≤ _ at hs
  rw [heq] at hs
  change 2 * (∑ z ∈ P, w z) ≤ _
  linarith only [hs]

/-- A zero in the positive cutoff regarded as an actual zero in the full strip. -/
def cutoffToZero (T : ℝ) : ↥(cutoff T) ↪ ActualZero where
  toFun ρ := ⟨ρ.1, (mem_cutoff.mp ρ.2).1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : ActualZero => (z : ℂ)) h)

/-- Full positive cutoff with the individual occurrence weights retained. -/
theorem cutoff_positive_weight_sum_le {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1))
    (T : ℝ) :
    2 * (∑ z : ↥(cutoff T), zeroProductWeight q (n + 1) (cutoffToZero T z)) ≤
      dividedDifference n q (fun i => primeReading (q i)) := by
  classical
  let e := cutoffToZero T
  let P := (Finset.univ : Finset ↥(cutoff T)).map e
  have hpos (z : ActualZero) (hz : z ∈ P) : 0 < (z : ℂ).im := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact (mem_cutoff.mp i.2).2.1
  have hs := positive_zeroWeight_sum_le hq P hpos
  have hmap : (∑ z ∈ P, zeroProductWeight q (n + 1) z) =
      ∑ i : ↥(cutoff T), zeroProductWeight q (n + 1) (e i) :=
    Finset.sum_map Finset.univ e (zeroProductWeight q (n + 1))
  rw [hmap] at hs
  exact hs

private theorem positiveCutoff_lower {q : ℕ → ℝ} {n : ℕ} (hq : Separated q n)
    {T H : ℝ} (hTH : T ≤ H) (i : ↥(cutoff T)) :
    (zeroMult i.1 : ℝ) * (1 / denominatorProduct q n (1 / 2) H) ≤
      zeroProductWeight q n (cutoffToZero T i) := by
  obtain ⟨_, hi, ht⟩ := mem_cutoff.mp i.2
  exact cutoff_product_lower hq (cutoffToZero T i) (by
    change |i.1.im| ≤ H
    rw [abs_of_pos hi]
    exact ht.trans hTH)

/-- All positive occurrences up to T and all their opposite-sign partners
pay a uniform lower grid weight in the actual prime reading. -/
theorem prime_dividedDifference_count_lower {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1))
    {T H : ℝ} (hTH : T ≤ H) : 2 * (Zeta23.Ncount 0 T : ℝ) * (1 / denominatorProduct q (n + 1) (1 / 2) H) ≤
      dividedDifference n q (fun i => primeReading (q i)) := by
  classical
  let e := cutoffToZero T
  let w := zeroProductWeight q (n + 1)
  have hs := cutoff_positive_weight_sum_le hq T
  change 2 * (∑ i : ↥(cutoff T), w (e i)) ≤ _ at hs
  let c := 1 / denominatorProduct q (n + 1) (1 / 2) H
  have lower (i : ↥(cutoff T)) : (zeroMult i.1 : ℝ) * c ≤ w (e i) :=
    positiveCutoff_lower hq hTH i
  have hls := Finset.sum_le_sum (s := Finset.univ) fun i _ => lower i
  rw [← Finset.sum_mul, cutoff_multiplicity_sum_real T] at hls
  change 2 * (Zeta23.Ncount 0 T : ℝ) * c ≤ _
  linarith only [hs, hls]

/-- The raw finite product and the prime reading give an upper bound for
twice the positive-occurrence count at any comparison height H ≥ T. -/
theorem prime_dividedDifference_count_bound {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1))
    {T H : ℝ} (hTH : T ≤ H) :
    2 * (Zeta23.Ncount 0 T : ℝ) ≤ dividedDifference n q (fun i => primeReading (q i)) *
      denominatorProduct q (n + 1) (1 / 2) H := by
  have hD : 0 < denominatorProduct q (n + 1) (1 / 2) H := by
    apply Finset.prod_pos
    intro i hi
    have hx : 0 < q i + 1 / 2 := by linarith only [hq.1 i (Finset.mem_range.mp hi)]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg H)
  apply (div_le_iff₀ hD).mp
  simpa only [div_eq_mul_inv, one_mul] using prime_dividedDifference_count_lower hq hTH

/-- A selected cutoff zero pays its individual bound while each other
occurrence pays the uniform grid weight. The selected zero's analytic order
is subtracted from the baseline count exactly once. -/
theorem prime_count_bound_one_refined {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1))
    {T H B₀ B G : ℝ} (hTH : T ≤ H) (hβ₀ : ∀ i : ↥(cutoff T), |i.1.re - 1 / 2| ≤ B₀)
    (z : ↥(cutoff T))
    (hβ : |z.1.re - 1 / 2| ≤ B) (hγ : |z.1.im| ≤ G) :
    2 * (((Zeta23.Ncount 0 T : ℝ) - (zeroMult z.1 : ℝ)) *
        (1 / denominatorProduct q (n + 1) B₀ H) +
      (zeroMult z.1 : ℝ) * (1 / denominatorProduct q (n + 1) B G)) ≤
      dividedDifference n q (fun i => primeReading (q i)) := by
  classical
  let w := fun i : ↥(cutoff T) => zeroProductWeight q (n + 1) (cutoffToZero T i)
  let m := fun i : ↥(cutoff T) => (zeroMult i.1 : ℝ)
  let c := 1 / denominatorProduct q (n + 1) B₀ H
  let b := 1 / denominatorProduct q (n + 1) B G
  have hbase (i : ↥(cutoff T)) : m i * c ≤ w i := by
    have hp := (mem_cutoff.mp i.2).2
    exact zeroProductWeight_lower_of_bounds hq (cutoffToZero T i) (hβ₀ i) (by
      change |i.1.im| ≤ H
      rw [abs_of_pos hp.1]
      exact hp.2.trans hTH)
  have hz : m z * b ≤ w z := zeroProductWeight_lower_of_bounds hq (cutoffToZero T z) hβ hγ
  have hsel := Finset.single_le_sum (f := fun i : ↥(cutoff T) => w i - m i * c)
    (fun i _ => sub_nonneg.mpr (hbase i)) (Finset.mem_univ z)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsel
  have hm : (∑ i : ↥(cutoff T), m i) = (Zeta23.Ncount 0 T : ℝ) :=
    cutoff_multiplicity_sum_real T
  rw [hm] at hsel
  have hs := cutoff_positive_weight_sum_le hq T
  change 2 * (∑ i : ↥(cutoff T), w i) ≤ _ at hs
  change 2 * (((Zeta23.Ncount 0 T : ℝ) - m z) * c + m z * b) ≤ _
  linarith only [hs, hz, hsel]

/-- The same count bound in terms of the measured normalized xi derivatives. -/
theorem xi_dividedDifference_count_bound {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1))
    {T H : ℝ} (hTH : T ≤ H) :
    2 * (Zeta23.Ncount 0 T : ℝ) ≤ dividedDifference n q (fun i => RealXiPrimeCountBudget.xiReading (q i)) *
      denominatorProduct q (n + 1) (1 / 2) H := by
  rw [dividedDifference_xi_eq_prime hq]
  exact prime_dividedDifference_count_bound hq hTH

/--
info: 'RiemannResearch.Analysis.XiPrimeDividedDifferences.prime_dividedDifference_count_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_dividedDifference_count_bound

end RiemannResearch.Analysis.XiPrimeDividedDifferences
