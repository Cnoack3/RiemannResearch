import RiemannResearch.Analysis.FZCoprimeTapers
import RiemannResearch.Analysis.DirichletCoefficientTailAbel
import RiemannResearch.Analysis.FiniteHarmonicBounds
import RiemannResearch.NumberTheory.PrimeNumberTheorem.CoprimeMobiusWeightMean
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# The harmonic cost of excluding the common divisors

Use the linear prefix estimate from CoprimeMobiusWeightMean on the
larger local factors with square roots. This is the mean required
after equation (12) in RH/FZPhaseSelberg.md.
-/

noncomputable section
open Filter
open scoped Real Topology
namespace RiemannResearch.Analysis.FZInterval
open RiemannResearch.NumberTheory.PrimeNumberTheorem
open RiemannResearch.NumberTheory.PrimeNumberTheorem.FixedPrimeCylinder

open RiemannResearch.Analysis.DirichletMeanSquare

theorem prime_exclusion {p : ℕ} (hp : p.Prime) :
    1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ ∧ (1 - (p : ℝ)⁻¹)⁻¹ ≤ (1 - (Real.sqrt p)⁻¹)⁻¹ := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp' := zero_lt_one.trans hp1
  have hs : 1 < Real.sqrt p := by simpa using Real.sqrt_lt_sqrt (by norm_num) hp1
  have hs' := zero_lt_one.trans hs
  have h : Real.sqrt p ≤ p := by nlinarith [Real.sq_sqrt hp'.le]
  have h₁ := sub_pos.mpr ((inv_lt_one₀ hp').mpr hp1)
  have h₂ := sub_pos.mpr ((inv_lt_one₀ hs').mpr hs)
  exact ⟨(one_le_inv₀ h₁).mpr (by linarith [inv_pos.mpr hp']),
    inv_anti₀ h₂ (by linarith [inv_anti₀ hs' h])⟩

theorem exclusion_one {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) :
    1 ≤ exclusionCost B :=
  Finset.one_le_prod (fun i hi => (prime_exclusion (hB i hi)).1)

theorem exclusion_union {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (d : ℕ) :
    exclusionCost (B ∪ d.primeFactors) ≤ exclusionCost B * coprimeMobiusWeight d := by
  have hd (p : ℕ) (hp : p ∈ d.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have hu : ∀ p ∈ B ∪ d.primeFactors, p.Prime := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (hB p) (hd p)
  calc
    _ ≤ exclusionCost (B ∪ d.primeFactors) * exclusionCost (B ∩ d.primeFactors) :=
      le_mul_of_one_le_right (zero_le_one.trans (exclusion_one hu))
        (exclusion_one (fun p hp => hB p (Finset.mem_inter.mp hp).1))
    _ = exclusionCost B * exclusionCost d.primeFactors := Finset.prod_union_inter
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun p hp => zero_le_one.trans (prime_exclusion (hd p hp)).1)
        (fun p hp => (prime_exclusion (hd p hp)).2)) (zero_le_one.trans (exclusion_one hB))

theorem exclusion_harmonic :
    ∃ D : ℝ, 0 < D ∧ ∀ (B : Finset ℕ), (∀ p ∈ B, p.Prime) → ∀ N : ℕ,
      (∑ k ∈ Finset.Icc 1 N, exclusionCost (B ∪ k.primeFactors) ^ 2 / k) ≤
        exclusionCost B ^ 2 * (D * (1 + Real.log N)) := by
  obtain ⟨D, hd, hD⟩ := exists_coprimeMobiusWeight_sq_prefix_bound
  refine ⟨D, hd, ?_⟩
  intro B hB N
  let w := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have he (f : ℕ → ℝ) (n : ℕ) :
      (∑ i ∈ Finset.range n, f (i + 1)) = ∑ k ∈ Finset.Icc 1 n, f k := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]
  have hdec : Antitone w := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h := coefficient_prefix_weighted_le (fun i => coprimeMobiusWeight (i + 1) ^ 2)
    w D 0 (fun n => by rw [zero_add, he (fun i => coprimeMobiusWeight i ^ 2) n]; exact hD n)
    (by intro i; unfold w; positivity) hdec N
  have hh : ∑ j ∈ Finset.range N, w j ≤ 1 + Real.log N := by
    simpa only [harmonic_cast_range, w] using harmonic_le_one_add_log N
  simp only [mul_zero, zero_mul, zero_add] at h
  rw [← he (fun k => exclusionCost (B ∪ k.primeFactors) ^ 2 / k) N]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left hh hd.le)) (sq_nonneg (exclusionCost B)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hpos : 0 ≤ exclusionCost (B ∪ (j + 1).primeFactors) :=
    zero_le_one.trans (exclusion_one (by
      intro p hp
      exact (Finset.mem_union.mp hp).elim (hB p) Nat.prime_of_mem_primeFactors))
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hpos (exclusion_union hB _) 2) (Nat.cast_nonneg _)).trans_eq ?_
  unfold w
  push_cast
  ring

#print axioms exclusion_harmonic

end RiemannResearch.Analysis.FZInterval
