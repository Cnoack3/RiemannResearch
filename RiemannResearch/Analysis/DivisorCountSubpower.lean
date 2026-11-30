import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A subpower bound for the divisor count

In the order-two sparse inverse estimate, divisor counts control collisions
of products of two coefficient indices. Only finitely many small primes
require a constant in the prime-power bound. See `RiemannResearch/RH/MiddleSparseOrderTwo.md`
for the application to the middle coefficients of the Ingham–Selberg detector.
-/

open scoped BigOperators
namespace RiemannResearch.Analysis.InghamInverse

private theorem divisor_prime_power_bound {ε c : ℝ} (hε : 0 < ε)
    (hc : 0 < c) (hc1 : c ≤ 1) (hcε : c ≤ (2 : ℝ) ^ ε - 1)
    {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e : ℝ) + 1 ≤ c⁻¹ * ((p : ℝ) ^ ε) ^ e := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hb : 1 + c ≤ (p : ℝ) ^ ε := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hp' hε.le
    linarith
  have hber := one_add_mul_le_pow (by linarith : -2 ≤ c) e
  have hpwr : (1 + c) ^ e ≤ ((p : ℝ) ^ ε) ^ e := by gcongr
  have hmul : c * ((e : ℝ) + 1) ≤ ((p : ℝ) ^ ε) ^ e := by
    calc c * ((e : ℝ) + 1) ≤ 1 + (e : ℝ) * c := by linarith
         _ ≤ (1 + c) ^ e := hber
         _ ≤ ((p : ℝ) ^ ε) ^ e := hpwr
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  exact hmul

/-- For every positive exponent the divisor function is bounded by a fixed
multiple of the corresponding power, uniformly over all positive integers. -/
theorem divisor_count_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  classical
  let c := min 1 ((2 : ℝ) ^ ε - 1)
  have hc : 0 < c := lt_min (by norm_num) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcε : c ≤ (2 : ℝ) ^ ε - 1 := min_le_right _ _
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 : ℝ) ^ ε⁻¹)
  have hKpow : (2 : ℝ) ≤ (K : ℝ) ^ ε := calc
    (2 : ℝ) = ((2 : ℝ) ^ ε⁻¹) ^ ε := by
      rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hε.ne', Real.rpow_one]
    _ ≤ (K : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hK.le hε.le
  have hinv : 1 ≤ c⁻¹ := by
    rw [← one_div, le_div_iff₀ hc, one_mul]
    exact hc1
  refine ⟨c⁻¹ ^ K, by positivity, fun n hn => ?_⟩
  let A := n.primeFactors
  let weight := fun p : ℕ => if p < K then c⁻¹ else 1
  have hloc (p : ℕ) (hp : p ∈ A) :
      (n.factorization p : ℝ) + 1 ≤ weight p * ((p : ℝ) ^ ε) ^ n.factorization p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_cases hsmall : p < K
    · simpa [weight, hsmall] using
        divisor_prime_power_bound hε hc hc1 hcε hprime.two_le (n.factorization p)
    · have hle : (K : ℝ) ≤ p := by exact_mod_cast le_of_not_gt hsmall
      have hp2 := hKpow.trans (Real.rpow_le_rpow (Nat.cast_nonneg K) hle hε.le)
      have hber := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) (n.factorization p)
      have h2 : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ n.factorization p := by
        have htwo : (1 : ℝ) + 1 = 2 := by norm_num
        simpa only [mul_one, htwo, add_comm (1 : ℝ) (n.factorization p : ℝ)] using hber
      simp only [weight, if_neg hsmall, one_mul]
      exact h2.trans (pow_le_pow_left₀ (by norm_num) hp2 _)
  have hcap : (∏ p ∈ A, weight p) ≤ c⁻¹ ^ K := by
    have hsub : A.filter (· < K) ⊆ Finset.range K := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    calc
      (∏ p ∈ A, weight p) = ∏ _p ∈ A.filter (· < K), c⁻¹ := by
        simp only [weight, Finset.prod_filter]
      _ = c⁻¹ ^ (A.filter (· < K)).card := by simp
      _ ≤ c⁻¹ ^ K := pow_right_mono₀ hinv (by simpa using Finset.card_le_card hsub)
  have hnat : (∏ p ∈ A, p ^ n.factorization p) = n := by
    simpa [A, Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have hreal : (∏ p ∈ A, (p : ℝ) ^ n.factorization p) = n := by
    exact_mod_cast hnat
  have hpow : (∏ p ∈ A, ((p : ℝ) ^ ε) ^ n.factorization p) = (n : ℝ) ^ ε := by
    simp_rw [Real.rpow_pow_comm (Nat.cast_nonneg _) ε _]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity) _, hreal]
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ A, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ A, weight p * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod (fun _ _ => by positivity) hloc
    _ = (∏ p ∈ A, weight p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hpow]
    _ ≤ c⁻¹ ^ K * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hcap (by positivity)

end RiemannResearch.Analysis.InghamInverse
