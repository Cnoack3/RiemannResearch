import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Positive divisor expansion for the logarithmic gcd factor

For equation (10) in RH/FZPhaseSelberg.md the convolution with the
von Mangoldt function works on all integers, including prime powers.
-/

noncomputable section
namespace RiemannResearch.Analysis.FZInterval

def phiReal : ArithmeticFunction ℝ := ⟨fun n => (Nat.totient n : ℝ), by simp⟩

def weightedLambda : ArithmeticFunction ℝ :=
  ⟨fun n => n * ArithmeticFunction.vonMangoldt n, by simp⟩

def logPhi := weightedLambda * phiReal

theorem sum_phiReal (n : ℕ) : (∑ k ∈ n.divisors, phiReal k) = (n : ℝ) := by
  change (∑ k ∈ n.divisors, (Nat.totient k : ℝ)) = _
  exact_mod_cast Nat.sum_totient n

theorem logPhi_expansion (n : ℕ) :
    logPhi n = ∑ k ∈ n.divisors,
      (k : ℝ) * ArithmeticFunction.vonMangoldt k * (Nat.totient (n / k) : ℝ) := by
  rw [logPhi, ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun k l =>
    (k : ℝ) * ArithmeticFunction.vonMangoldt k * (Nat.totient l : ℝ))

theorem sum_logPhi (n : ℕ) :
    (∑ k ∈ n.divisors, logPhi k) = (n : ℝ) * Real.log n := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, logPhi, mul_assoc, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun k l => weightedLambda k *
      (phiReal * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) l),
    ← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ArithmeticFunction.coe_mul_zeta_apply, sum_phiReal]
  have he : (k : ℝ) * ((n / k : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
  change (k : ℝ) * ArithmeticFunction.vonMangoldt k * _ = _
  rw [mul_right_comm, he]

theorem logPhi_bounds (n : ℕ) : 0 ≤ logPhi n ∧ logPhi n ≤ n * Real.log n := by
  have h (k : ℕ) : 0 ≤ logPhi k := by
    rw [logPhi_expansion]
    exact Finset.sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg _)
  refine ⟨h n, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← sum_logPhi]
  exact Finset.single_le_sum (fun i _ => h i) (Nat.mem_divisors_self _ hn.ne')

#print axioms sum_logPhi
#print axioms logPhi_bounds

end RiemannResearch.Analysis.FZInterval
