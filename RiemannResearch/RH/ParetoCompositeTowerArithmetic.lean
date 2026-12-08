import RiemannResearch.RH.ParetoCompositeTowerRank
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Factorial and balanced prime-power divisor towers

This formalizes divisibility, cofinality and exact legal rank for
factorial and balanced towers. The balanced tower is literally the product of the
first j primes, each to exponent j. No logarithmic divisor-mesh estimate,
legal-kernel convergence or reduced-Palm trace comparison is inferred.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.QFullDivisorProjection

/-- Factorial tower with every period composite. -/
def factorialPeriod (j : ℕ) : ℕ+ := ⟨(j+4).factorial, Nat.factorial_pos _⟩

theorem factorialPeriod_nested {i j : ℕ} (hij : i ≤ j) :
    (factorialPeriod i : ℕ) ∣ (factorialPeriod j : ℕ) :=
  Nat.factorial_dvd_factorial (by omega)

theorem factorialPeriod_exhausts (d : ℕ) (hd : 0 < d) :
    ∀ᶠ j in atTop, d ∣ (factorialPeriod j : ℕ) := by
  filter_upwards [eventually_ge_atTop d] with j hj
  exact Nat.dvd_factorial hd (by omega)

theorem factorialPeriod_not_prime (j : ℕ) :
    ¬ (factorialPeriod j : ℕ).Prime := by
  have hfour : 4 ∣ (factorialPeriod j : ℕ) :=
    Nat.dvd_factorial (by decide) (by omega)
  intro hp
  rcases (Nat.dvd_prime hp).mp hfour with h | h
  · omega
  · rw [← h] at hp
    exact (by decide : ¬ Nat.Prime 4) hp

/-- The natural LCM stage embeds into the factorial stage at the same cutoff. -/
theorem compositePeriod_dvd_factorialPeriod (j : ℕ) :
    (compositePeriod j : ℕ) ∣ (factorialPeriod j : ℕ) := by
  change (Finset.Icc 1 (j+4)).lcm id ∣ (j+4).factorial
  apply Finset.lcm_dvd
  intro d hd
  exact Nat.dvd_factorial (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2

theorem factorialPeriod_rank_lower (j : ℕ) :
    j+3 ≤ Module.finrank ℝ (paretoStage (factorialPeriod j)) := by
  rw [paretoStage_finrank_eq_divisors]
  have hsub : Finset.Icc 1 (j+4) ⊆ (factorialPeriod j : ℕ).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr
      ⟨Nat.dvd_factorial (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2,
        (factorialPeriod j).ne_zero⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

theorem factorialPeriod_rank_tendsto :
    Tendsto (fun j => Module.finrank ℝ (paretoStage (factorialPeriod j))) atTop atTop :=
  tendsto_atTop_mono (fun j => (Nat.le_add_right j 3).trans
    (factorialPeriod_rank_lower j)) tendsto_id

private def primePowerProduct (j e : ℕ) : ℕ :=
  ∏ i ∈ Finset.range j, (Nat.nth Nat.Prime i)^e

private theorem primePowerProduct_pos (j e : ℕ) : 0 < primePowerProduct j e := by
  apply Finset.prod_pos
  intro i _
  exact pow_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos e

private theorem primePowerProduct_succ (j e : ℕ) :
    primePowerProduct (j+1) e = primePowerProduct j e * (Nat.nth Nat.Prime j)^e :=
  Finset.prod_range_succ _ _

private theorem primePowerProduct_factor_dvd {i j : ℕ} (hij : i < j) (e : ℕ) :
    (Nat.nth Nat.Prime i)^e ∣ primePowerProduct j e := by
  induction j with
  | zero => omega
  | succ j ih =>
      rw [primePowerProduct_succ]
      by_cases hi : i = j
      · subst i
        exact dvd_mul_left _ _
      · exact (ih (by omega)).trans (dvd_mul_right _ _)

/-- Equal exponent on the first j primes, exactly the balanced tower in the Atlas. -/
def balancedPeriod (j : ℕ) : ℕ+ :=
  ⟨primePowerProduct j j, primePowerProduct_pos j j⟩

theorem balancedPeriod_nested {i j : ℕ} (hij : i ≤ j) :
    (balancedPeriod i : ℕ) ∣ (balancedPeriod j : ℕ) := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
      refine ih.trans ?_
      change primePowerProduct j j ∣ primePowerProduct (j+1) (j+1)
      rw [primePowerProduct_succ]
      have he : primePowerProduct j j ∣ primePowerProduct j (j+1) :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow _ (Nat.le_succ j))
      exact he.trans (dvd_mul_right _ _)

theorem balancedPeriod_exhausts (d : ℕ) (hd : 0 < d) :
    ∀ᶠ j in atTop, d ∣ (balancedPeriod j : ℕ) := by
  let B := max (d.primeFactors.sup (Nat.count Nat.Prime))
    (d.primeFactors.sup d.factorization) + 1
  filter_upwards [eventually_ge_atTop B] with j hj
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  cases k with
  | zero => simp
  | succ k =>
      have hpd : p ∣ d := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk
      have hpf : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩
      have hi : Nat.count Nat.Prime p < j := by
        have hi := Finset.le_sup (f := Nat.count Nat.Prime) hpf
        dsimp [B] at hj
        omega
      have hk : k+1 ≤ j := by
        have hk := (hp.pow_dvd_iff_le_factorization hd.ne').mp hpk
        have he := Finset.le_sup (f := d.factorization) hpf
        dsimp [B] at hj
        omega
      have hfactor : p^j ∣ (balancedPeriod j : ℕ) := by
        change p^j ∣ primePowerProduct j j
        simpa only [Nat.nth_count hp] using primePowerProduct_factor_dvd hi j
      exact (pow_dvd_pow p hk).trans hfactor

private theorem primePowerProduct_card_divisors (j e : ℕ) :
    (primePowerProduct j e).divisors.card = (e+1)^j := by
  induction j with
  | zero => simp [primePowerProduct]
  | succ j ih =>
      have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
      have hcop : (Nat.nth Nat.Prime j).Coprime (primePowerProduct j e) := by
        apply hp.coprime_iff_not_dvd.mpr
        intro h
        change Nat.nth Nat.Prime j ∣
          ∏ i ∈ Finset.range j, (Nat.nth Nat.Prime i)^e at h
        obtain ⟨i,hi,hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
        have he : Nat.nth Nat.Prime j = Nat.nth Nat.Prime i :=
          (Nat.prime_dvd_prime_iff_eq hp
            (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i)).mp
              (hp.dvd_of_dvd_pow hpi)
        have hji : j = i := (Nat.nth_injective Nat.infinite_setOfPred_prime) he
        exact (Nat.ne_of_lt (Finset.mem_range.mp hi)) hji.symm
      have hpowcop : (primePowerProduct j e).Coprime ((Nat.nth Nat.Prime j)^e) := by
        simpa only [pow_one] using (hcop.pow e 1).symm
      rw [primePowerProduct_succ, hpowcop.card_divisors_mul, ih]
      have hcard : ((Nat.nth Nat.Prime j)^e).divisors.card = e+1 := by
        rw [← ArithmeticFunction.sigma_zero_apply,
          ArithmeticFunction.sigma_zero_apply_prime_pow hp]
      rw [hcard, pow_succ]

/-- Exact legal rank, including the initial stages j=0 and j=1. -/
theorem balancedPeriod_rank (j : ℕ) :
    Module.finrank ℝ (paretoStage (balancedPeriod j)) = (j+1)^j-1 := by
  rw [paretoStage_finrank_eq_divisors]
  exact congrArg (fun n : ℕ => n-1) (primePowerProduct_card_divisors j j)

theorem balancedPeriod_rank_lower (j : ℕ) :
    j ≤ Module.finrank ℝ (paretoStage (balancedPeriod j)) := by
  rw [balancedPeriod_rank]
  cases j with
  | zero => simp
  | succ k =>
      have hpow : k+2 ≤ (k+2)^(k+1) := by
        rw [pow_succ]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      change k+1 ≤ (k+2)^(k+1)-1
      omega

theorem balancedPeriod_rank_tendsto :
    Tendsto (fun j => Module.finrank ℝ (paretoStage (balancedPeriod j))) atTop atTop :=
  tendsto_atTop_mono balancedPeriod_rank_lower tendsto_id

/-- The two small initial stages are immaterial; every stage j≥2 is composite. -/
theorem balancedPeriod_not_prime {j : ℕ} (hj : 2 ≤ j) :
    ¬ (balancedPeriod j : ℕ).Prime := by
  have htwo : 2^j ∣ (balancedPeriod j : ℕ) := by
    change 2^j ∣ primePowerProduct j j
    simpa only [Nat.nth_prime_zero_eq_two] using
      primePowerProduct_factor_dvd (show 0 < j by omega) j
  have hfour : 4 ∣ (balancedPeriod j : ℕ) :=
    (show 4 ∣ 2^j by simpa using (pow_dvd_pow (2 : ℕ) hj)).trans htwo
  intro hp
  rcases (Nat.dvd_prime hp).mp hfour with h | h
  · omega
  · rw [← h] at hp
    exact (by decide : ¬ Nat.Prime 4) hp

end RiemannResearch.RH.QFullDivisorProjection
