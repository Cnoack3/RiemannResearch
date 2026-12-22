import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.FinitePrimeProductBounds
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
The calibrated twin sieve has zero upper density. Count the possible quotient
and residue pairs for each fixed primorial, then increase the primorial.
The Euler product conversion follows QPrimePowerPrimorial.sieveSlope_primorial_two.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.CalibratedTwins

/-- Each site gives a distinct quotient and a unit residue. -/
theorem sites_primorial_count (X Y : ℕ) (hy : Y ≤ X) (hz : Y ^ 16 ≤ X) :
    (sites X).card ≤ (2 * X / primorial Y + 1) * (primorial Y).totient := by
  classical
  let P := primorial Y
  have hp : 0 < P := primorial_pos Y
  let U := (Finset.range P).filter (Nat.Coprime P)
  have hc : U.card = P.totient := (Nat.totient_eq_card_coprime P).symm
  have hb : (sites X).card ≤ ((Finset.range (2 * X / P + 1)) ×ˢ U).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => (n / P, n % P))
    · intro n hn
      obtain ⟨hi, hs, _⟩ := Finset.mem_filter.mp hn
      have hu := (Finset.mem_Ioc.mp hi).2
      have hcop : Nat.Coprime P n := by
        apply Nat.coprime_of_dvd
        intro q hq hqp hqn
        have hqy : q ≤ Y := hq.dvd_primorial_iff.mp hqp
        exact (hs.1 q hq (hqy.trans hy) ((Nat.pow_le_pow_left hqy 16).trans hz) hqn).elim
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hu)),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hp), ?_⟩⟩
      change Nat.gcd P (n % P) = 1
      rw [Nat.gcd_comm P (n % P), ← Nat.gcd_rec P n]
      exact hcop
    · intro n _ m _ h
      have hq : n / P = m / P := congrArg Prod.fst h
      have hr : n % P = m % P := congrArg Prod.snd h
      calc
        n = P * (n / P) + n % P := (Nat.div_add_mod n P).symm
        _ = P * (m / P) + m % P := by rw [hq, hr]
        _ = m := Nat.div_add_mod m P
  rw [Finset.card_product, Finset.card_range, hc] at hb
  exact hb

theorem sites_ratio_le (X Y : ℕ) (hy : Y ≤ X) (hz : Y ^ 16 ≤ X)
    (hp : primorial Y ≤ X) :
    ((sites X).card : ℝ) / X ≤ 3 * finitePrimeProduct Y := by
  have ht : ((primorial Y).totient : ℝ) = (primorial Y : ℝ) * finitePrimeProduct Y := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors (primorial Y))
    push_cast at h
    rw [primeFactors_primorial] at h
    simpa only [finitePrimeProduct, Nat.primesLE, Nat.succ_eq_add_one, one_div] using h
  have hx : (0 : ℝ) < X := by exact_mod_cast (primorial_pos Y).trans_le hp
  have hk : (2 * X / primorial Y + 1) * primorial Y ≤ 3 * X := by
    rw [Nat.add_mul, one_mul]
    have h := Nat.div_mul_le_self (2 * X) (primorial Y)
    omega
  have hk' : ((↑(2 * X / primorial Y + 1 : ℕ) : ℝ) * (primorial Y : ℝ)) ≤ 3 * (X : ℝ) := by
    exact_mod_cast hk
  apply (div_le_iff₀ hx).mpr
  calc
    _ ≤ (↑(2 * X / primorial Y + 1 : ℕ) : ℝ) * ((primorial Y).totient : ℝ) := by
      exact_mod_cast sites_primorial_count X Y hy hz
    _ = (↑(2 * X / primorial Y + 1 : ℕ) : ℝ) * (primorial Y : ℝ) * finitePrimeProduct Y := by
      rw [ht, mul_assoc]
    _ ≤ 3 * (X : ℝ) * finitePrimeProduct Y :=
      mul_le_mul_of_nonneg_right hk' (finitePrimeProduct_nonneg Y)
    _ = _ := by ring

theorem sites_density_zero :
    Tendsto (fun X : ℕ => ((sites X).card : ℝ) / X) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨Y,hY⟩ := (finitePrimeProduct_tendsto_zero.eventually
    (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
  change finitePrimeProduct Y < ε / 3 at hY
  filter_upwards [eventually_ge_atTop Y, eventually_ge_atTop (Y ^ 16),
    eventually_ge_atTop (primorial Y)] with X hy hz hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (sites_ratio_le X Y hy hz hp).trans_lt (by linarith)

end RiemannResearch.Analysis.CalibratedTwins
