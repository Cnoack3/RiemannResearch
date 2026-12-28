import RiemannResearch.Analysis.PrimeShiftForwardPhase
import RiemannResearch.Analysis.PrimeShiftTupleVote
import RiemannResearch.Analysis.PrimeShiftTupleCrossing
import RiemannResearch.Analysis.PrimeShiftOrdinateSpacing
import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.Analysis.PrimeShiftIncrement
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Perfect-power exclusion and the exact quadratic energy identity

Source: user-provided exact phase proposal. Exclusion is a bounded search
over integer bases and exponents. The shifted prime bit only occurs in the
proof and in the comparison quantities.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible.Forward

open Zeta23 PrimeWordSampling ActualZeroOrdinate GeneralFrequencyFMZ ZeroOrdinate
  FMZQuantitativeEndpoint OrdinateSpacing

def properPower (n : ℕ) : Prop :=
  ∃ b ∈ Icc 2 n, ∃ e ∈ Icc 2 n, b ^ e = n

instance (n : ℕ) : Decidable (properPower n) := by
  unfold properPower
  infer_instance

theorem properPower_iff (n : ℕ) :
    properPower n ↔ ∃ b e : ℕ, 1 < b ∧ 1 < e ∧ b ^ e = n := by
  constructor
  · rintro ⟨b,hb,e,he,h⟩
    exact ⟨b,e,(mem_Icc.mp hb).1,(mem_Icc.mp he).1,h⟩
  · rintro ⟨b,e,hb,he,rfl⟩
    have h1 : b ^ 1 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he.le
    have h2 : e < b ^ e := Nat.lt_pow_self hb
    rw [pow_one] at h1
    exact ⟨b,mem_Icc.mpr ⟨hb,h1⟩,e,mem_Icc.mpr ⟨he,h2.le⟩,rfl⟩

theorem prime_retained {n : ℕ} (hp : n.Prime) : ¬ properPower n := by
  intro h
  obtain ⟨b,e,_,he,rfl⟩ := (properPower_iff n).mp h
  exact Nat.Prime.not_prime_pow he hp

theorem binary {n : ℕ} (hn : 1 < n) (h : ¬ properPower n) :
    score n = truth n := by
  unfold truth
  by_cases hp : n.Prime
  · rw [if_pos hp]
    exact (score_range hn).2.2.1 hp
  · have ho : ¬ IsPrimePow n := by
      intro hh
      obtain ⟨b,e,hb,he,hbe⟩ := (isPrimePow_nat_iff n).mp hh
      by_cases he1 : e = 1
      · rw [he1,pow_one] at hbe
        exact hp (hbe ▸ hb)
      · exact h ((properPower_iff n).mpr ⟨b,e,hb.one_lt,by omega,hbe⟩)
    rw [if_neg hp,score,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr ho,zero_div]

def retained (X : ℕ) := (anchors X).filter fun p => ¬ properPower (p + 2)

theorem kept_count {X : ℕ} (hx : 3 ≤ X) :
    ∑ p ∈ retained X, truth (p + 2) = (increment X : ℝ) := by
  rw [← truth_count hx]
  refine sum_subset (filter_subset _ _) ?_
  intro p hp ho
  have h : ¬ (p + 2).Prime := fun h => ho (mem_filter.mpr ⟨hp,prime_retained h⟩)
  exact if_neg h

def A (X k p : ℕ) := detector (fullHeight X) k p

def Q (X k : ℕ) := ∑ p ∈ retained X, A X k p ^ 2

def residual (X k p : ℕ) := A X k p - truth (p + 2)

def noise (X k : ℕ) := ∑ p ∈ retained X, residual X k p ^ 2

theorem energy_identity {X : ℕ} (hx : 3 ≤ X) (k : ℕ) :
    Q X k = (increment X : ℝ) +
      2 * (∑ p ∈ retained X, truth (p + 2) * residual X k p) + noise X k := by
  rw [Q, noise, ← kept_count hx, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold residual truth
  split <;> ring

theorem Q_nonneg (X k : ℕ) : 0 ≤ Q X k := sum_nonneg fun _ _ => sq_nonneg _

theorem noise_nonneg (X k : ℕ) : 0 ≤ noise X k := sum_nonneg fun _ _ => sq_nonneg _

theorem retained_card (X : ℕ) : (retained X).card ≤ X := by
  unfold retained anchors
  refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
  rw [Nat.card_Ioc]
  omega

def Accurate (X k : ℕ) (ε : ℝ) : Prop :=
  ∀ p ∈ retained X, |residual X k p| ≤ ε

theorem noise_le {X k : ℕ} {ε : ℝ} (h : Accurate X k ε) :
    noise X k ≤ (X : ℝ) * ε ^ 2 := by
  calc
    _ ≤ ∑ _p ∈ retained X, ε ^ 2 := by
      refine sum_le_sum fun p hp => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h p hp) _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (retained_card X)) (sq_nonneg _)

theorem empty_eq {X : ℕ} (h : increment X = 0) (k : ℕ) : Q X k = noise X k := by
  rw [increment_count,card_eq_zero] at h
  change (Ioc X (2 * X)).filter Twin = ∅ at h
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨ha,_⟩ := mem_filter.mp hp
  obtain ⟨hi,hpr,_⟩ := mem_filter.mp ha
  have hn : ¬ (p + 2).Prime := by
    intro hn
    have hm : p ∈ (Ioc X (2 * X)).filter Twin := mem_filter.mpr ⟨hi,hpr,hn⟩
    rw [h] at hm
    exact notMem_empty p hm
  simp [residual,truth,hn]

theorem occupied_le {X k : ℕ} {ε : ℝ} (hx : 3 ≤ X)
    (h : Accurate X k ε) (he : ε ≤ 1) :
    (1 - ε) ^ 2 * (increment X : ℝ) ≤ Q X k := by
  rw [← kept_count hx, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have ht := (abs_le.mp (h p hp)).1
  unfold residual truth at ht
  unfold truth
  by_cases hn : (p + 2).Prime
  · rw [if_pos hn] at ht ⊢
    rw [mul_one]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · rw [if_neg hn,mul_zero]
    exact sq_nonneg _

def cubic (X k : ℕ) := ∑ p ∈ retained X, A X k p ^ 2 * (3 - 2 * A X k p)

theorem cubic_le {X k : ℕ} {ε : ℝ} (hx : 3 ≤ X)
    (h : Accurate X k ε) (he : ε ≤ 1 / 4) :
    |cubic X k - increment X| ≤ 4 * noise X k := by
  rw [cubic, ← kept_count hx, ← sum_sub_distrib, noise, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  simpa only [sq_abs,residual] using cubic_error (u := A X k p) (p + 2) ((h p hp).trans he)

theorem binary_recovery (rh : RiemannHypothesis) :
    ∃ a : ℝ, 0 < a ∧ ∀ X : ℕ, 3 ≤ X → ∀ k : ℕ, 0 < k → Accurate X k (error a X k) := by
  obtain ⟨a,ha,h⟩ := recovery rh
  refine ⟨a,ha,?_⟩
  intro X hx k hk p hp
  obtain ⟨hpa,hpow⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hpa).1
  have hb := h X (by exact_mod_cast hx) p (Nat.cast_le.mpr hl.le) (by exact_mod_cast hu) k hk
  rw [binary (by omega : 1 < p + 2) hpow] at hb
  exact hb

end RiemannResearch.Analysis.PrimeShift.Reversible.Forward
