import RiemannResearch.Analysis.FZRationalForm
import RiemannResearch.Analysis.DivisorCountSubpower
import Mathlib.Tactic

/-!
# The logarithmic main term at every rational ratio

The product of two divisor sums after (10) of RH/FZPhaseSelberg.md
has a subpower bound uniform over the auxiliary cutoffs. This treats
the logarithmic main term once the smoothed kernel has been expanded.
-/

noncomputable section
open Filter
open scoped Real Topology
namespace RiemannResearch.Analysis.FZInterval
open RiemannResearch.NumberTheory.PrimeNumberTheorem
open RiemannResearch.NumberTheory.PrimeNumberTheorem.FixedPrimeCylinder

theorem exclusion_le_divisors {n : ℕ} (hn : n ≠ 0) :
    exclusionCost n.primeFactors ≤ (n.divisors.card : ℝ) := by
  rw [Nat.card_divisors hn]
  push_cast
  refine Finset.prod_le_prod ?_ ?_
  · intro p hp
    exact zero_le_one.trans (prime_exclusion (Nat.prime_of_mem_primeFactors hp)).1
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
  have h₃ : p ∈ n.factorization.support := hp
  have hf : (1 : ℝ) ≤ n.factorization p := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h₃)
  have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h₂
  rw [← one_div, div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ n.factorization p + 1 by linarith)
    (by linarith : 0 ≤ 1 - (p : ℝ)⁻¹)]

theorem rational_normalized {H : ℝ} (hh : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q : ℕ}, q ≠ 0 → ∀ {U V X c : ℝ},
      1 ≤ U → U ≤ X → 1 ≤ V → V ≤ X → 1 ≤ Real.log X → |c| ≤ H * Real.log X →
      |rationalForm q.primeFactors U V c| / Real.log X ^ 2 ≤ K * (q.divisors.card : ℝ) ^ 2 := by
  obtain ⟨C, hc, hC⟩ := rationalForm_bound
  refine ⟨C * 2 * (H + 4), by positivity, ?_⟩
  intro q hq U V X c hu hu' hv hv' hx hcx
  have hq' : ∀ p ∈ q.primeFactors, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  have hp := zero_le_one.trans (exclusion_one hq')
  have he := pow_le_pow_left₀ hp (exclusion_le_divisors hq) 2
  have hl : 0 < Real.log X := by linarith
  rw [div_le_iff₀ (by positivity)]
  refine (hC _ hq' _ _ _ _ hu hu' hv hv').trans ?_
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he hc)
    (show 1 + Real.log X ≤ 2 * Real.log X by linarith) (by positivity) (by positivity))
    (show |c| + 2 * (1 + Real.log X) ≤ (H + 4) * Real.log X by linarith)
    (by positivity) (by positivity)).trans_eq ?_
  ring

/-- The pairs may form any subset of the divisor square. In particular the
cutoffs X/u and X/v need only be used where both are at least one. -/
theorem rational_subpower {H ε : ℝ} (hh : 0 ≤ H) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q : ℕ}, q ≠ 0 → ∀ {X : ℝ}, 1 ≤ Real.log X →
      ∀ (J : Finset (ℕ × ℕ)) (U V c a : ℕ × ℕ → ℝ),
      J ⊆ q.divisors ×ˢ q.divisors →
      (∀ j ∈ J, 1 ≤ U j ∧ U j ≤ X ∧ 1 ≤ V j ∧ V j ≤ X ∧
        |c j| ≤ H * Real.log X ∧ |a j| ≤ 1) →
      ∑ j ∈ J, |a j * rationalForm q.primeFactors (U j) (V j) (c j)| / Real.log X ^ 2 ≤
        K * (q : ℝ) ^ ε := by
  obtain ⟨A, ha, hA⟩ := rational_normalized hh
  obtain ⟨B, hb, hB⟩ := InghamInverse.divisor_count_subpower (ε / 4) (by positivity)
  refine ⟨A * B ^ 4, by positivity, ?_⟩
  intro q hq X hx J U V c a hJ h
  have hc : (J.card : ℝ) ≤ (q.divisors.card : ℝ) ^ 2 := by
    have hi := Finset.card_le_card hJ
    rw [Finset.card_product] at hi
    rw [sq]
    exact_mod_cast hi
  refine le_trans (b := ∑ _j ∈ J, A * (q.divisors.card : ℝ) ^ 2) ?_ ?_
  · apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hu, hu', hv, hv', hcx, hj'⟩ := h j hj
    rw [abs_mul, mul_div_assoc]
    exact (mul_le_of_le_one_left (by positivity) hj').trans
      (hA hq hu hu' hv hv' hx hcx)
  rw [Finset.sum_const, nsmul_eq_mul]
  have he' : ((q : ℝ) ^ (ε / 4)) ^ 4 = (q : ℝ) ^ ε := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    push_cast
    ring_nf
  calc
    _ ≤ (q.divisors.card : ℝ) ^ 2 * (A * (q.divisors.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = A * (q.divisors.card : ℝ) ^ 4 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hB q hq) 4) ha).trans_eq
      (by rw [mul_pow, he']; ring)

#print axioms rational_subpower

end RiemannResearch.Analysis.FZInterval
