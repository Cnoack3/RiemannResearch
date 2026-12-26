import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Convergence and positivity of the shift-two singular series

Source: user-provided argument, *Twin primes and the infinite CRT*, p. 1.
The local factor at two is 2. The loss at every odd prime is a square
reciprocal with a distinct integer denominator.
-/

namespace RiemannResearch.TwinCRT

abbrev OddPrime := {p : ℕ // p.Prime ∧ 2 < p}

noncomputable def oddFactor (p : OddPrime) : ℝ :=
  1 - 1 / ((p.val : ℝ) - 1) ^ 2

noncomputable def S : ℝ := 2 * ∏' p : OddPrime, oddFactor p

theorem oddFactor_pos (p : OddPrime) : 0 < oddFactor p := by
  have hp : (2 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.2
  have hs : 1 < ((p.val : ℝ) - 1) ^ 2 := by nlinarith [sq_nonneg ((p.val : ℝ) - 2)]
  exact sub_pos.mpr ((div_lt_iff₀ (lt_trans zero_lt_one hs)).mpr (by simpa using hs))

theorem oddFactor_log_summable :
    Summable (fun p : OddPrime => Real.log (oddFactor p)) := by
  have hi : Function.Injective (fun p : OddPrime => p.val - 1) := by
    intro p q h
    have hp := p.property.2
    have hq := q.property.2
    apply Subtype.ext
    change p.val - 1 = q.val - 1 at h
    omega
  have hs : Summable (fun p : OddPrime => 1 / ((p.val : ℝ) - 1) ^ 2) := by
    refine ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide) |>.comp_injective hi).congr ?_
    intro p
    have hp : 1 ≤ p.val := le_trans (by decide : 1 ≤ 2) p.property.2.le
    simp only [Function.comp_apply, Nat.cast_sub hp, Nat.cast_one]
  simpa only [oddFactor, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg

theorem oddFactor_hasProd : HasProd oddFactor (∏' p, oddFactor p) :=
  (Real.multipliable_of_summable_log oddFactor_pos oddFactor_log_summable).hasProd

theorem S_pos : 0 < S := by
  rw [S, ← Real.rexp_tsum_eq_tprod oddFactor_pos oddFactor_log_summable]
  exact mul_pos zero_lt_two (Real.exp_pos _)

end RiemannResearch.TwinCRT


namespace RiemannResearch.TwinCRT

/-- Delete the two forbidden residues, which coincide at two. -/
def allowed (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (Finset.univ.erase (0 : ZMod p)).erase (-2)

theorem mem_allowed_iff {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    a ∈ allowed p ↔ IsUnit a ∧ IsUnit (a + 2) := by
  simp [allowed, isUnit_iff_ne_zero, Ne, eq_neg_iff_add_eq_zero, and_comm]

theorem allowed_two : (allowed 2).card = 1 := by
  have h : (2 : ZMod 2) = 0 := by decide
  simp [allowed, h, Finset.card_erase_of_mem, ZMod.card]

theorem allowed_odd {p : ℕ} [NeZero p] (hp : 2 < p) :
    (allowed p).card = p - 2 := by
  have h : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)
  have hm : (-2 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) := by simp [h]
  rw [allowed, Finset.card_erase_of_mem hm, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card]
  omega

noncomputable def localRatio (p : ℕ) [NeZero p] : ℝ :=
  (p : ℝ) * (allowed p).card / (Nat.totient p : ℝ) ^ 2

theorem localRatio_two : localRatio 2 = 2 := by
  rw [localRatio, allowed_two, Nat.totient_prime Nat.prime_two]
  norm_num

theorem localRatio_odd (p : OddPrime) [NeZero p.val] : localRatio p.val = oddFactor p := by
  have h2 := p.property.2.le
  have h1 : 1 ≤ p.val := le_trans (by decide : 1 ≤ 2) h2
  have hp : (2 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.2
  have hz : ((p.val : ℝ) - 1) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  rw [localRatio, allowed_odd p.property.2, Nat.totient_prime p.property.1,
    Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one, Nat.cast_two, oddFactor]
  have he : (p.val : ℝ) * ((p.val : ℝ) - 2) = ((p.val : ℝ) - 1) ^ 2 - 1 := by ring
  rw [he, sub_div, div_self hz]

end RiemannResearch.TwinCRT
