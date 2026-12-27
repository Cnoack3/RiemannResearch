import RiemannResearch.Analysis.PrimeShiftTupleVote
import RiemannResearch.Analysis.PrimeShiftTupleCrossing
import RiemannResearch.Analysis.PrimeShiftIncrement
import RiemannResearch.Analysis.PrimeShiftRank
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# One fixed pair projection suffices on dyadic blocks

Source: user-provided reversible tuple argument. The cofinality proof
uses the same dyadic covering as PrimeShift.grid_iff. The width is two,
and the polynomial depth depends only on the dyadic index.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

def depth (j : ℕ) := Nat.log 2 (2 * j) + 1

def mass (j : ℕ) : ℝ := total (2 ^ j) 2 (depth j)

theorem depth_bound (j : ℕ) :
    ((2 ^ j : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 ^ depth j) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm j 2]
  exact pow_le_pow_right₀ (by norm_num)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * j)).le

theorem dyadic_mass (rh : RiemannHypothesis) :
    ∀ᶠ j : ℕ in atTop,
      |mass j - increment (2 ^ j)| ≤ 1 / (4 * (2 : ℝ) ^ j) ∧
      (1 / (4 * (2 : ℝ) ^ j) < mass j ↔ 0 < increment (2 ^ j)) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (one_pair_test rh)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (crossing_count rh)
  filter_upwards [eventually_ge_atTop (max 4 (max A B))] with j hj
  have ht : j < 2 ^ j := Nat.lt_two_pow_self
  have hk : good (2 ^ j) 2 := by
    refine ⟨by decide,?_⟩
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast (show (2 : ℕ) ^ 2 ≤ 2 ^ j by omega)
  have he := hA (2 ^ j) (by omega) 2 hk (depth j) (depth_bound j)
  rw [← card_pos, hB (2 ^ j) (by omega) 2 hk, Nat.cast_pow, Nat.cast_ofNat] at he
  exact he

theorem fixed_pair_iff (rh : RiemannHypothesis) :
    (∀ M : ℕ, ∃ j ≥ M, 1 / (4 * (2 : ℝ) ^ j) < mass j) ↔
      ∀ N : ℕ, ∃ p > N, Twin p := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (dyadic_mass rh)
  constructor
  · intro h N
    obtain ⟨j,hj,hm⟩ := h (max B N)
    have hi := (hB j ((le_max_left B N).trans hj)).2.mp hm
    rw [increment_count] at hi
    obtain ⟨p,hp⟩ := card_pos.mp hi
    obtain ⟨hw,ht⟩ := mem_filter.mp hp
    exact ⟨p,lt_trans (((le_max_right B N).trans hj).trans_lt Nat.lt_two_pow_self)
      (mem_Ioc.mp hw).1,ht⟩
  · intro h M
    obtain ⟨p,hp,ht⟩ := h (2 ^ (max B M))
    let j := Nat.log 2 (p - 1)
    have h2 := ht.1.two_le
    have hlo : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
    have hhi : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hj : max B M ≤ j := by
      by_contra! hn
      have hs := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ max B M by omega)
      omega
    refine ⟨j,(le_max_right B M).trans hj,(hB j ((le_max_left B M).trans hj)).2.mpr ?_⟩
    rw [increment_count]
    rw [pow_succ, Nat.mul_comm] at hhi
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,ht⟩⟩

end RiemannResearch.Analysis.PrimeShift.Reversible
