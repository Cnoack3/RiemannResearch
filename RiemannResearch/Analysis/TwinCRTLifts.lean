import RiemannResearch.Analysis.TwinCRTWindow
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regrouping by signed lift

Source: user-provided argument, *Twin primes and the infinite CRT*, p. 2,
equation (1). The signed lift determines the modulus uniquely away from
zero. We retain both signs of the difference.
-/

noncomputable section
open Finset Filter
namespace RiemannResearch.TwinCRT

def indices (X : ℕ) : Finset ℤ := (Ioo (-(K X : ℤ)) (K X : ℤ)).erase 0

def pairs (P : Finset ℕ) (q : ℕ) (k : ℤ) : ℝ :=
  ∑ p ∈ P, ∑ r ∈ P, if (r : ℤ) - p - 2 = k * q then wt p * wt r else 0

def B (X : ℕ) (k : ℤ) := ∑ q ∈ moduli X, pairs (primesIn X) q k

theorem lift_unique {q q' : ℕ} {d k : ℤ} (hk : k ≠ 0)
    (hq : d = k * q) (hq' : d = k * q') : q = q' := by
  exact_mod_cast mul_left_cancel₀ hk (hq.symm.trans hq')

theorem lift_in_range {X p r q : ℕ} {k : ℤ} (hK : 0 < K X) (hq : q ∈ moduli X)
    (hp : p ∈ primesIn X) (hr : r ∈ primesIn X)
    (hk : k ≠ 0) (he : (r : ℤ) - p - 2 = k * q) : k ∈ indices X := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hh : ((X : ℝ) + 2) / K X < q :=
    (Nat.floor_lt (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hg : (X : ℤ) + 2 < (q : ℤ) * K X := by
    exact_mod_cast (div_lt_iff₀ (by positivity : 0 < (K X : ℝ))).mp hh
  obtain ⟨hpl,hpu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  obtain ⟨hrl,hru⟩ := mem_Ioc.mp (mem_filter.mp hr).1
  have hqz : (0 : ℤ) < q := by positivity
  apply mem_erase.mpr
  refine ⟨hk, mem_Ioo.mpr ⟨?_, ?_⟩⟩
  · apply lt_of_mul_lt_mul_right _ hqz.le
    rw [neg_mul, mul_comm (K X : ℤ)]
    omega
  · apply lt_of_mul_lt_mul_right _ hqz.le
    rw [mul_comm (K X : ℤ)]
    omega

private theorem row_by_index {X q : ℕ} (hK : 0 < K X) (hq : q ∈ moduli X) :
    tailRow (K X) q (primesIn X) wt =
    ∑ k ∈ indices X, pairs (primesIn X) q k * Real.cos (2 * Real.pi * k / K X) := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hqz : (q : ℤ) ≠ 0 := by positivity
  unfold tailRow pairs
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  unfold other
  split
  · rename_i h
    obtain ⟨hd,k,hk⟩ := h
    rw [mul_comm] at hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp [hk] at hd
    have hm := lift_in_range hK hq hp hr hk0 hk
    rw [sum_eq_single_of_mem k hm, if_pos hk, wave_re, hk]
    · congr 2
      push_cast
      field_simp
      <;> ring
    · intro j _ hj
      rw [if_neg (fun h => hj (mul_right_cancel₀ hqz (h.symm.trans hk))), zero_mul]
  · rename_i h
    rw [mul_zero]
    symm
    apply sum_eq_zero
    intro k hk
    have hk0 := (mem_erase.mp hk).1
    have hn : (r : ℤ) - p - 2 ≠ k * q := by
      intro he
      apply h
      exact ⟨he.symm ▸ mul_ne_zero hk0 hqz, ⟨k, he.trans (mul_comm _ _)⟩⟩
    rw [if_neg hn, zero_mul]

/-- Equation (1), retaining the sign and every ordered pair. -/
theorem signed_lifts {X : ℕ} (hQ : (moduli X).Nonempty) (hK : 0 < K X) :
    R X = T X + (∑ k ∈ indices X, Real.cos (2 * Real.pi * k / K X) * B X k) /
      ((moduli X).card * (X : ℝ)) := by
  rw [R_exact hQ, offZero, tail, ← div_mul_eq_div_div]
  rw [sum_congr rfl (fun q hq => row_by_index hK hq), sum_comm]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [B, ← sum_mul, mul_comm]

end RiemannResearch.TwinCRT
