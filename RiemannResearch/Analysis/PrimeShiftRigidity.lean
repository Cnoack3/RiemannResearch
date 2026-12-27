import RiemannResearch.Analysis.PrimeShiftMellin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Rank recovery and inverse Mellin rigidity at the log-gap endpoint

For the section ending at X the Mellin coefficients have a positive linear
combination summing to the full rank. A second test only samples once at
each dyadic cutoff and has an absolute separation independent of the site.
The lower bound along arbitrarily large cutoffs is an open arithmetic input.
Source: user-provided shift commutator program and the zeta feature at 1.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift

def tail (n m : ℕ) : ℝ := ratio n ^ m * (1 + m * (1 - ratio n))

theorem residue_identity {n : ℕ} (hn : 0 < n) :
    4 * weight n * ratio n = (1 - ratio n)^2 := by
  unfold weight ratio
  field_simp
  ring

theorem tail_step {n : ℕ} (hn : 0 < n) (m : ℕ) :
    4 * ((m:ℝ)+1) * (weight n * ratio n ^ (m+1)) + tail n (m+1) =
      tail n m := by
  unfold tail
  push_cast
  rw [pow_succ]
  linear_combination ((m:ℝ)+1) * ratio n ^ m * residue_identity hn

theorem rank_partial (X M : ℕ) :
    (∑ k ∈ range M, 4 * ((k:ℝ)+1) * moment X (k+1)) +
      (∑ n ∈ starts X, tail n M) = ((T X).rank : ℝ) := by
  induction M with
  | zero => simp [tail, rank_shift]
  | succ M ih =>
    rw [sum_range_succ, add_assoc, moment, mul_sum, ← sum_add_distrib]
    refine Eq.trans ?_ ih
    congr 1
    exact sum_congr rfl fun n hn => tail_step ((mem_starts X n).mp hn).1.1.pos M

theorem tail_zero {n : ℕ} (hn : 0 < n) :
    Tendsto (tail n) atTop (𝓝 0) := by
  obtain ⟨h,l⟩ := ratio_mem hn
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one h.le l
  have b := tendsto_self_mul_const_pow_of_lt_one h.le l
  have g := a.add (b.mul_const (1 - ratio n))
  rw [zero_mul, add_zero] at g
  apply g.congr
  intro k
  unfold tail
  ring

theorem rank_series (X : ℕ) :
    HasSum (fun k : ℕ => 4 * ((k:ℝ)+1) * (response X (-((k+1:ℕ) : ℂ))).re)
      ((C X).rank : ℝ) := by
  simp_rw [mellin, Complex.ofReal_re, rank_commutator]
  have ht : Tendsto (fun m => ∑ n ∈ starts X, tail n m) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (starts X) (fun n hn =>
      tail_zero ((mem_starts X n).mp hn).1.1.pos)
  have h := (tendsto_const_nhds (x := ((T X).rank : ℝ))).sub ht
  rw [sub_zero] at h
  refine (hasSum_iff_tendsto_nat_of_nonneg ?_ _).mpr ?_
  · intro i
    unfold moment weight ratio
    positivity
  · exact h.congr fun M => (eq_sub_of_add_eq (rank_partial X M)).symm

/-- One nonnegative scalar per section. -/
def probe (X : ℕ) := (X:ℝ)^2 * (response X (-(X:ℂ))).re

def atom (X n : ℕ) : ℝ := (X:ℝ)^2 * (weight n * ratio n ^ X)

theorem probe_eq (X : ℕ) : probe X = ∑ n ∈ starts X, atom X n := by
  rw [probe, mellin, Complex.ofReal_re, moment, mul_sum]
  rfl

theorem atom_nonneg (X n : ℕ) : 0 ≤ atom X n := by
  unfold atom weight ratio
  positivity

theorem probe_ge {p X : ℕ} (ht : Twin p) (hX : p + 2 ≤ X) (hu : X ≤ 4 * p) :
    Real.exp (-8) ≤ probe X := by
  rw [probe_eq]
  have hp := ht.1.pos
  refine le_trans ?_ (single_le_sum (f := atom X)
    (fun n _ => atom_nonneg X n) ((mem_starts X p).mpr ⟨ht,hX⟩))
  have hp' : 0 < (p:ℝ) := by positivity
  have hl : gap p ≤ 2/(p:ℝ) := by
    rw [gap_eq hp]
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    field_simp
    linarith
  have h1 : Real.exp (-8) ≤ ratio p ^ X := by
    rw [← exp_gap hp, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hx : (X:ℝ) ≤ 4*p := by exact_mod_cast hu
    have hh : (X:ℝ) * (2/p) ≤ 8 := by
      rw [← mul_div_assoc, div_le_iff₀ hp']
      linarith
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
  have h2 : 1 ≤ (X:ℝ)^2 * weight p := by
    rw [weight, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    have h : (p:ℝ)+2 ≤ X := by exact_mod_cast hX
    nlinarith [mul_self_le_mul_self (show (0:ℝ) ≤ p+2 by positivity) h]
  rw [atom, ← mul_assoc]
  exact h1.trans (le_mul_of_one_le_left (by unfold ratio; positivity) h2)

/-- If the shift ranks are bounded, all fixed powers are beaten. -/
theorem finite_decay (h : ¬ (∀ k : ℕ, ∃ X : ℕ, k < (T X).rank)) (d : ℕ) :
    Tendsto (fun X : ℕ => (X:ℝ)^d * (response X (-(X:ℂ))).re) atTop (𝓝 0) := by
  rw [unbounded_iff] at h
  push Not at h
  obtain ⟨N,hN⟩ := h
  have hz : Tendsto (fun X : ℕ =>
      ∑ n ∈ starts (N+2), ((X:ℝ)^d * ratio n ^ X) * weight n) atTop (𝓝 0) := by
    have g (n : ℕ) (hn : n ∈ starts (N+2)) := ratio_mem ((mem_starts _ _).mp hn).1.1.pos
    simpa using tendsto_finsetSum (starts (N+2)) (fun n hn =>
      (tendsto_pow_const_mul_const_pow_of_lt_one d (g n hn).1.le (g n hn).2).mul_const
        (weight n))
  apply hz.congr'
  filter_upwards [eventually_ge_atTop (N+2)] with X hX
  have he : starts X = starts (N+2) := by
    ext p
    rw [mem_starts, mem_starts]
    constructor
    · rintro ⟨hp,_⟩
      have hle : p ≤ N := le_of_not_gt fun hv => hN p hv hp
      exact ⟨hp,by omega⟩
    · exact fun h => ⟨h.1,h.2.trans hX⟩
  rw [mellin, Complex.ofReal_re, moment, he, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Dyadic inverse Mellin rigidity. -/
theorem dyadic_iff :
    (∀ k : ℕ, ∃ X : ℕ, k < (T X).rank) ↔
      (∀ M : ℕ, ∃ j ≥ M, Real.exp (-8) ≤ probe (2^j)) := by
  constructor
  · intro h M
    obtain ⟨p,hp,ht⟩ := unbounded_iff.mp h (2^M)
    let j := Nat.log 2 (p+2)
    have h1 : 2 ^ j ≤ p+2 := Nat.pow_log_le_self 2 (by omega)
    have h2 : p+2 < 2 ^ (j+1) := Nat.lt_pow_succ_log_self (by decide) _
    have h3 : M ≤ j+1 := by
      by_contra! hn
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hn.le
      omega
    refine ⟨j+1, h3, probe_ge ht h2.le ?_⟩
    have := ht.1.two_le
    rw [pow_succ]
    omega
  · intro h
    by_contra he
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((finite_decay he 2).eventually (gt_mem_nhds (Real.exp_pos (-8))))
    obtain ⟨j,hj,hj'⟩ := h N
    exact (not_lt_of_ge hj') (hN (2^j) (hj.trans (Nat.lt_two_pow_self).le))

end RiemannResearch.Analysis.PrimeShift
