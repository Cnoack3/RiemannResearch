import RiemannResearch.Analysis.PrimeShiftTupleDyadic
import RiemannResearch.Analysis.PrimeShiftIncrement
import RiemannResearch.Analysis.PrimeShiftRank
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Summing the reversible pair mask

Source: user-provided dyadic pair-mask argument. The error is signed.
The scale starts at one. Its upper endpoint is increased by two
because the rank counts pairs ending at or below the cutoff.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

open Zeta23

def edge (j : ℕ) := 2 ^ j + 2

def count (j : ℕ) := (C (edge j)).rank

def delta (j : ℕ) := increment (2 ^ j)

def err (j : ℕ) : ℝ := mass j - delta j

def cumulative (J : ℕ) : ℝ := ∑ j ∈ range J, mass j

theorem count_mono : Monotone count := by
  intro i j hij
  rw [count, count, rank_commutator, rank_commutator, rank_shift, rank_shift]
  refine card_le_card fun p hp => ?_
  rw [mem_starts] at hp ⊢
  exact ⟨hp.1,hp.2.trans (Nat.add_le_add_right
    (Nat.pow_le_pow_right (by decide : 0 < 2) hij) 2)⟩

theorem count_zero : count 0 = 0 := by
  rw [count, rank_commutator, rank_shift, card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨ht,hu⟩ := (mem_starts _ _).mp hp
  have hp2 := ht.1.two_le
  norm_num [edge] at hu
  omega

theorem delta_eq (j : ℕ) : (delta j : ℝ) = (count (j + 1) : ℝ) - count j := by
  have he : delta j = count (j + 1) - count j := by
    rw [delta, increment, count, count, edge, edge, pow_succ']
  rw [he, Nat.cast_sub (count_mono (Nat.le_succ j))]

theorem partial_eq (J : ℕ) : cumulative J - count J = ∑ j ∈ range J, err j := by
  simp_rw [err, delta_eq]
  rw [sum_sub_distrib, sum_range_sub (fun i => (count i : ℝ)), count_zero, Nat.cast_zero, sub_zero]
  rfl

theorem err_bound (rh : RiemannHypothesis) :
    ∀ᶠ j : ℕ in atTop, |err j| ≤ 1 / 4 * (1 / 2 : ℝ) ^ j := by
  filter_upwards [dyadic_mass rh] with j hj
  exact hj.1.trans (le_of_eq (by rw [div_pow, one_pow]; ring))

theorem summable_err (rh : RiemannHypothesis) : Summable err := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)).mul_left (1 / 4)
  exact Summable.of_norm_bounded_eventually h (by
    simpa only [Nat.cofinite_eq_atTop,Real.norm_eq_abs] using err_bound rh)

def offset : ℝ := ∑' j, err j

theorem offset_limit (rh : RiemannHypothesis) :
    Tendsto (fun J => cumulative J - count J) atTop (𝓝 offset) := by
  simp_rw [partial_eq]
  exact (summable_err rh).hasSum.tendsto_sum_nat

theorem count_atTop_iff :
    Tendsto (fun j => (count j : ℝ)) atTop atTop ↔ ∀ N : ℕ, ∃ p > N, Twin p := by
  rw [← unbounded_iff]
  constructor
  · intro h k
    obtain ⟨j,hj⟩ := (h.eventually (eventually_gt_atTop (k : ℝ))).exists
    refine ⟨edge j,?_⟩
    have he : k < count j := Nat.cast_lt.mp hj
    rwa [count,rank_commutator] at he
  · intro h
    apply tendsto_natCast_atTop_atTop.comp
    refine tendsto_atTop.2 fun k => ?_
    obtain ⟨X,hX⟩ := h k
    have hs : (T X).rank ≤ count X := by
      rw [count,rank_commutator,rank_shift,rank_shift]
      refine card_le_card fun p hp => ?_
      rw [mem_starts] at hp ⊢
      exact ⟨hp.1,hp.2.trans (Nat.lt_two_pow_self.le.trans (Nat.le_add_right _ _))⟩
    exact eventually_atTop.2 ⟨X,fun j hj => hX.le.trans (hs.trans (count_mono hj))⟩

theorem divergence_iff (rh : RiemannHypothesis) :
    Tendsto cumulative atTop atTop ↔ ∀ N : ℕ, ∃ p > N, Twin p := by
  rw [← count_atTop_iff]
  have hs := offset_limit rh
  constructor
  · intro hp
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hp.eventually (eventually_ge_atTop (b + offset + 1)),
      hs.eventually (gt_mem_nhds (by linarith : offset < offset + 1))] with j h1 h2
    change cumulative j - count j < offset + 1 at h2
    linarith
  · intro hc
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hc.eventually (eventually_ge_atTop (b - offset + 1)),
      hs.eventually (lt_mem_nhds (by linarith : offset - 1 < offset))] with j h1 h2
    change offset - 1 < cumulative j - count j at h2
    change b - offset + 1 ≤ (count j : ℝ) at h1
    linarith

theorem offset_tail (rh : RiemannHypothesis) :
    ∀ᶠ J : ℕ in atTop, |cumulative J - count J - offset| ≤ (1 / 2 : ℝ) ^ (J + 1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (err_bound rh)
  filter_upwards [eventually_ge_atTop N] with J hJ
  have ht := (summable_nat_add_iff J).mpr (summable_err rh)
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)).mul_left (1 / 4 * (1 / 2 : ℝ) ^ J)
  have he : (∑' i, ‖err (i + J)‖) ≤ ∑' i : ℕ, (1 / 4 * (1 / 2 : ℝ) ^ J) * (1 / 2) ^ i := by
    apply ht.norm.tsum_le_tsum _ hg.summable
    intro i
    rw [Real.norm_eq_abs]
    exact (hN (i + J) (by omega)).trans (le_of_eq (by rw [pow_add]; ring))
  rw [hg.tsum_eq] at he
  rw [partial_eq, offset, ← (summable_err rh).sum_add_tsum_nat_add J, sub_add_cancel_left,
    abs_neg, ← Real.norm_eq_abs]
  exact ((norm_tsum_le_tsum_norm ht.norm).trans he).trans (le_of_eq (by rw [pow_succ]; ring))

theorem finite_delta (h : ¬ ∀ N : ℕ, ∃ p > N, Twin p) :
    ∀ᶠ j : ℕ in atTop, delta j = 0 := by
  push Not at h
  obtain ⟨N,hN⟩ := h
  filter_upwards [eventually_ge_atTop N] with j hj
  rw [delta,increment_count,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hi,ht⟩ := mem_filter.mp hp
  exact hN p (lt_trans (hj.trans_lt Nat.lt_two_pow_self) (mem_Ioc.mp hi).1) ht

theorem summable_iff (rh : RiemannHypothesis) :
    Summable mass ↔ ¬ ∀ N : ℕ, ∃ p > N, Twin p := by
  constructor
  · intro hs ht
    have hu := (divergence_iff rh).mpr ht
    obtain ⟨J,hl,hh⟩ := ((hu.eventually (eventually_gt_atTop ((∑' j, mass j) + 1))).and
      (hs.hasSum.tendsto_sum_nat.eventually
        (gt_mem_nhds (show (∑' j, mass j) < (∑' j, mass j) + 1 by linarith)))).exists
    exact (not_lt.mpr hl.le) hh
  · intro h
    apply Summable.of_norm_bounded_eventually (summable_err rh).norm
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [finite_delta h] with j hj
    simp [err,hj]

end RiemannResearch.Analysis.PrimeShift.Reversible
