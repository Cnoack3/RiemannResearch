/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fin.Tuple.Sort
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Matching ordered circle phases by a half-turn

Source: user-provided sorted-rank argument. Ranks are zero-based, phases are
in turns, and the empirical distribution counts [0,t). The last rank is
fixed for an odd sample. Labels with equal phases retain their multiplicities.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.SortedPhaseMatching

/-- Uniform empirical error on the half-open initial intervals of the unit interval. -/
def StarBound {n : ℕ} (x : Fin n → ℝ) (D : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |((Finset.univ.filter (fun i => x i < t)).card : ℝ) / n - t| ≤ D

/-- The strict empirical count and its right limit bracket each order statistic,
including at ties. The displayed rank on the right is one-based. -/
theorem orderStatistic_le {n : ℕ} {x : Fin n → ℝ} (hm : Monotone x)
    (hx : ∀ i, x i ∈ Set.Ico (0 : ℝ) 1) {D : ℝ} (hD : StarBound x D)
    (i : Fin n) : |x i - ((i.val : ℝ) + 1) / n| ≤ D := by
  classical
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  let count (t : ℝ) := (Finset.univ.filter (fun j => x j < t)).card
  have hr (t : ℝ) : i.val < count t ↔ x i < t :=
    Tuple.lt_card_lt_iff_apply_lt_of_monotone hm
  have hi : count (x i) ≤ i.val := le_of_not_gt fun h => (lt_irrefl _) ((hr _).mp h)
  have h0 := (abs_le.mp (hD (x i) ⟨(hx i).1, (hx i).2.le⟩)).1
  change -D ≤ (count (x i) : ℝ) / n - x i at h0
  have hc : (count (x i) : ℝ) / n ≤ ((i.val : ℝ) + 1) / n := by
    apply div_le_div_of_nonneg_right _ hn.le
    exact (Nat.cast_le.mpr hi).trans (by linarith)
  apply abs_le.mpr
  refine ⟨?_, by linarith⟩
  by_contra! h
  obtain ⟨t, hxt, ht⟩ := exists_between (show x i < min 1 (((i.val : ℝ) + 1) / n - D) from
    lt_min (hx i).2 (by linarith))
  have ht1 := (lt_min_iff.mp ht).1
  have htD := (lt_min_iff.mp ht).2
  have h1 := (abs_le.mp (hD t ⟨(hx i).1.trans hxt.le, ht1.le⟩)).2
  change (count t : ℝ) / n - t ≤ D at h1
  have hcard : i.val + 1 ≤ count t := (hr t).mpr hxt
  have hle : ((i.val : ℝ) + 1) / n ≤ (count t : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard) hn.le
  linarith

private def partnerIndex (n j : ℕ) : ℕ :=
  if j < n / 2 then j + n / 2 else if j < 2 * (n / 2) then j - n / 2 else j

/-- Swap the two blocks of length ⌊n/2⌋ and fix any remaining rank. -/
def halfRank (n : ℕ) : Equiv.Perm (Fin n) :=
  let f (i : Fin n) : Fin n := ⟨partnerIndex n i.val, by
    have := i.isLt
    unfold partnerIndex
    split_ifs <;> omega⟩
  have hf : Function.Involutive f := by
    intro i
    apply Fin.ext
    change partnerIndex n (partnerIndex n i.val) = i.val
    unfold partnerIndex
    split_ifs <;> omega
  hf.toPerm f

theorem halfRank_involutive (n : ℕ) : Function.Involutive (halfRank n) :=
  (halfRank n).left_inv

theorem halfRank_val {n : ℕ} (i : Fin n) :
    (halfRank n i).val = if i.val < n / 2 then i.val + n / 2
      else if i.val < 2 * (n / 2) then i.val - n / 2 else i.val := rfl

/-- Enumerate labels by phase, using their original enumeration to break ties. -/
def sortedLabels {α : Type*} {n : ℕ} (e : Fin n ≃ α) (x : α → ℝ) : Fin n ≃ α :=
  (Tuple.sort (x ∘ e)).trans e

theorem monotone_sortedLabels {α : Type*} {n : ℕ} (e : Fin n ≃ α) (x : α → ℝ) :
    Monotone (x ∘ sortedLabels e x) := Tuple.monotone_sort (x ∘ e)

/-- Unit complex phase of a point expressed in turns. -/
def turnPhase (x : ℝ) : ℂ := OrdinateLagPhase.phase (2 * Real.pi) x

theorem turnPhase_add_half (x : ℝ) : turnPhase (x + 1 / 2) = -turnPhase x := by
  unfold turnPhase OrdinateLagPhase.phase
  rw [mul_add, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Complex.ofReal_add, mul_add,
    Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, mul_neg, mul_one]

private theorem chord_le (a b : ℝ) :
    ‖turnPhase b + turnPhase a‖ ≤ 2 * Real.pi * |b - a - 1 / 2| := by
  have h := OrdinateLagPhase.phase_norm_sub_le (2 * Real.pi) b (a + 1 / 2)
  change ‖turnPhase b - turnPhase (a + 1 / 2)‖ ≤ _ at h
  simpa only [turnPhase_add_half, sub_neg_eq_add, ← sub_sub,
    abs_of_pos (show 0 < 2 * Real.pi by positivity)] using h

/-- Paired ranks differ by half a turn up to the two order-statistic errors
and the parity correction. -/
theorem paired_turn_error_le {n : ℕ} {x : Fin n → ℝ} {D : ℝ}
    (hr : ∀ i, |x i - ((i.val : ℝ) + 1) / n| ≤ D)
    (i j : Fin n) (hij : j.val = i.val + n / 2) :
    |x j - x i - 1 / 2| ≤ 2 * D + 1 / (2 * n) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hn0 : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
  have hn1 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have hfrac : |((n / 2 : ℕ) : ℝ) / n - 1 / 2| ≤ 1 / (2 * n) := by
    apply abs_le.mpr
    constructor <;> field_simp [hn.ne'] <;> linarith
  have hd : ((j.val : ℝ) + 1) / n =
      ((i.val : ℝ) + 1) / n + ((n / 2 : ℕ) : ℝ) / n := by rw [hij, Nat.cast_add]; ring
  have hi := abs_le.mp (hr i)
  have hj := abs_le.mp (hr j)
  rw [hd] at hj
  have hf := abs_le.mp hfrac
  apply abs_le.mpr
  constructor <;> linarith [hi.1, hi.2, hj.1, hj.2, hf.1, hf.2]

/-- Total chord error. At most one fixed occurrence costs two. -/
theorem sorted_chord_sum_le {n : ℕ} {x : Fin n → ℝ} (hm : Monotone x)
    (hx : ∀ i, x i ∈ Set.Ico (0 : ℝ) 1) {D : ℝ} (hD : StarBound x D) (hn : 0 < n) :
    (∑ i, ‖turnPhase (x (halfRank n i)) + turnPhase (x i)‖) ≤
      n * (4 * Real.pi * D) + Real.pi + 2 := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 ⟨le_rfl, zero_le_one⟩)
  let last : Fin n := ⟨n - 1, by omega⟩
  let B := 4 * Real.pi * D + Real.pi / n
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp (i j : Fin n) (hij : j.val = i.val + n / 2) :
      ‖turnPhase (x j) + turnPhase (x i)‖ ≤ B := by
    apply (chord_le _ _).trans
    calc
      _ ≤ 2 * Real.pi * (2 * D + 1 / (2 * n)) :=
        mul_le_mul_of_nonneg_left (paired_turn_error_le (orderStatistic_le hm hx hD) i j hij)
          (by positivity)
      _ = B := by dsimp [B]; ring
  have hpt (i : Fin n) : ‖turnPhase (x (halfRank n i)) + turnPhase (x i)‖ ≤
      B + (if i = last then 2 else 0) := by
    have hnon : (0 : ℝ) ≤ (if i = last then 2 else 0) := by split_ifs <;> norm_num
    by_cases hlo : i.val < n / 2
    · exact (hp i _ (by simp [halfRank_val, hlo])).trans (le_add_of_nonneg_right hnon)
    by_cases hhi : i.val < 2 * (n / 2)
    · rw [add_comm (turnPhase _)]
      apply (hp (halfRank n i) i ?_).trans (le_add_of_nonneg_right hnon)
      rw [halfRank_val, if_neg hlo, if_pos hhi]
      omega
    · have il : i = last := Fin.ext (by dsimp [last]; have := i.isLt; omega)
      rw [if_pos il]
      have h := norm_add_le (turnPhase (x (halfRank n i))) (turnPhase (x i))
      simp only [turnPhase, OrdinateLagPhase.norm_phase] at h
      exact h.trans (by linarith only [hB])
  calc
    _ ≤ ∑ i : Fin n, (B + if i = last then 2 else 0) := Finset.sum_le_sum fun i _ => hpt i
    _ = (n : ℝ) * B + 2 := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
    _ = _ := by dsimp [B]; field_simp [hn'.ne'] <;> ring

/-- The empirical mean antipodal chord error, in the occurrence-count normalization. -/
theorem sorted_chord_mean_le {n : ℕ} {x : Fin n → ℝ} (hm : Monotone x)
    (hx : ∀ i, x i ∈ Set.Ico (0 : ℝ) 1) {D : ℝ} (hD : StarBound x D) (hn : 0 < n) :
    (∑ i, ‖turnPhase (x (halfRank n i)) + turnPhase (x i)‖) / n ≤
      4 * Real.pi * D + (Real.pi + 2) / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ hn').mpr
  exact (sorted_chord_sum_le hm hx hD hn).trans_eq (by field_simp [hn'.ne']; ring)

end RiemannResearch.Analysis.SortedPhaseMatching
