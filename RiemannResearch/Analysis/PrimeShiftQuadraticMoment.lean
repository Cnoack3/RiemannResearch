import RiemannResearch.Analysis.PrimeShiftMellin
import RiemannResearch.Analysis.PrimeShiftRank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A quadratic Mellin order with a strict margin

Source: user-provided inverse Mellin and Fourier rigidity question.
The separation uses all integer sites from three on, including the
integers that are absent from the prime shift.
-/
noncomputable section
open Finset
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

def site (Y n : ℕ) := weight n * ratio n ^ (Y ^ 2)

def majorant (Y n : ℕ) := if 3 ≤ n then site Y n else 0

theorem site_nonneg (Y n : ℕ) : 0 ≤ site Y n := by
  unfold site weight ratio
  positivity

theorem site_pos (Y : ℕ) {n : ℕ} (hn : 0 < n) : 0 < site Y n := by
  unfold site weight ratio
  positivity

theorem lower_site {n : ℕ} (h : Twin n) : 3 ≤ n := by
  have he : n ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime (2 + 2)) h.2
  have := h.1.two_le
  omega

theorem amplification {Y : ℕ} (hy : 0 < Y) :
    (2 : ℝ) ≤ (1 + 1 / (Y : ℝ) ^ 2) ^ (Y ^ 2) := by
  have he (t : ℝ) (ht : 0 ≤ t) (m : ℕ) : 1 + (m : ℝ) * t ≤ (1 + t) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
      nlinarith only [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sq_nonneg t)]
  refine le_trans ?_ (he (1 / (Y : ℝ) ^ 2) (by positivity) (Y ^ 2))
  rw [Nat.cast_pow]
  field_simp
  norm_num

theorem ratio_step {n Y : ℕ} (hu : n + 3 ≤ Y) :
    ratio n * (1 + 1 / (Y : ℝ) ^ 2) ^ 2 ≤ ratio (n + 1) := by
  have hy : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hx : (n : ℝ) + 3 ≤ Y := by exact_mod_cast hu
  have h1 : (n : ℝ) * (n + 3) + 1 ≤ (Y : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : (n : ℝ) * (n + 3) * (2 * (Y : ℝ) ^ 2 + 1) ≤ 2 * (Y : ℝ) ^ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ 2 * (Y : ℝ) ^ 2 + 1), sq_nonneg (Y : ℝ)]
  unfold ratio
  push_cast
  field_simp
  linarith only [h2]

theorem weight_step {n : ℕ} (hn : 3 ≤ n) : 3 * weight n ≤ 5 * weight (n + 1) := by
  have h : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  unfold weight
  push_cast
  field_simp
  nlinarith

theorem site_step {n Y : ℕ} (hn : 3 ≤ n) (hu : n + 3 ≤ Y) :
    12 * site Y n ≤ 5 * site Y (n + 1) := by
  have hy : 0 < Y := by omega
  have hr : 0 ≤ ratio n := by unfold ratio; positivity
  have hm : 4 * ratio n ^ (Y ^ 2) ≤ ratio (n + 1) ^ (Y ^ 2) := by
    have ha := pow_le_pow_left₀ (by positivity) (ratio_step hu) (Y ^ 2)
    rw [mul_pow,← pow_mul,Nat.mul_comm 2 (Y ^ 2),pow_mul] at ha
    have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (amplification hy) 2
    rw [show (2:ℝ)^2 = 4 by norm_num] at h4
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ha
  unfold site
  have hb := mul_le_mul (weight_step hn) hm (by positivity)
    (by unfold weight; positivity)
  linarith only [hb]

theorem majorant_step {n Y : ℕ} (hu : n + 3 ≤ Y) :
    12 * majorant Y n ≤ 5 * majorant Y (n + 1) := by
  by_cases hn : 3 ≤ n
  · rw [majorant,majorant,if_pos hn,if_pos (by omega : 3 ≤ n + 1)]
    exact site_step hn hu
  · have he : 0 ≤ majorant Y (n + 1) := by
      unfold majorant
      split
      · apply site_nonneg
      · exact le_rfl
    rw [majorant,if_neg hn]
    linarith

theorem past_bound {m Y : ℕ} (hu : m + 2 ≤ Y) :
    7 * (∑ n ∈ range m, majorant Y n) ≤ 5 * majorant Y m := by
  induction m with
  | zero => simp [majorant]
  | succ m ih =>
    rw [sum_range_succ]
    linarith only [ih (by omega),majorant_step (n := m) (Y := Y) (by omega)]

theorem no_new_upper {N Y : ℕ} (hn : 2 ≤ N) (hu : N + 3 ≤ Y)
    (h : ∀ p ∈ starts Y, p ≤ N) :
    7 * moment Y (Y ^ 2) ≤ 5 * site Y (N + 1) := by
  have hsub : starts Y ⊆ range (N + 1) :=
    fun p hp => mem_range.mpr (Nat.lt_succ_of_le (h p hp))
  have he : moment Y (Y ^ 2) = ∑ p ∈ starts Y, majorant Y p := by
    refine sum_congr rfl fun p hp => ?_
    rw [majorant,if_pos (lower_site ((mem_starts _ _).mp hp).1)]
    rfl
  have hm : ∀ i, 0 ≤ majorant Y i := by
    intro i
    unfold majorant
    split
    · apply site_nonneg
    · exact le_rfl
  have hb := past_bound (m := N + 1) (Y := Y) (by omega)
  rw [show majorant Y (N + 1) = site Y (N + 1) from if_pos (by omega)] at hb
  rw [he]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => hm i)) (by norm_num : (0 : ℝ) ≤ 7)).trans hb

theorem site_mono {n p Y : ℕ} (hn : 3 ≤ n) (hp : n ≤ p) (hu : p + 2 ≤ Y) :
    site Y n ≤ site Y p := by
  induction p, hp using Nat.le_induction with
  | base => exact le_rfl
  | succ p hp ih =>
    linarith only [ih (by omega),site_nonneg Y p,site_step (n := p) (Y := Y)
      (by omega) (by omega)]

theorem new_lower {N p Y : ℕ} (hn : 2 ≤ N) (hp : N < p) (ht : Twin p)
    (hu : p + 2 ≤ Y) : site Y (N + 1) ≤ moment Y (Y ^ 2) := by
  have he := site_mono (n := N + 1) (p := p) (by omega) hp hu
  exact he.trans (single_le_sum (f := site Y) (fun n _ => site_nonneg Y n)
    ((mem_starts _ _).mpr ⟨ht,hu⟩))

theorem quadratic_iff {N Y : ℕ} (hn : 2 ≤ N) (hu : N + 3 ≤ Y) :
    (3 / 4 * site Y (N + 1) < moment Y (Y ^ 2)) ↔ ∃ p > N, Twin p ∧ p + 2 ≤ Y := by
  have he := site_pos Y (show 0 < N + 1 by omega)
  constructor
  · intro hc
    by_contra ha
    have hb : ∀ p ∈ starts Y, p ≤ N := by
      intro p hp
      obtain ⟨ht,hp'⟩ := (mem_starts _ _).mp hp
      exact le_of_not_gt fun h => ha ⟨p,h,ht,hp'⟩
    linarith [no_new_upper hn hu hb]
  · rintro ⟨p,hp,ht,hp'⟩
    linarith [new_lower hn hp ht hp']

end RiemannResearch.Analysis.PrimeShift.Reversible
