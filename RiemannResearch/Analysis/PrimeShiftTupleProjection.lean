import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Reversible tuple projections on a finite ordered band

Source: user-provided reversible mask argument. We allow a subinterval of
an ordered sample, partial endpoint blocks, and equal ordinates.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

def K (s : Finset ℕ) (l : ℕ → ℕ) (i j : ℕ) : ℝ :=
  if l j = l i then (((s.filter (fun x => l x = l i)).card : ℝ))⁻¹ else 0

theorem K_nonneg (s : Finset ℕ) (l : ℕ → ℕ) (i j : ℕ) :
    0 ≤ K s l i j := by
  unfold K
  split <;> positivity

theorem K_symm (s : Finset ℕ) (l : ℕ → ℕ) (i j : ℕ) :
    K s l i j = K s l j i := by
  by_cases h : l j = l i
  · simp [K, h]
  · simp [K, h, Ne.symm h]

theorem K_row {s : Finset ℕ} (l : ℕ → ℕ) {i : ℕ} (hi : i ∈ s) :
    ∑ j ∈ s, K s l i j = 1 := by
  have hp : 0 < (s.filter (fun x => l x = l i)).card :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
  unfold K
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem K_idempotent {s : Finset ℕ} (l : ℕ → ℕ)
    {i : ℕ} (hi : i ∈ s) (j : ℕ) :
    ∑ a ∈ s, K s l i a * K s l a j = K s l i j := by
  calc
    _ = ∑ a ∈ s, K s l i a * K s l i j := by
      refine sum_congr rfl fun a _ => ?_
      by_cases h : l a = l i <;> simp [K, h]
    _ = _ := by rw [← sum_mul, K_row l hi, one_mul]

def travel (s : Finset ℕ) (W : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, W i j * |γ j - γ i|

theorem travel_le {s : Finset ℕ} {l : ℕ → ℕ} {γ cut : ℕ → ℝ}
    {B k : ℕ} {H : ℝ}
    (inside : ∀ i ∈ s, l i < B)
    (small : ∀ b < B, (s.filter (fun i => l i = b)).card ≤ k)
    (place : ∀ i ∈ s, cut (l i) ≤ γ i ∧ γ i ≤ cut (l i + 1))
    (rising : Monotone cut) (total : cut B - cut 0 ≤ H) :
    travel s (K s l) γ ≤ (k : ℝ) * H := by
  unfold travel
  calc
    _ ≤ ∑ i ∈ s, (cut (l i + 1) - cut (l i)) := by
      refine sum_le_sum fun i hi => ?_
      calc
        _ ≤ ∑ j ∈ s, K s l i j * (cut (l i + 1) - cut (l i)) := by
          refine sum_le_sum fun j hj => ?_
          by_cases h : l j = l i
          · have a := place i hi
            have b := place j hj
            rw [h] at b
            apply mul_le_mul_of_nonneg_left _ (K_nonneg s l i j)
            rw [abs_le]
            constructor <;> linarith [a.1, a.2, b.1, b.2]
          · simp [K, h]
        _ = _ := by rw [← sum_mul, K_row l hi, one_mul]
    _ = ∑ b ∈ range B, ∑ i ∈ s,
        if l i = b then (cut (b + 1) - cut b) else 0 := by
      rw [sum_comm (s := range B)]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_eq_single_of_mem (l i) (mem_range.mpr (inside i hi))]
      · simp
      · intro b _ h
        exact if_neg (Ne.symm h)
    _ ≤ ∑ b ∈ range B, (k : ℝ) * (cut (b + 1) - cut b) := by
      refine sum_le_sum fun b hb => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (small b (mem_range.mp hb)))
        (sub_nonneg.mpr (rising (Nat.le_succ b)))
    _ ≤ _ := by
      rw [← mul_sum, sum_range_sub]
      exact mul_le_mul_of_nonneg_left total (by positivity)

theorem consecutive_travel {γ : ℕ → ℝ} {s : Finset ℕ} {N k : ℕ} {H : ℝ}
    (hg : Monotone γ) (hu : ∀ i, γ i ≤ 2 * H)
    (hs : ∀ i ∈ s, i < N ∧ H ≤ γ i) (hh : 0 ≤ H) (hk : 0 < k) :
    travel s (K s (fun i => i / k)) γ ≤ (k : ℝ) * H := by
  have step (i : ℕ) : i < (i / k + 1) * k :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (i / k))
  refine travel_le (B := N) (cut := fun b => max H (γ (b * k)))
    ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact lt_of_le_of_lt (Nat.div_le_self i k) (hs i hi).1
  · intro b _
    have hsub : s.filter (fun i => i / k = b) ⊆ Ico (b * k) ((b + 1) * k) := by
      intro i hi
      have he : i / k = b := (mem_filter.mp hi).2
      subst b
      exact mem_Ico.mpr ⟨Nat.div_mul_le_self i k, step i⟩
    refine (card_le_card hsub).trans ?_
    rw [Nat.card_Ico, Nat.succ_mul]
    omega
  · intro i hi
    exact ⟨max_le (hs i hi).2 (hg (Nat.div_mul_le_self i k)),
      (hg (step i).le).trans (le_max_right _ _)⟩
  · intro a b hab
    exact max_le_max le_rfl (hg (Nat.mul_le_mul_right _ hab))
  · have ht : max H (γ (N * k)) ≤ 2 * H := max_le (by linarith) (hu _)
    linarith [le_max_left H (γ (0 * k))]

def couple (s : Finset ℕ) (W : ℕ → ℕ → ℝ) (a b : ℕ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, W i j * (a i * b j)

theorem couple_difference {s : Finset ℕ} {W : ℕ → ℕ → ℝ}
    (rows : ∀ i ∈ s, ∑ j ∈ s, W i j = 1) (a b : ℕ → ℝ) :
    couple s W a b - ∑ i ∈ s, a i * b i =
      ∑ i ∈ s, ∑ j ∈ s, W i j * (a i * (b j - b i)) := by
  rw [couple, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, rows i hi, one_mul]

def osc (γ : ℕ → ℝ) (u : ℝ) (i : ℕ) := Real.cos (γ i * u)

theorem couple_bound {s : Finset ℕ} {W : ℕ → ℕ → ℝ} (γ : ℕ → ℝ) (t u : ℝ)
    (rows : ∀ i ∈ s, ∑ j ∈ s, W i j = 1)
    (pos : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ W i j) :
    |couple s W (osc γ t) (osc γ u) - ∑ i ∈ s, osc γ t i * osc γ u i| ≤
      |u| * travel s W γ := by
  rw [couple_difference rows]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold travel
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hb : |osc γ u j - osc γ u i| ≤ |u| * |γ j - γ i| := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [← sub_mul, abs_mul, mul_comm]
  have hm := mul_le_mul (show |osc γ t i| ≤ 1 from Real.abs_cos_le_one _)
    hb (abs_nonneg _) zero_le_one
  rw [one_mul] at hm
  rw [abs_mul, abs_of_nonneg (pos i hi j hj), abs_mul]
  exact (mul_le_mul_of_nonneg_left hm (pos i hi j hj)).trans (le_of_eq (by ring))

end RiemannResearch.Analysis.PrimeShift.Reversible
