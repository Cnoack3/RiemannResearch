import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cell occupancies and joint void probabilities

Source: the user-provided DPP Atlas, “Quantitative finite grid proof”.
Counts include every occurrence label, including coincident labels.
The powerset expansion is exact. The cell error retains its thinning
parameter, which is useful when different cells have different test values.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.Probability.JointVoidGrid

def emptyCell (n : ℕ) : ℝ := if n = 0 then 1 else 0

def occupiedFactor (q : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else q

def hiddenCount (n : ℕ) : ℝ := (n : ℝ) - 1 + emptyCell n

theorem hiddenCount_nonneg (n : ℕ) : 0 ≤ hiddenCount n := by
  cases n with
  | zero => simp [hiddenCount, emptyCell]
  | succ n => simp [hiddenCount, emptyCell]

private theorem geom_loss (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    1 - q ^ k ≤ (k : ℝ) * (1 - q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hq.1 hq.2 : q ^ k ≤ 1))
      (sub_nonneg.mpr hq.2)
    rw [pow_succ, Nat.cast_succ]
    nlinarith

theorem cell_loss (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ occupiedFactor q n - q ^ n ∧
    occupiedFactor q n - q ^ n ≤ q * (1 - q) * hiddenCount n := by
  cases n with
  | zero => simp [occupiedFactor, hiddenCount, emptyCell]
  | succ k =>
    have he := mul_le_mul_of_nonneg_left (geom_loss q hq k) hq.1
    have hp := mul_nonneg hq.1 (sub_nonneg.mpr (pow_le_one₀ hq.1 hq.2 : q ^ k ≤ 1))
    simp only [occupiedFactor, hiddenCount, emptyCell, Nat.succ_ne_zero, if_false,
      Nat.cast_succ, pow_succ]
    constructor <;> nlinarith

theorem cell_thinning_le_quarter (q : ℝ) : q * (1 - q) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (q - 1/2)]

variable {ι : Type*}

def jointEmpty (s : Finset ι) (n : ι → ℕ) : ℝ := ∏ i ∈ s, emptyCell (n i)

def weight [DecidableEq ι] (s a : Finset ι) (q : ι → ℝ) : ℝ :=
  (∏ i ∈ a, (1 - q i)) * ∏ i ∈ s \ a, q i

open scoped Classical in
theorem jointEmpty_eq_indicator (s : Finset ι) (n : ι → ℕ) :
    jointEmpty s n = if ∀ i ∈ s, n i = 0 then 1 else 0 := by
  classical
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => by simp [emptyCell, h i hi]
  · obtain ⟨i, hi, hn⟩ : ∃ i ∈ s, n i ≠ 0 := by simpa using h
    rw [jointEmpty]
    exact Finset.prod_eq_zero hi (by simp [emptyCell, hn])

theorem weight_nonneg [DecidableEq ι] (s a : Finset ι) (q : ι → ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ weight s a q :=
  mul_nonneg (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hq i).2)
    (Finset.prod_nonneg fun i _ => (hq i).1)

theorem weights_sum [DecidableEq ι] (s : Finset ι) (q : ι → ℝ) :
    ∑ a ∈ s.powerset, weight s a q = 1 := by
  unfold weight
  rw [← Finset.prod_add]
  simp

/-- The exact Bernstein expansion, including the empty subfamily. -/
theorem occupancy_expansion [DecidableEq ι] (s : Finset ι) (q : ι → ℝ) (n : ι → ℕ) :
    (∏ i ∈ s, occupiedFactor (q i) (n i)) =
      ∑ a ∈ s.powerset, weight s a q * jointEmpty a n := by
  have h (i : ι) : occupiedFactor (q i) (n i) = (1 - q i) * emptyCell (n i) + q i := by
    by_cases hi : n i = 0 <;> simp [occupiedFactor, emptyCell, hi]
  simp_rw [h]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib]
  unfold weight jointEmpty
  ring

theorem product_mem_unitInterval (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) : (∏ i ∈ s, f i) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact ⟨mul_nonneg (hf i).1 ih.1, (mul_le_mul_of_nonneg_right (hf i).2 ih.1).trans
      (by simpa using ih.2)⟩

/-- One-sided loss under a product of factors in the unit interval. -/
theorem ordered_product_loss (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1)
    (hfg : ∀ i, f i ≤ g i) :
    0 ≤ (∏ i ∈ s, g i) - ∏ i ∈ s, f i ∧
    (∏ i ∈ s, g i) - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (g i - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hprod := product_mem_unitInterval s g hg
    have hcell := sub_nonneg.mpr (hfg i)
    have h₁ := mul_nonneg hcell hprod.1
    have h₂ := mul_nonneg (hf i).1 ih.1
    have h₃ := mul_nonneg hcell (sub_nonneg.mpr hprod.2)
    have h₄ := mul_nonneg (sub_nonneg.mpr (hf i).2) ih.1
    constructor <;> nlinarith [ih.2]

theorem grid_loss (s : Finset ι) (q : ι → ℝ) (n : ι → ℕ)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (∏ i ∈ s, occupiedFactor (q i) (n i)) - ∏ i ∈ s, q i ^ n i ∧
    (∏ i ∈ s, occupiedFactor (q i) (n i)) - ∏ i ∈ s, q i ^ n i ≤
      ∑ i ∈ s, q i * (1 - q i) * hiddenCount (n i) := by
  have hf (i : ι) : q i ^ n i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (hq i).1 _, pow_le_one₀ (hq i).1 (hq i).2⟩
  have hg (i : ι) : occupiedFactor (q i) (n i) ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : n i = 0
    · simp [occupiedFactor, h]
    · simpa [occupiedFactor, h] using hq i
  have h := ordered_product_loss s _ _ hf hg (fun i => sub_nonneg.mp (cell_loss _ (hq i) _).1)
  exact ⟨h.1, h.2.trans (Finset.sum_le_sum fun i _ => (cell_loss _ (hq i) _).2)⟩

end RiemannResearch.Probability.JointVoidGrid
