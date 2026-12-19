import RiemannResearch.Analysis.FMZCubicRecovery
import RiemannResearch.Analysis.FMZArcMargin

/-!
Uniform RH transfer of the full signed gap filter. Subtracting any common
major-arc center costs nothing. See FMZArcMargin.md for the analytic inputs.
-/

set_option autoImplicit false
noncomputable section
open Finset Zeta23
namespace RiemannResearch.Analysis.FMZBands
open PrimeWordSampling

def lag (S : ℕ → ℝ) (I : Finset ℕ) (d : ℕ) :=
  ∑ n ∈ I, S n * S (n+d)

def budget (X : ℕ) (ε : ℝ) :=
  2 * (((Icc 2 X).filter Nat.Prime).card : ℝ) * ε + (X : ℝ) * ε^2

theorem sparse_lag (S : ℕ → ℝ) (I : Finset ℕ) (d X : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (hI : ∀ n ∈ I, 1 < n ∧ n + d ≤ X)
    (hS : ∀ n : ℕ, 1 < n → n ≤ X → |S n - primeBit n| ≤ ε) :
    |lag S I d - lag primeBit I d| ≤ budget X ε := by
  have h₁ : (∑ n ∈ I, primeBit n) ≤ (((Icc 2 X).filter Nat.Prime).card : ℝ) :=
    primeBit_injective_mass I (Icc 2 X) (fun n => n) (fun _ _ he => he) (fun n hn =>
      mem_Icc.mpr ⟨by have := (hI n hn).1; omega,
        (Nat.le_add_right n d).trans (hI n hn).2⟩)
  have h₂ : (∑ n ∈ I, primeBit (n + d)) ≤ (((Icc 2 X).filter Nat.Prime).card : ℝ) :=
    primeBit_injective_mass I (Icc 2 X) (fun n => n + d)
      (fun _ _ he => Nat.add_right_cancel he) (fun n hn =>
        mem_Icc.mpr ⟨by have := (hI n hn).1; omega, (hI n hn).2⟩)
  have hmass : (∑ n ∈ I, (primeBit n + primeBit (n + d))) ≤
      2 * (((Icc 2 X).filter Nat.Prime).card : ℝ) := by
    rw [Finset.sum_add_distrib]
    linarith
  have hcard : I.card ≤ X := by
    have hi : I ⊆ Ioc 0 X := by
      intro n hn
      obtain ⟨h₁, h₂⟩ := hI n hn
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    have hh := Finset.card_le_card hi
    simpa using hh
  have hcard' : (I.card : ℝ) ≤ (X : ℝ) := by exact_mod_cast hcard
  have hbit (n : ℕ) : 0 ≤ primeBit n := by unfold primeBit; split <;> norm_num
  unfold lag budget
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ I, (ε * (primeBit n + primeBit (n+d)) + ε^2) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hl,hu⟩ := hI n hn
      have h := hS n hl (by omega)
      have h' := hS (n+d) (by omega) hu
      have he : S n * S (n+d) - primeBit n * primeBit (n+d) =
          (S n - primeBit n) * primeBit (n+d) +
          primeBit n * (S (n+d) - primeBit (n+d)) +
          (S n - primeBit n) * (S (n+d) - primeBit (n+d)) := by ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hbit n), abs_of_nonneg (hbit (n+d))]
      nlinarith [mul_le_mul_of_nonneg_right h (hbit (n+d)),
        mul_le_mul_of_nonneg_left h' (hbit n), mul_le_mul h h' (abs_nonneg _) hε]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hmass hε,
        mul_le_mul_of_nonneg_right hcard' (sq_nonneg ε)]

def signedLags (D : Finset ℕ) (I : ℕ → Finset ℕ) (w : ℕ → ℝ) (S : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, w d * lag S (I d) d

/-- Includes the Atlas choice d=2j with the positive coefficient at j=1
and negative coefficients at odd j≥5. The support and signed weights may
be chosen after observing the readings. -/
theorem signed_lags_RH (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (H r : ℝ) (j : ℕ),
      1 ≤ (X : ℝ) → 1 < H → H ≤ (X : ℝ)^2 → 0 ≤ r → r ≤ 1 →
      4 * (C * X * Real.log X) ≤ r * H →
      ∀ (D : Finset ℕ) (I : ℕ → Finset ℕ) (w : ℕ → ℝ) (center : ℝ),
      (∀ d ∈ D, ∀ n ∈ I d, 1 < n ∧ n+d ≤ X) →
      |(signedLags D I w (fun n => sharpen j (reading H n)) - center) -
       (signedLags D I w primeBit - center)| ≤
        (∑ d ∈ D, |w d|) * budget X (r ^ (2 ^ j : ℕ) / 4) := by
  obtain ⟨C,hC,h⟩ := reading_bound rh
  refine ⟨C,hC,?_⟩
  intro X H r j hX hH htop hr hu hc D I w center hi
  have hp : 0 < H := by linarith
  have point (n : ℕ) (hn : 1 < n) (hb : n ≤ X) :
      |sharpen j (reading H n) - primeBit n| ≤ r ^ (2 ^ j : ℕ) / 4 := by
    have he := h X H (Or.inr hH) htop hX n hn (Nat.cast_le.mpr hb)
    rw [← mul_sub, abs_mul, abs_of_pos hp] at he
    have hx : 4 * |reading H n - primeBit n| ≤ r := by
      apply le_of_mul_le_mul_right _ hp
      linarith
    linarith [sharpen_error j n (reading H n) r hr hu hx]
  unfold signedLags
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro d hd
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (sparse_lag _ _ d X (by positivity) (hi d hd) point)
    (abs_nonneg _)

end RiemannResearch.Analysis.FMZBands
