import RiemannResearch.Analysis.FiniteFourierModulation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translated sums of squares of Fourier coefficients of a positive finite measure

The exact difference-energy expansion compares every shifted box with the
central box. The cardinal factors count translations of a finite difference
set. Source: the tensor Fejér argument in the quantitative FMZ endpoint note.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Fourier

def positiveFourierCoeff {G ι : Type*} (s : Finset ι) (mass : ι → ℝ)
    (χ : G → ι → ℂ) (k : G) : ℂ :=
  ∑ x ∈ s, (mass x : ℂ) * χ k x

/-- Fourier specialization of the exact positive-kernel difference identity.
The data can be atomic and the sample positions can repeat. -/
theorem fourier_difference_shift_le {G ι : Type*} [AddCommGroup G]
    (s : Finset ι) (mass : ι → ℝ) (χ : G → ι → ℂ)
    (hm : ∀ x ∈ s, 0 ≤ mass x)
    (h0 : ∀ x, χ 0 x = 1)
    (ha : ∀ j l x, χ (j + l) x = χ j x * χ l x)
    (hs : ∀ j l x, χ (j - l) x = χ j x * star (χ l x))
    (hn : ∀ k x, ‖χ k x‖ ≤ 1) (A : Finset G) (m : G) :
    ∑ j ∈ A, ∑ l ∈ A, ‖positiveFourierCoeff s mass χ (m + (j - l))‖ ^ 2 ≤
      ∑ j ∈ A, ∑ l ∈ A, ‖positiveFourierCoeff s mass χ (j - l)‖ ^ 2 := by
  let F := fun x j => (Real.sqrt (mass x) : ℂ) * χ j x
  have eqv (b : G) : differenceEnergy s A F (χ b) =
      ∑ j ∈ A, ∑ l ∈ A, ‖positiveFourierCoeff s mass χ (b + (j - l))‖ ^ 2 := by
    unfold differenceEnergy
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro l hl
    congr 2
    apply Finset.sum_congr rfl
    intro x hx
    have hr : (Real.sqrt (mass x) : ℂ) * (Real.sqrt (mass x) : ℂ) = (mass x : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hm x hx)
    simp only [F, star_mul, Complex.star_def, Complex.conj_ofReal, ha, hs]
    linear_combination (χ b x * χ j x * (starRingEnd ℂ) (χ l x)) * hr
  have h := differenceEnergy_modulation_le s A F (χ m) (fun x _ => hn m x)
  have hone : χ 0 = fun _ => 1 := funext h0
  rw [← hone, eqv, eqv] at h
  simpa using h

/-- A sum over a translated finite set can be enlarged in a nonnegative row. -/
theorem sum_add_le_of_mapsTo {G : Type*} [AddCommGroup G] (A B : Finset G)
    (f : G → ℝ) (hf : ∀ k, 0 ≤ f k) (b : G) (h : ∀ k ∈ A, k + b ∈ B) :
    ∑ k ∈ A, f (k + b) ≤ ∑ j ∈ B, f j := by
  classical
  calc
    _ = ∑ j ∈ A.image (· + b), f j := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ he => add_right_cancel he
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      exact h k hk) (fun j _ _ => hf j)

/-- Cardinal form of the Fejér translation bound. The central set contains
all differences of the amplifier A. Each mode in C has at least B.card
representations as such a difference. -/
theorem fourier_box_of_difference_shift {G : Type*} [AddCommGroup G]
    (f : G → ℝ) (hf : ∀ k, 0 ≤ f k) (A B C D : Finset G) (m : G)
    (hB : B ⊆ A) (hC : ∀ k ∈ C, ∀ b ∈ B, k + b ∈ A)
    (hD : ∀ j ∈ A, ∀ l ∈ A, j - l ∈ D)
    (hshift : (∑ j ∈ A, ∑ l ∈ A, f (m + (j - l))) ≤
      ∑ j ∈ A, ∑ l ∈ A, f (j - l)) :
    (B.card : ℝ) * (∑ k ∈ C, f (m + k)) ≤ (A.card : ℝ) * ∑ j ∈ D, f j := by
  classical
  calc
    _ = ∑ b ∈ B, ∑ k ∈ C, f (m + ((k + b) - b)) := by simp
    _ ≤ ∑ b ∈ B, ∑ j ∈ A, f (m + (j - b)) := by
      apply Finset.sum_le_sum
      intro b hb
      exact sum_add_le_of_mapsTo C A (fun j => f (m + (j - b))) (fun j => hf _) b
        (fun k hk => hC k hk b hb)
    _ ≤ ∑ b ∈ A, ∑ j ∈ A, f (m + (j - b)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hB (fun b _ _ => Finset.sum_nonneg (fun j _ => hf _))
    _ ≤ ∑ b ∈ A, ∑ j ∈ A, f (j - b) := by
      calc
        _ = ∑ j ∈ A, ∑ l ∈ A, f (m + (j - l)) := Finset.sum_comm
        _ ≤ ∑ j ∈ A, ∑ l ∈ A, f (j - l) := hshift
        _ = _ := Finset.sum_comm
    _ ≤ ∑ _b ∈ A, ∑ j ∈ D, f j := by
      apply Finset.sum_le_sum
      intro b hb
      simpa only [sub_eq_add_neg] using
        sum_add_le_of_mapsTo A D f hf (-b) (fun j hj => by
          simpa only [sub_eq_add_neg] using hD j hj b hb)
    _ = _ := by simp

end RiemannResearch.Fourier
