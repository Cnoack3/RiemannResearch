import RiemannResearch.Analysis.FMZBandReconstruction
import RiemannResearch.Analysis.FMZSparseLag

/-!
Polynomial recovery for the masked FMZ reading. The analytic input is reading_bound
(Ford–Meng–Zaharescu, arXiv:1511.06814, Lemma 1 in the background).
The cubic is the endpoint Hermite interpolant. No independence is required.
-/
set_option autoImplicit false
noncomputable section
open Finset Zeta23
namespace RiemannResearch.Analysis.FMZBands
open PrimeWordSampling

def sharpen : ℕ → ℝ → ℝ
  | 0, x => x
  | j+1, x => (sharpen j x)^2 * (3 - 2 * sharpen j x)

theorem cubic_signed (x : ℝ) (n : ℕ) :
    x^2 * (3 - 2*x) - primeBit n =
      (x - primeBit n)^2 * (3 - 4 * primeBit n - 2*x) := by
  unfold primeBit
  split <;> ring

theorem sharpen_error (j n : ℕ) (x r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hx : 4 * |x - primeBit n| ≤ r) :
    4 * |sharpen j x - primeBit n| ≤ r ^ (2 ^ j : ℕ) := by
  induction j with
  | zero => simpa [sharpen] using hx
  | succ j ih =>
    have ht := ih.trans (pow_le_one₀ hr hu)
    have ha := abs_le.mp (show |sharpen j x - primeBit n| ≤ 1/4 by linarith)
    have hb : |3 - 4 * primeBit n - 2 * sharpen j x| ≤ 4 := by
      unfold primeBit at ha ⊢
      by_cases hp : Nat.Prime n <;> simp [hp] at ha ⊢ <;> apply abs_le.mpr <;> constructor <;> linarith
    rw [sharpen, cubic_signed, abs_mul, abs_pow, pow_succ 2 j, pow_mul]
    have hs := pow_le_pow_left₀ (by positivity) ih 2
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg |sharpen j x - primeBit n|)]

theorem sharpen_lag_RH (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (H r : ℝ) (j : ℕ) (I : Finset ℕ),
      1 ≤ (X : ℝ) → 1 < H → H ≤ (X : ℝ)^2 → 0 ≤ r → r ≤ 1 →
      4 * (C * X * Real.log X) ≤ r * H →
      (∀ n ∈ I, 1 < n ∧ n + 2 ≤ X) →
      let δ := r ^ (2 ^ j : ℕ) / 4
      |pairMoment (fun n => sharpen j (reading H n)) I - (twinCount I : ℝ)| ≤
        2 * (((Icc 2 X).filter Nat.Prime).card : ℝ) * δ + (X : ℝ) * δ ^ 2 := by
  obtain ⟨C,hC,h⟩ := reading_bound rh
  refine ⟨C,hC,?_⟩
  intro X H r j I hX hH htop hr hu hc hi
  have hp : 0 < H := by linarith
  have point (n : ℕ) (hn : 1 < n) (hb : n ≤ X) :
      |sharpen j (reading H n) - primeBit n| ≤ r ^ (2 ^ j : ℕ) / 4 := by
    have he := h X H (Or.inr hH) htop hX n hn (Nat.cast_le.mpr hb)
    rw [← mul_sub, abs_mul, abs_of_pos hp] at he
    have hx : 4 * |reading H n - primeBit n| ≤ r := by
      apply le_of_mul_le_mul_right _ hp
      linarith
    linarith [sharpen_error j n (reading H n) r hr hu hx]
  dsimp only
  apply sparse_pairMoment_error _ I X (by positivity) hi
  intro n hn
  obtain ⟨ha,hb⟩ := hi n hn
  exact ⟨point n ha (by omega), point (n+2) (by omega) hb⟩

end RiemannResearch.Analysis.FMZBands
