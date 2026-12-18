import RiemannResearch.Analysis.FMZBalancedBands
import RiemannResearch.Analysis.PrimeSpectrumHeight
import RiemannResearch.Analysis.PrimeWordTowerMoments
import RiemannResearch.Analysis.FMZPrimeRHComparison
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual masked FMZ prefixes, height bands and the signed lag-two test

Source: FMZ · Haar · Primes, journal articles equal-heights and fmz-20261218-15.
Ford–Meng–Zaharescu, Lemma 1 (https://arxiv.org/pdf/1511.06814), supplies
the strategy. The analytic estimate used here is the internal spectral_bound.
-/

noncomputable section
open Zeta23 Finset MeasureTheory
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.FMZBands
open PrimeWordSampling ActualZeroOrdinate

open Classical in
def mask (n : ℕ) : ℝ := if ∃ m k : ℕ, 1 < k ∧ m ^ k = n then 0 else 1
def reading (T : ℝ) (n : ℕ) := mask n * spectralScore T n

theorem mask_bit {n : ℕ} (hn : 1 < n) : mask n * score n = primeBit n := by
  by_cases h : n.Prime
  · have hm : ¬ ∃ m k : ℕ, 1 < k ∧ m ^ k = n := by
      rintro ⟨m,k,hk,rfl⟩
      have hm := (Nat.dvd_prime h).mp (dvd_pow_self m (by omega : k ≠ 0))
      rcases hm with h1|he
      · simp [h1] at hn
      · have hm1 : 1 < m := by omega
        have hx := pow_lt_pow_right₀ hm1 hk
        rw [pow_one] at hx
        exact hx.ne he
    have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
    simp [mask, hm, score, ArithmeticFunction.vonMangoldt_apply_prime h, primeBit, h, hl.ne']
  · rw [primeBit, if_neg h]
    by_cases hx : (Λ n : ℝ) = 0
    · simp [score, hx]
    obtain ⟨p,k,hp,hk,he⟩ :=
      (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hx)
    have hk1 : k ≠ 1 := by
      intro e
      rw [e, pow_one] at he
      exact h (he ▸ hp)
    simp [mask, show ∃ m k : ℕ, 1 < k ∧ m ^ k = n from ⟨p,k,by omega,he⟩]

theorem reading_bound (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X H : ℝ, (H = 0 ∨ 1 < H) → H ≤ X ^ 2 → 1 ≤ X →
    ∀ n : ℕ, 1 < n → (n : ℝ) ≤ X →
    |H * reading H n - H * primeBit n| ≤ C * X * Real.log X := by
  obtain ⟨C,hC,h⟩ := spectral_bound
  refine ⟨C,hC,?_⟩
  intro X H hH ht hX n hn hnX
  have hx := Real.log_nonneg hX
  have hx0 : 0 < X := by linarith
  rcases hH with rfl|hH
  · simp only [zero_mul, sub_self, abs_zero]
    positivity
  have hb := h X H hH ht (fun ρ hρ => RH_implies_on_line rh (mem_cutoff.mp hρ).1) n hn hnX
  rw [reading, ← mask_bit hn, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
    abs_of_pos (show 0 < H by linarith)]
  unfold mask
  split
  · simp only [abs_zero, zero_mul, mul_zero]
    positivity
  · rw [abs_one, one_mul, mul_comm]
    exact hb

def bandRead (H : ℕ → ℝ) (D : ℝ) (i n : ℕ) : ℝ :=
  (H (i+1) * reading (H (i+1)) n - H i * reading (H i) n) / D

theorem band_error (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X a D : ℝ, 1 ≤ X → (a = 0 ∨ 1 < a) → 1 < D →
    a + D ≤ X ^ 2 → ∀ n : ℕ, 1 < n → (n : ℝ) ≤ X →
    |((a+D) * reading (a+D) n - a * reading a n) / D - primeBit n| ≤
      2 * C * X * Real.log X / D := by
  obtain ⟨C,hC,h⟩ := reading_bound rh
  refine ⟨C,hC,?_⟩
  intro X a D hX ha hd ht n hn hnX
  have h0 : 0 < D := by linarith
  have hb : 1 < a+D := by rcases ha with rfl|ha <;> linarith
  have hu := h X (a+D) (.inr hb) ht hX n hn hnX
  have hl := h X a ha (by linarith) hX n hn hnX
  rw [show ∀ u v : ℝ, u / D - v = (u - v * D) / D by intro u v; field_simp, abs_div, abs_of_pos h0]
  apply div_le_div_of_nonneg_right _ h0.le
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hu).1,(abs_le.mp hl).2],
    by linarith [(abs_le.mp hu).2,(abs_le.mp hl).1]⟩

theorem band_center (K : ℕ) (D : ℝ) (n : ℕ) :
    ∑ j : Fin K, ((K : ℝ)⁻¹ * bandRead (fun i => i * D) D j n) = reading (K * D) n := by
  by_cases hk : K = 0
  · subst K
    simp [reading, spectralScore]
  by_cases hd : D = 0
  · simp [hd, reading, spectralScore, bandRead]
  let f (i : ℕ) := (i : ℝ) * D * reading (i * D) n
  change ∑ j : Fin K, (K : ℝ)⁻¹ * ((f (j.val+1) - f j.val) / D) = _
  rw [← Finset.mul_sum, ← Finset.sum_div, Fin.sum_univ_eq_sum_range
    (fun j => f (j+1) - f j), Finset.sum_range_sub]
  simp only [f, Nat.cast_zero, zero_mul, sub_zero]
  have hk' : (K : ℝ) ≠ 0 := by exact_mod_cast hk
  field_simp

theorem wave_center (K : ℕ) (D : ℝ) (s : Finset ℕ) (x : AddCircle (1 : ℝ)) :
    center (fun _ : Fin K => (K : ℝ)⁻¹)
      (fun j => wave s (bandRead (fun i => i * D) D j) x) =
        wave s (reading (K * D)) x := by
  unfold center wave
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [← Finset.sum_mul, ← band_center K D n]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]

/-- The total variation estimate specialized to actual zero sums.
The endpoints, frequencies, and every selected pairing are simultaneous. -/
theorem actual_arcs (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X D : ℝ) (K : ℕ), 1 ≤ X → 1 < D → 0 < K →
    K * D ≤ X ^ 2 → ∀ s : Finset ℕ, (∀ n ∈ s, 1 < n ∧ (n : ℝ) ≤ X) →
    ∀ w : AddCircle (1 : ℝ) → Fin K → Fin K → ℝ,
    (∀ x, Balanced (fun _ : Fin K => (K : ℝ)⁻¹) (w x)) →
    ∀ F : AddCircle (1 : ℝ) → ℝ, Integrable F AddCircle.haarAddCircle →
    (∀ x, |F x| ≤ |cross (w x) (fun j => wave s (bandRead (fun i => i * D) D j) x)
      - ‖wave s primeBit x‖ ^ 2|) →
    ∀ r : ℝ, 0 < r →
    |∫ x, F x ∂AddCircle.haarAddCircle| ≤
      s.card * (2 * C * X * Real.log X / D) ^ 2 +
      r * (s.card * (C * X * Real.log X / (K * D)) ^ 2) +
      (1/r) * ∑ n ∈ s, primeBit n ^ 2 := by
  obtain ⟨C,hC,h⟩ := reading_bound rh
  refine ⟨C,hC,?_⟩
  intro X D K hx hd hk ht s hs w hw F hi hf r hr
  have hd0 : 0 < D := by linarith
  have hd1 : ∀ i : ℕ, 0 < i → 1 < (i : ℝ) * D := by
    intro i hi
    exact hd.trans_le (le_mul_of_one_le_left hd0.le (by exact_mod_cast hi))
  have hk' : 0 < (K : ℝ) * D := by positivity
  refine (arc_bound s _ w hw _ primeBit _ (wave_center K D s) F hi hf hr).trans ?_
  apply add_le_add_left
  apply add_le_add
  · let V := s.card * (2 * C * X * Real.log X / D) ^ 2
    have eq : (∑ _j : Fin K, (K : ℝ)⁻¹ * V) = V := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    refine le_trans ?_ eq.le
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold V
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro n hn
    obtain ⟨hn1,hnX⟩ := hs n hn
    have he (i : ℕ) (hi : i ≤ K) :=
      h X (i * D) (by by_cases hh : i = 0
                      · exact Or.inl (by simp [hh])
                      · exact Or.inr (hd1 i (Nat.pos_of_ne_zero hh)))
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hd0.le).trans ht) hx n hn1 hnX
    have hu := he (j.val+1) j.isLt
    have hl := he j.val j.isLt.le
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold bandRead
    rw [show ∀ u v : ℝ, u / D - v = (u - v * D) / D by intro u v; field_simp,
      abs_div, abs_of_pos hd0]
    apply div_le_div_of_nonneg_right _ hd0.le
    push_cast at hu ⊢
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hu).1,(abs_le.mp hl).2],
      by linarith [(abs_le.mp hu).2,(abs_le.mp hl).1]⟩
  · apply mul_le_mul_of_nonneg_left _ hr.le
    rw [show (s.card : ℝ) * (C * X * Real.log X / (K * D)) ^ 2 =
      ∑ _n ∈ s, (C * X * Real.log X / (K * D)) ^ 2 by simp]
    apply sum_le_sum
    intro n hn
    have hu := h X (K*D) (.inr (hd1 K hk)) ht hx n (hs n hn).1 (hs n hn).2
    rw [← mul_sub, abs_mul, abs_of_pos hk'] at hu
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [le_div_iff₀ hk', mul_comm]
    exact hu

end RiemannResearch.Analysis.FMZBands
