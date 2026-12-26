import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier sampling at the first kernel character

Source: user-provided argument, *Twin primes and the infinite CRT*, p. 2.
The off-zero part is retained with its sign. The row formula also holds
for an arbitrary real weighting of any finite set of indices.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace RiemannResearch.TwinCRT

def wave (t : ℝ) : ℂ := Complex.exp (t * (2 * Real.pi * Complex.I))

theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp only [wave, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem wave_pow (x : ℝ) (n : ℕ) : wave x ^ n = wave (n * x) := by
  simp only [wave, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

theorem wave_conj (x : ℝ) : conj (wave x) = wave (-x) := by
  simp only [wave, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

theorem wave_re (x : ℝ) : (wave x).re = Real.cos (x * (2 * Real.pi)) := by
  rw [wave, ← mul_assoc, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem wave_int (n : ℤ) : wave n = 1 := by
  rw [wave, Complex.exp_eq_one_iff]
  refine ⟨n, ?_⟩
  push_cast
  ring

/-- Basic complete character sum, with signed integer difference. -/
theorem complete_sum {q : ℕ} (hq : 0 < q) (d : ℤ) :
    ∑ a ∈ range q, wave (d * ((a : ℝ) / q)) =
      if (q : ℤ) ∣ d then (q : ℂ) else 0 := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have H (a : ℕ) : wave (d * ((a : ℝ) / q)) = wave (d / (q : ℝ)) ^ a := by
    rw [wave_pow]
    congr 1
    ring
  simp_rw [H]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hq', wave_int]
    simp
  · have hz : wave (d / (q : ℝ)) ≠ 1 := by
      intro hz
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz
      have hp : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        have := Real.pi_pos
        exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr this.ne'))
          Complex.I_ne_zero
      have he : ((d / (q : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ hp
        rw [hk]
      have hr : (d : ℝ) / q = (k : ℝ) := Complex.ofReal_injective (by simpa using he)
      exact hd ⟨k, by exact_mod_cast ((div_eq_iff hq').mp hr).trans (mul_comm _ _)⟩
    have hpow : wave (d / (q : ℝ)) ^ q = 1 := by
      rw [wave_pow, mul_div_cancel₀ _ hq', wave_int]
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hz)
    rw [geom_sum_mul, hpow, sub_self]

def freq (K q a : ℕ) : ℝ := a / (q : ℝ) + 1 / ((K : ℝ) * q)

/-- The q extensions leave exactly one phase on every multiple of q. -/
theorem row_sum (K : ℕ) {q : ℕ} (hq : 0 < q) (d : ℤ) :
    ∑ a ∈ range q, wave (d * freq K q a) =
      if (q : ℤ) ∣ d then (q : ℂ) * wave (d / ((K : ℝ) * q)) else 0 := by
  simp_rw [freq, mul_add, wave_add, ← sum_mul, complete_sum hq]
  split <;> simp [div_eq_mul_inv]

def transform (P : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ P, (w n : ℂ) * wave (n * t)

def signedPower (P : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : ℝ :=
  ‖transform P w t‖ ^ 2 * Real.cos (4 * Real.pi * t)

private lemma scalar_re (x : ℝ) (z : ℂ) : ((x : ℂ) * z).re = x * z.re := by
  simp [Complex.mul_re]

theorem power_expansion (P : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) :
    signedPower P w t =
    (∑ p ∈ P, ∑ r ∈ P, ((w p : ℂ) * w r) * wave (((r : ℤ) - p - 2 : ℤ) * t)).re := by
  have he : (∑ p ∈ P, ∑ r ∈ P, ((w p : ℂ) * w r) * wave (((r : ℤ) - p - 2 : ℤ) * t)) =
      conj (transform P w t) * transform P w t * wave (-2 * t) := by
    unfold transform
    rw [map_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [map_mul, Complex.conj_ofReal, wave_conj]
    have ha : (((r : ℤ) - p - 2 : ℤ) : ℝ) * t = -(p * t) + r * t + -2 * t := by
      push_cast
      ring
    rw [ha, wave_add, wave_add]
    ring
  rw [he, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    scalar_re, wave_re, show -2 * t * (2 * Real.pi) = -(4 * Real.pi * t) by ring,
    Real.cos_neg]
  rfl

def starts (P : Finset ℕ) := P.filter (fun p => p + 2 ∈ P)

def mass (P : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ starts P, w p * w (p + 2)

def other (K q : ℕ) (d : ℤ) : ℝ :=
  if d ≠ 0 ∧ (q : ℤ) ∣ d then (wave (d / ((K : ℝ) * q))).re else 0

def tailRow (K q : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, ∑ r ∈ P, w p * w r * other K q ((r : ℤ) - p - 2)

theorem split_row (K : ℕ) {q : ℕ} (hq : 0 < q) (P : Finset ℕ) (w : ℕ → ℝ) :
    (∑ a ∈ range q, signedPower P w (freq K q a)) / q =
      mass P w + tailRow K q P w := by
  rw [mass, starts, sum_filter, tailRow, ← sum_add_distrib]
  simp_rw [power_expansion, ← Complex.re_sum]
  rw [sum_comm, Complex.re_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm, Complex.re_sum, sum_mul]
  have hzero : (if p + 2 ∈ P then w p * w (p + 2) else 0) =
      ∑ r ∈ P, if r = p + 2 then w p * w r else 0 := by simp
  rw [hzero, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← div_eq_mul_inv, ← mul_sum, row_sum K hq]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  by_cases h : r = p + 2
  · subst r
    simp [other, wave, mul_div_cancel_right₀, hq', Complex.mul_re, Complex.mul_im]
  · have hn : (r : ℤ) - p - 2 ≠ 0 := by omega
    simp only [if_neg h, zero_add, other, and_iff_right hn]
    split
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_natCast, scalar_re,
        scalar_re]
      field_simp
    · simp

def sample (K : ℕ) (Q P : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ q ∈ Q, (∑ a ∈ range q, signedPower P w (freq K q a)) / q) / Q.card

def tail (K : ℕ) (Q P : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ q ∈ Q, tailRow K q P w) / Q.card

theorem split_sample (K : ℕ) {Q : Finset ℕ} (hne : Q.Nonempty)
    (hpos : ∀ q ∈ Q, 0 < q) (P : Finset ℕ) (w : ℕ → ℝ) :
    sample K Q P w = mass P w + tail K Q P w := by
  have hn : (Q.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
  unfold sample tail
  rw [sum_congr rfl (fun q hq => split_row K (hpos q hq) P w), sum_add_distrib,
    sum_const, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn]

end RiemannResearch.TwinCRT
