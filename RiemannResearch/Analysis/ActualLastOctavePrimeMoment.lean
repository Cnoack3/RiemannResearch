/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SparseMiddleMixedMoment
import RiemannResearch.Analysis.MiddleBlockFourier
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting

/-! # Last-octave prime cancellation for the actual detector
The signed, unweighted Montgomery–Vaughan bound retains the individual
prime gaps on arbitrary height intervals. Chebyshev gives a linear
moment with the physical weight clipped at log S.
Sources: Montgomery and Vaughan, Hilbert's inequality, 1974,
https://doi.org/10.1112/jlms/s2-8.1.73 (mean-square remainder);
Mathlib's Chebyshev estimate (prime count).
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.InghamInverse
open DirichletMeanSquare

private theorem log_gap_of_add_le {x y S d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hyS : y ≤ S) (hd : 0 ≤ d) (hxy : x + d ≤ y) :
    d / S ≤ Real.log y - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have h' : d / y ≤ 1 - x / y := by
    apply (le_sub_iff_add_le).mpr
    rw [← add_div, div_le_one hy]
    linarith
  exact (div_le_div_of_nonneg_left hd hy hyS).trans (by linarith only [h, h'])

/-- Any set of last-octave prime indices, for the true normalized inverse.
For each prime one may choose its distance to its nearest other selected prime. -/
theorem lastOctave_prime_signed_gap (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D : ℕ} (hlen : ∀ n, D < n → m n = 0) {S : ℝ} (hS : 0 < S)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ D < p ∧ S / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S)
    (gap : ℕ → ℕ) (hg : ∀ p ∈ P, 0 < gap p)
    (hsep : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → p + gap p ≤ r ∨ r + gap p ≤ p)
    (A B : ℝ) :
    |(∫ t in A..B, ‖selectedCriticalPolynomial P (detectorInverse m hm) t‖ ^ 2) -
      (B - A) * ∑ p ∈ P, 1 / (p : ℝ)| ≤ 52 * ∑ p ∈ P, 1 / (gap p : ℝ) := by
  classical
  let q := detectorInverse m hm
  let c (i : P) := tailCoefficient q (1 / 2) (i : ℕ)
  let ω (i : P) := -Real.log (i : ℕ)
  let δ (i : P) : ℝ := (gap i : ℝ) / S
  have hp (i : P) : (0 : ℝ) < (i : ℕ) := by exact_mod_cast (hP i i.property).1.pos
  have hd (i : P) : (0 : ℝ) < gap i := by exact_mod_cast hg i i.property
  have hω : Function.Injective ω := by
    intro i j he
    apply Subtype.ext
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr (hp i)) (Set.mem_Ioi.mpr (hp j))
      (neg_injective he)
  have hδ (i j : P) (hne : i ≠ j) : δ i ≤ |ω i - ω j| := by
    rcases hsep i i.property j j.property (fun h => hne (Subtype.ext h)) with h | h
    · have h₁ := log_gap_of_add_le (hp i) (hp j) (hP j j.property).2.2.2
        (hd i).le (show ((i : ℕ) : ℝ) + gap i ≤ (j : ℕ) by exact_mod_cast h)
      simpa only [ω, neg_sub_neg] using h₁.trans (le_abs_self _)
    · have h₁ := log_gap_of_add_le (hp j) (hp i) (hP i i.property).2.2.2
        (hd i).le (show ((j : ℕ) : ℝ) + gap i ≤ (i : ℕ) by exact_mod_cast h)
      simpa only [ω, neg_sub_neg, abs_sub_comm (Real.log (j : ℕ))] using h₁.trans (le_abs_self _)
  have hv := abs_integral_norm_sq_sub_le c ω δ hω (fun i => div_pos (hd i) hS) hδ A B
  have heq (t : ℝ) : polynomial c ω t = selectedCriticalPolynomial P q t := by
    simpa only [polynomial, selectedCriticalPolynomial, tailTerm, c, ω, Finset.attach_eq_univ]
      using Finset.sum_attach P (fun k => tailTerm q (1 / 2) k t)
  have hsq (i : P) : ‖c i‖ ^ 2 = 1 / ((i : ℕ) : ℝ) := by
    dsimp only [c]
    rw [tailCoefficient_norm q _ (hP i i.property).1.pos,
      show q i = -1 from detectorInverse_apply_large_prime m hm hlen
        (hP i i.property).1 (hP i i.property).2.1, norm_neg, norm_one, one_mul,
      ← Real.rpow_natCast (((i : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul (hp i).le]
    norm_num [Real.rpow_neg (hp i).le, one_div]
  simp_rw [heq, hsq] at hv
  have hdiag : (∑ i : P, 1 / ((i : ℕ) : ℝ)) = ∑ p ∈ P, 1 / (p : ℝ) :=
    Finset.sum_attach P (fun p => 1 / (p : ℝ))
  rw [hdiag] at hv
  refine hv.trans ?_
  rw [← Finset.sum_attach P (fun p => 1 / (gap p : ℝ))]
  simp only [Finset.attach_eq_univ, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  dsimp only [δ]
  have hi := (hP i i.property).2.2.1
  calc
    _ = (26 * S / ((i : ℕ) : ℝ)) / (gap i : ℝ) := by
      field_simp [(hp i).ne', (hd i).ne', hS.ne']
    _ ≤ 52 / (gap i : ℝ) := (div_le_div_iff_of_pos_right (hd i)).mpr
      ((div_le_iff₀ (hp i)).mpr (by linarith only [hi]))
    _ = _ := by ring

/-- Chebyshev makes the critical-line mean square of the entire last-octave prime
sector O(S / log S), with the original detector coefficients. -/
theorem lastOctave_prime_log_mean_square (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D : ℕ} (hlen : ∀ n, D < n → m n = 0) {S : ℝ} (hS : 1 < S)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ D < p ∧ S / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S) :
    Real.log S * (∫ t in 2*S/3..3*S, ‖selectedCriticalPolynomial P (detectorInverse m hm) t‖ ^ 2)
      ≤ 57 * (2 * Real.log 4 + 2) * S := by
  have hs : 0 < S := zero_lt_one.trans hS
  have hL := Real.log_pos hS
  have h := (abs_le.mp (lastOctave_prime_signed_gap m hm hlen hs P hP (fun _ => 1)
    (by simp) (fun p _ r _ hne => by omega) (2*S/3) (3*S))).2
  simp only [Nat.cast_one, div_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hdiag : (3*S-2*S/3) * (∑ p ∈ P, 1/(p:ℝ)) ≤ 5 * P.card := by
    calc
      _ = ∑ p ∈ P, (3*S-2*S/3) * (1/(p:ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ P, (5 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1.pos
        rw [mul_one_div, div_le_iff₀ hpp]
        linarith only [(hP p hp).2.2.1, hs]
      _ = _ := by simp [mul_comm]
  have hcard : P.card ≤ (Nat.primeCounting ⌊S⌋₊) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hP p hp).2.2.2, (hP p hp).1⟩
  have hπ := Chebyshev.pi_le_log4_mul_div hS
  rw [Real.log_sqrt hs.le] at hπ
  have hlog := Real.log_le_self (Real.sqrt_nonneg S)
  rw [Real.log_sqrt hs.le] at hlog
  have hsqrt : Real.log S * Real.sqrt S ≤ 2*S := by
    nlinarith only [mul_le_mul_of_nonneg_right hlog (Real.sqrt_nonneg S), Real.sq_sqrt hs.le]
  have hc : Real.log S * P.card ≤ (2 * Real.log 4 + 2)*S := by
    have hcp : (P.card : ℝ) ≤ Nat.primeCounting ⌊S⌋₊ := by exact_mod_cast hcard
    have h₁ := mul_le_mul_of_nonneg_left (hcp.trans hπ) hL.le
    have he : Real.log S * (Real.log 4 * S / (Real.log S / 2) + Real.sqrt S) =
        2 * Real.log 4 * S + Real.log S * Real.sqrt S := by field_simp [hL.ne']
    rw [he] at h₁
    linarith
  have hmean : (∫ t in 2*S/3..3*S, ‖selectedCriticalPolynomial P (detectorInverse m hm) t‖ ^ 2)
      ≤ 57 * P.card := by linarith only [h,hdiag]
  linarith only [mul_le_mul_of_nonneg_left hmean hL.le, hc]

/-- The part invisible to separate mean estimates can only occur where both
W exceeds L and Y exceeds W. The remainder uses positive parts continuously. -/
theorem mixed_excess_cost {W Y L : ℝ} (hw : 0 ≤ W) (hy : 0 ≤ Y) (hL : 0 ≤ L) :
    0 ≤ W * Y - max (W - L) 0 * max (Y - W) 0 ∧
      W * Y - max (W - L) 0 * max (Y - W) 0 ≤ L * Y + W ^ 2 := by
  rcases le_total W L with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul, sub_zero]
    exact ⟨mul_nonneg hw hy, by nlinarith only [mul_le_mul_of_nonneg_right h hy, sq_nonneg W]⟩
  rw [max_eq_left (sub_nonneg.mpr h)]
  rcases le_total Y W with h' | h'
  · rw [max_eq_right (sub_nonpos.mpr h'), mul_zero, sub_zero]
    exact ⟨mul_nonneg hw hy, by nlinarith only [mul_le_mul_of_nonneg_left h' hw, mul_nonneg hL hy]⟩
  rw [max_eq_left (sub_nonneg.mpr h')]
  constructor
  · nlinarith only [mul_nonneg hL (sub_nonneg.mpr h'), sq_nonneg W]
  · nlinarith only [mul_nonneg hL hw]

/-- The ordered sum over distinct indices is the weighted energy minus its
diagonal. This retains the sign for the sharp height interval. -/
theorem lastOctave_prime_distinct_identity (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D : ℕ} (hlen : ∀ n, D < n → m n = 0) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ D < p) (w : ℝ → ℝ) (hw : Continuous w) (A B : ℝ) :
    let q := detectorInverse m hm
    MiddleInverse.maskedPairSum P (fun p r => !(decide (p = r)))
        (MiddleInverse.pairEntry w (tailTerm q (1/2)) A B) =
      (∫ t in A..B, w t * ‖selectedCriticalPolynomial P q t‖ ^ 2) -
        (∫ t in A..B, w t) * ∑ p ∈ P, 1 / (p : ℝ) := by
  let q := detectorInverse m hm
  let term := tailTerm q (1/2)
  let e := MiddleInverse.pairEntry w term A B
  have hf (p : ℕ) : Continuous (term p) := by
    unfold term tailTerm ZeroOrdinate.phase
    fun_prop
  have H := (MiddleInverse.integral_square_eq_pair_sum P w term A B hw hf).trans
    (MiddleInverse.pair_sum_eq_mask_add_complement P (fun p r => decide (p = r)) e)
  have hdiag (p : ℕ) (hp : p ∈ P) : e p p = (∫ t in A..B, w t) * (1 / (p : ℝ)) := by
    have hn : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1.pos
    have point (t : ℝ) : (term p t).re * (term p t).re + (term p t).im * (term p t).im =
        1 / (p : ℝ) := by
      change Complex.normSq (term p t) = _
      rw [Complex.normSq_eq_norm_sq, tailTerm_norm q _ (hP p hp).1.pos,
        show q p = -1 from detectorInverse_apply_large_prime m hm hlen (hP p hp).1 (hP p hp).2,
        norm_neg, norm_one, one_mul, ← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul hn.le]
      norm_num [Real.rpow_neg hn.le, one_div]
    dsimp only [e, MiddleInverse.pairEntry]
    simp_rw [point]
    rw [intervalIntegral.integral_mul_const]
  have diag : MiddleInverse.maskedPairSum P (fun p r => decide (p = r)) e =
      (∫ t in A..B, w t) * ∑ p ∈ P, 1 / (p : ℝ) := by
    unfold MiddleInverse.maskedPairSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simpa [hp] using hdiag p hp
  rw [diag] at H
  change MiddleInverse.maskedPairSum P _ e =
    (∫ t in A..B, w t * ‖∑ i ∈ P, term i t‖ ^ 2) - _
  linarith only [H]

/-- For the physical mollifier the part left after subtracting the positive
joint excess costs at most a linear term plus the mollified fourth moment. -/
theorem lastOctave_prime_excess_error_le (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D : ℕ} (hlen : ∀ n, D < n → m n = 0) {S : ℝ} (hS : 1 < S)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ D < p ∧ S / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S) :
    let W := criticalMollifierWeight m D
    let Y := fun t => ‖selectedCriticalPolynomial P (detectorInverse m hm) t‖ ^ 2
    let cost := fun t => W t * Y t - max (W t - Real.log S) 0 * max (Y t - W t) 0
    0 ≤ (∫ t in 2*S/3..3*S, cost t) ∧
      (∫ t in 2*S/3..3*S, cost t) ≤ 57 * (2 * Real.log 4 + 2) * S +
        ∫ t in 2*S/3..3*S, W t ^ 2 := by
  let W := criticalMollifierWeight m D
  let Y := fun t => ‖selectedCriticalPolynomial P (detectorInverse m hm) t‖ ^ 2
  let cost := fun t => W t * Y t - max (W t - Real.log S) 0 * max (Y t - W t) 0
  change 0 ≤ (∫ t in 2*S/3..3*S, cost t) ∧ _
  have hab : 2*S/3 ≤ 3*S := by linarith
  have hw := continuous_criticalMollifierWeight m D
  have hy : Continuous Y := (selectedCriticalPolynomial_continuous _ _).norm.pow 2
  have hc : Continuous cost := (hw.mul hy).sub
    (((hw.sub continuous_const).max continuous_const).mul ((hy.sub hw).max continuous_const))
  have hcost (t : ℝ) := mixed_excess_cost (W := W t) (Y := Y t) (sq_nonneg _) (sq_nonneg _)
    (Real.log_pos hS).le
  constructor
  · exact intervalIntegral.integral_nonneg_of_forall hab (fun t => (hcost t).1)
  calc
    (∫ t in 2*S/3..3*S, cost t) ≤ ∫ t in 2*S/3..3*S, Real.log S * Y t + W t ^ 2 := by
      apply intervalIntegral.integral_mono_on hab hc.continuousOn.intervalIntegrable
        ((continuous_const.mul hy).add (hw.pow 2)).continuousOn.intervalIntegrable
      exact fun t _ => (hcost t).2
    _ = Real.log S * (∫ t in 2*S/3..3*S, Y t) + ∫ t in 2*S/3..3*S, W t ^ 2 := by
      rw [intervalIntegral.integral_add (f := fun t => Real.log S * Y t) (g := fun t => W t ^ 2)
        ((continuous_const.mul hy).intervalIntegrable _ _) ((hw.pow 2).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
    _ ≤ _ := add_le_add (lastOctave_prime_log_mean_square m hm hlen hS P hP) le_rfl

/-- Clipping the actual height weight at log S gives an unconditional linear
mixed second moment for every selection of last-octave primes. -/
theorem lastOctave_prime_clipped_mixed_second (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D : ℕ} (hlen : ∀ n, D < n → m n = 0) {S : ℝ} (hS : 1 < S)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ D < p ∧ S / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S) :
    (∫ t in 2*S/3..3*S, min (criticalMollifierWeight m D t) (Real.log S) *
      ‖selectedCriticalPolynomial P (detectorInverse m hm) t‖ ^ 2) ≤
      57 * (2 * Real.log 4 + 2) * S := by
  let Y := fun t => ‖selectedCriticalPolynomial P (detectorInverse m hm) t‖ ^ 2
  have hy : Continuous Y := (selectedCriticalPolynomial_continuous _ _).norm.pow 2
  have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith : 2*S/3 ≤ 3*S)
    ((((continuous_criticalMollifierWeight m D).min continuous_const).mul hy).intervalIntegrable _ _)
    ((continuous_const.mul hy).intervalIntegrable _ _)
    (fun t _ => mul_le_mul_of_nonneg_right (min_le_right (criticalMollifierWeight m D t) (Real.log S))
      (sq_nonneg ‖selectedCriticalPolynomial P (detectorInverse m hm) t‖))
  change (∫ t in 2*S/3..3*S, min (criticalMollifierWeight m D t) (Real.log S) * Y t) ≤
    (∫ t in 2*S/3..3*S, Real.log S * Y t) at h
  rw [intervalIntegral.integral_const_mul] at h
  exact h.trans (lastOctave_prime_log_mean_square m hm hlen hS P hP)

/-- One-sided cancellation for the distinct-prime expression with the
physical weight capped at log S. All ordered pairs are retained. -/
theorem lastOctave_prime_clipped_distinct_upper (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D : ℕ} (hlen : ∀ n, D < n → m n = 0) {S : ℝ} (hS : 1 < S)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ D < p ∧ S / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S) :
    let w := fun t => min (criticalMollifierWeight m D t) (Real.log S)
    MiddleInverse.maskedPairSum P (fun p r => !(decide (p = r)))
      (MiddleInverse.pairEntry w (tailTerm (detectorInverse m hm) (1/2)) (2*S/3) (3*S))
      ≤ 57 * (2 * Real.log 4 + 2) * S := by
  let w := fun t => min (criticalMollifierWeight m D t) (Real.log S)
  have hw : Continuous w := (continuous_criticalMollifierWeight m D).min continuous_const
  have h := lastOctave_prime_distinct_identity m hm hlen P
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) w hw (2*S/3) (3*S)
  dsimp only at h ⊢
  rw [h]
  refine (sub_le_self _ (mul_nonneg ?_ ?_)).trans (lastOctave_prime_clipped_mixed_second m hm hlen hS P hP)
  · apply intervalIntegral.integral_nonneg_of_forall (by linarith)
    intro t
    exact le_min (sq_nonneg _) (Real.log_pos hS).le
  · exact Finset.sum_nonneg fun p _ => by positivity

end RiemannResearch.Analysis.InghamInverse
