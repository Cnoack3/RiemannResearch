/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoAlternatingLayers
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith

/-!
# Odd additive harmonics and the alternating twin product

The second Fourier factor uses the reciprocal primitive root, so this is
the complex cross product with the conjugated second transform.
-/

noncomputable section
open Finset Filter Topology

namespace RiemannResearch.Analysis.ParetoAlternatingLayers
open PrimeWordSampling ParetoWheelCovariance

theorem half_root {Q : ℕ} (hq : 0 < Q) {z : ℂ} (hz : IsPrimitiveRoot z (2 * Q)) :
    z^Q = -1 := by
  have h : z^Q ≠ 1 := by
    intro he
    have h' := hz.pow_inj (show Q < 2 * Q by omega) (show 0 < 2 * Q by omega)
      (by simpa using he)
    omega
  have h2 : (z^Q-1)*(z^Q+1) = 0 := by
    have h1 := hz.pow_eq_one
    rw [Nat.mul_comm, pow_mul] at h1
    linear_combination h1
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h))

theorem even_orthogonality {Q : ℕ} (hq : 0 < Q) {w : ℂ} (hw : IsPrimitiveRoot w Q)
    (n m : ℕ) :
    (∑ j ∈ range Q, (w^n / w^m)^j) = if n%Q = m%Q then (Q : ℂ) else 0 := by
  have modpow (k : ℕ) : w^k = w^(k%Q) := by
    calc
      w^k = w^(k%Q + Q * (k/Q)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, hw.pow_eq_one, one_pow, mul_one]
  have hn := pow_ne_zero m (hw.ne_zero hq.ne')
  split
  next he =>
    have h : w^n = w^m := by rw [modpow n, modpow m, he]
    simp [h, div_self hn]
  next he =>
    have h : w^n / w^m ≠ 1 := by
      intro ha
      apply he
      apply hw.pow_inj (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
      rw [← modpow, ← modpow]
      exact (div_eq_one_iff_eq hn).mp ha
    have hh := geom_sum_mul (w^n / w^m) Q
    rw [div_pow, pow_right_comm w n, pow_right_comm w m, hw.pow_eq_one,
        one_pow, one_pow, div_one, sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr h)

theorem odd_kernel {Q : ℕ} (hq : 0 < Q) {z : ℂ} (hz : IsPrimitiveRoot z (2 * Q))
    (n m : ℕ) :
    (∑ j ∈ range Q, (z^n / z^m)^(2*j+1)) =
      if n%Q = m%Q then (Q : ℂ) * ((-1:ℂ)^(n/Q) * (-1:ℂ)^(m/Q)) else 0 := by
  have hs : IsPrimitiveRoot (z^2) Q := hz.pow (by omega) rfl
  have he (k : ℕ) : z^k = z^(k%Q) * (-1:ℂ)^(k/Q) := by
    calc
      z^k = z^(k%Q + Q * (k/Q)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, half_root hq hz]
  simp_rw [pow_succ, pow_mul, div_pow (z^n) (z^m) 2, pow_right_comm z n 2, pow_right_comm z m 2]
  rw [← sum_mul, even_orthogonality hq hs]
  split
  next h =>
    congr 1
    rw [div_eq_iff (pow_ne_zero m (hz.ne_zero (by omega)))]
    have hsq : ((-1:ℂ)^(m/Q))^2 = 1 := by rw [pow_right_comm]; norm_num
    rw [he n, he m, h]
    linear_combination -(z^(m%Q) * (-1:ℂ)^(n/Q)) * hsq
  next => rw [zero_mul]

def spectrum (Q : ℕ) (z : ℂ) (I : Finset ℕ) (u v : ℕ → ℝ) : ℂ :=
  ∑ j ∈ range Q, (∑ n ∈ I, (u n : ℂ) * (z^n)^(2*j+1)) *
    ∑ m ∈ I, (v m : ℂ) / (z^m)^(2*j+1)

theorem odd_fourier {Q : ℕ} (hq : 0 < Q) {z : ℂ} (hz : IsPrimitiveRoot z (2 * Q))
    (I : Finset ℕ) (u v : ℕ → ℝ) :
    spectrum Q z I u v = (Q:ℂ) * (alternating Q I u v : ℂ) := by
  have hphys : alternating Q I u v =
      ∑ n ∈ I, ∑ m ∈ I, if n%Q = m%Q then
        ((-1:ℝ)^(n/Q) * u n) * ((-1:ℝ)^(m/Q) * v m) else 0 := by
    simp only [alternating, row, cell, sum_filter, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    simp [ite_mul, mul_ite, Nat.mod_lt m hq]
  rw [hphys]
  simp only [spectrum, sum_mul_sum]
  simp only [Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  have ht (j : ℕ) : (u n : ℂ) * (z^n)^(2*j+1) * ((v m : ℂ) / (z^m)^(2*j+1)) =
      (u n : ℂ) * (v m : ℂ) * (z^n / z^m)^(2*j+1) := by
    rw [div_pow]
    ring
  simp_rw [ht]
  rw [← mul_sum, odd_kernel hq hz]
  split <;> push_cast <;> ring

theorem pareto_odd_twins {Q : ℕ} (hq : 0 < Q) {z : ℂ} (hz : IsPrimitiveRoot z (2 * Q))
    (I : Finset ℕ) (N : ℕ) (h : ∀ n ∈ I, 1 < n ∧ n + 2 ≤ N) :
    spectrum Q z I (ParetoFourierTwins.bit N) (fun n => ParetoFourierTwins.bit N (n + 2)) =
      (Q : ℂ) * (((twinCount I : ℝ) +
        ∑ a ∈ range Q, off Q (cell I Q a) primeBit (fun n => primeBit (n + 2)) : ℝ) : ℂ) := by
  rw [← alternating_twins hq, ← odd_fourier hq hz]
  unfold spectrum
  refine sum_congr rfl fun j _ => ?_
  congr 1
  · refine sum_congr rfl fun n hn => ?_
    obtain ⟨hl,hu⟩ := h n hn
    rw [ParetoFourierTwins.bit_exact hl (by omega : n ≤ N)]
  · refine sum_congr rfl fun n hn => ?_
    obtain ⟨hl,hu⟩ := h n hn
    dsimp only
    rw [ParetoFourierTwins.bit_exact (by omega : 1 < n + 2) hu]

/-- Alternating even rows are bounded by their total variation. -/
def alt (n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range n, (-1:ℝ)^i * f i

theorem alt_even (n : ℕ) (f : ℕ → ℝ) (hf : Antitone f) :
    0 ≤ alt (2 * n) f ∧ alt (2 * n) f ≤ f 0 - f (2 * n) := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    have h : alt (2*(n+1)) f = alt (2 * n) f + f (2 * n) - f (2 * n + 1) := by
      rw [Nat.mul_succ, alt, sum_range_succ, sum_range_succ, pow_succ, pow_mul, alt]
      norm_num
      ring
    rw [h, Nat.mul_succ]
    constructor
    · linarith only [ih.1, hf (show 2 * n ≤ 2 * n + 1 by omega)]
    · linarith only [ih.2, hf (show 2 * n + 1 ≤ 2 * n + 2 by omega)]

theorem alt_odd (n : ℕ) (f : ℕ → ℝ) (hf : Antitone f) :
    f (2 * n) ≤ alt (2 * n + 1) f ∧ alt (2 * n + 1) f ≤ f 0 := by
  have h : alt (2 * n + 1) f = alt (2 * n) f + f (2 * n) := by
    rw [alt, sum_range_succ, pow_mul, alt]
    norm_num
  rw [h]
  constructor <;> linarith only [(alt_even n f hf).1,(alt_even n f hf).2]

/-- The exact second differences left when replacing an even alternating
row by half the drop between its endpoints. -/
theorem alt_curvature (n : ℕ) (f : ℕ → ℝ) :
    2 * alt (2 * n) f = f 0 - f (2 * n) +
      ∑ j ∈ range n, (f (2*j) - 2 * f (2*j+1) + f (2*j+2)) := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    have h : alt (2*(n+1)) f = alt (2 * n) f + f (2 * n) - f (2 * n + 1) := by
      rw [Nat.mul_succ, alt, sum_range_succ, sum_range_succ, pow_succ, pow_mul, alt]
      norm_num
      ring
    rw [h, Nat.mul_succ, sum_range_succ]
    linear_combination ih

/-- Deleting the last site of an even row produces a positive boundary
contribution for nonnegative decreasing weights. -/
theorem clipped_product (n : ℕ) (f g : ℕ → ℝ) (hf : Antitone f) (hg : Antitone g)
    (hp : 0 ≤ f (2 * n + 1)) (hq : 0 ≤ g (2 * n + 1)) :
    f (2 * n + 1) * g (2 * n + 1) ≤
      alt (2 * n + 1) f * alt (2 * n + 1) g - alt (2*(n+1)) f * alt (2*(n+1)) g := by
  have h (u : ℕ → ℝ) : alt (2 * n + 1) u = alt (2*(n+1)) u + u (2 * n + 1) := by
    rw [Nat.mul_succ, alt, alt, sum_range_succ _ (2 * n + 1), pow_succ, pow_mul]
    norm_num
  rw [h f, h g]
  linarith only [mul_nonneg (alt_even (n+1) f hf).1 hq,
    mul_nonneg hp (alt_even (n+1) g hg).1]

def avgMode (D I : Finset ℕ) :=
  (∑ q ∈ D, alternating q I primeBit (fun n => primeBit (n + 2))) / (D.card : ℝ)

def avgOff (D I : Finset ℕ) :=
  (∑ q ∈ D, ∑ a ∈ range q, off q (cell I q a) primeBit (fun n => primeBit (n + 2))) /
    (D.card : ℝ)

theorem mean_identity {D : Finset ℕ} (I : Finset ℕ) (hd : D.Nonempty)
    (hq : ∀ q ∈ D, 0 < q) :
    avgMode D I = (twinCount I : ℝ) + avgOff D I := by
  have hp : (D.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hd).ne'
  unfold avgMode avgOff
  rw [sum_congr rfl (fun q h => alternating_twins (hq q h) I), sum_add_distrib,
    sum_const, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hp]

/-- Exact conditional transfer for the actual average in paper 2287. -/
theorem gap_two_iff (D I : ℕ → Finset ℕ) (w : ℕ → ℝ) (S : ℝ)
    (hd : ∀ᶠ i in atTop, (D i).Nonempty ∧ ∀ q ∈ D i, 0 < q)
    (hoff : Tendsto (fun i => w i * avgOff (D i) (I i)) atTop (𝓝 (-S))) :
    Tendsto (fun i => w i * avgMode (D i) (I i)) atTop (𝓝 0) ↔
    Tendsto (fun i => w i * (twinCount (I i) : ℝ)) atTop (𝓝 S) := by
  constructor
  · intro hm
    have h := hm.sub hoff
    rw [sub_neg_eq_add, zero_add] at h
    refine h.congr' ?_
    filter_upwards [hd] with i hi
    rw [mean_identity _ hi.1 hi.2]
    ring
  · intro ht
    have h := ht.add hoff
    rw [add_neg_cancel] at h
    refine h.congr' ?_
    filter_upwards [hd] with i hi
    rw [mean_identity _ hi.1 hi.2]
    ring

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.pareto_odd_twins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pareto_odd_twins

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.alt_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alt_even

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.alt_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alt_odd

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.alt_curvature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alt_curvature

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.clipped_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clipped_product

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.gap_two_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gap_two_iff

end RiemannResearch.Analysis.ParetoAlternatingLayers
