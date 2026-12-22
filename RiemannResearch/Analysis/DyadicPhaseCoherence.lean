/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centered phase coherence on one dyadic occurrence ensemble

Source: common prime-ordinate construction, December 21, 2026.
The deterministic kernel may be the squared normalized Airy Gram
(Tracy and Widom, Level-spacing distributions and the Airy kernel, (4.21),
https://arxiv.org/abs/hep-th/9211141, for the choice of feature only).
The finite comparison uses only its diagonal and range. The gap estimate
on the raw phase and the projected mean are separate analytic inputs.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.DyadicPhaseCoherence
open ActualZeroOrdinate ZeroOrdinate

def labels (T : ℝ) : Finset (Copies (2 * T)) :=
  univ.filter fun i => T < i.1.1.im

def mark (T R : ℝ) (a : ℕ) (i : Copies (2 * T)) : ℂ :=
  phase (Real.log a - Real.log R) i.1.1.im

def avg (T : ℝ) (f : Copies (2 * T) → ℂ) : ℂ :=
  (∑ i ∈ labels T, f i) / ((labels T).card : ℂ)

def mean (T R : ℝ) (a : ℕ) := avg T (mark T R a)

def raw (T R : ℝ) (a b : ℕ) :=
  avg T fun i => mark T R a i * conj (mark T R b i)

theorem raw_ratio (T R : ℝ) (a b : ℕ) :
    raw T R a b = avg T (fun i => phase (Real.log a - Real.log b) i.1.1.im) := by
  unfold raw mark
  congr 1
  funext i
  rw [show Real.log a - Real.log b =
      (Real.log a - Real.log R) - (Real.log b - Real.log R) by ring]
  rw [sub_eq_add_neg (Real.log a - Real.log R), phase_add, phase_neg]
  rfl

theorem raw_self {T : ℝ} (h : (labels T).Nonempty) (R : ℝ) (a : ℕ) :
    raw T R a a = 1 := by
  rw [raw_ratio]
  have hn : ((labels T).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
  simp [avg, hn]

def variance (T R : ℝ) (a : ℕ) : ℝ := 1 - Complex.normSq (mean T R a)

def cov (T R : ℝ) (a b : ℕ) :=
  raw T R a b - mean T R a * conj (mean T R b)

def residual (T R : ℝ) (a b : ℕ) :=
  mean T R a - raw T R a b * mean T R b

theorem centered_defect (T R : ℝ) (a b : ℕ) :
    variance T R a * variance T R b - Complex.normSq (cov T R a b) =
      variance T R b * (1 - Complex.normSq (raw T R a b)) -
        Complex.normSq (residual T R a b) := by
  unfold variance cov residual
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

def coherence (T R : ℝ) (a b : ℕ) : ℝ :=
  Complex.normSq (cov T R a b) / (variance T R a * variance T R b)

theorem coherence_self {T R : ℝ} (h : (labels T).Nonempty) (a : ℕ)
    (hv : 0 < variance T R a) : coherence T R a a = 1 := by
  have he : Complex.normSq (cov T R a a) = variance T R a * variance T R a := by
    have e := centered_defect T R a a
    simp [residual, raw_self h] at e
    linarith only [e]
  rw [coherence, he, div_self (mul_pos hv hv).ne']

theorem coherence_cap {T R δ : ℝ} {a b : ℕ}
    (ha : 0 < variance T R a) (hb : 0 < variance T R b)
    (hg : δ * (variance T R a * variance T R b) + Complex.normSq (residual T R a b) ≤
      variance T R b * (1 - Complex.normSq (raw T R a b))) :
    coherence T R a b ∈ Set.Icc (0 : ℝ) (1 - δ) := by
  unfold coherence
  refine ⟨div_nonneg (Complex.normSq_nonneg _) (mul_pos ha hb).le,
    (div_le_iff₀ (mul_pos ha hb)).mpr ?_⟩
  linarith only [centered_defect T R a b, hg]

/-- A raw separation estimate and a smaller projected mean suffice.
Only the second variance needs the quantitative lower bound. -/
theorem gap_of_raw {T R δ : ℝ} {a b : ℕ}
    (hd : 0 ≤ δ) (hb : 1 / 2 ≤ variance T R b)
    (hr : 4 * δ ≤ 1 - Complex.normSq (raw T R a b))
    (hm : Complex.normSq (residual T R a b) ≤ δ) :
    δ * (variance T R a * variance T R b) + Complex.normSq (residual T R a b) ≤
      variance T R b * (1 - Complex.normSq (raw T R a b)) := by
  have hu (j : ℕ) : variance T R j ≤ 1 :=
    sub_le_self _ (Complex.normSq_nonneg _)
  have hb0 : 0 ≤ variance T R b := by linarith
  have hp := mul_le_of_le_one_left hb0 (hu a)
  have hδ := mul_le_of_le_one_right hd (hp.trans (hu b))
  have hl := mul_le_mul hb hr (by linarith) hb0
  linarith only [hδ, hl, hm]

def tensorRead (T R : ℝ) (K : ℕ → ℕ → ℝ) (k : ℕ) (a b : ℕ) :=
  K a b * coherence T R a b ^ k

/-- Exact signed difference from the number of hits, and an absolute
one-pair error budget. The power is a deterministic operation on the Gram. -/
theorem lag_two_error {T R δ : ℝ} (P Q : Finset ℕ) (K : ℕ → ℕ → ℝ) (k : ℕ)
    (h : (labels T).Nonempty) (hd : δ ≤ 1)
    (ha : ∀ p ∈ P, 0 < variance T R (p + 2))
    (hb : ∀ q ∈ Q, 0 < variance T R q)
    (hk : ∀ p ∈ P, K (p + 2) (p + 2) = 1)
    (hr : ∀ p ∈ P, ∀ q ∈ Q, |K (p + 2) q| ≤ 1)
    (hg : ∀ p ∈ P, ∀ q ∈ Q, p + 2 ≠ q →
      δ * (variance T R (p + 2) * variance T R q) +
        Complex.normSq (residual T R (p + 2) q) ≤
      variance T R q * (1 - Complex.normSq (raw T R (p + 2) q))) :
    (∑ p ∈ P, ∑ q ∈ Q, tensorRead T R K k (p + 2) q) -
      ((P.filter fun p => p + 2 ∈ Q).card : ℝ) =
       (∑ p ∈ P, ∑ q ∈ Q, if p + 2 = q then 0 else tensorRead T R K k (p + 2) q) ∧
    |∑ p ∈ P, ∑ q ∈ Q, if p + 2 = q then 0 else tensorRead T R K k (p + 2) q| ≤
      (P.card * (Q.card * (1 - δ)^k)) := by
  constructor
  · have he : ((P.filter fun p => p + 2 ∈ Q).card : ℝ) =
        ∑ p ∈ P, ∑ q ∈ Q, if p + 2 = q then (1 : ℝ) else 0 := by
      simp only [sum_ite_eq]
      rw [← sum_filter]
      simp
    rw [he, ← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases e : p + 2 = q
    · subst q
      simp [tensorRead, hk p hp, coherence_self h _ (ha p hp)]
    · simp [e]
  · calc
      _ ≤ ∑ p ∈ P, |∑ q ∈ Q, if p + 2 = q then 0 else tensorRead T R K k (p + 2) q| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P, ∑ _q ∈ Q, (1 - δ)^k := by
        refine sum_le_sum fun p hp => (abs_sum_le_sum_abs _ _).trans ?_
        refine sum_le_sum fun q hq => ?_
        by_cases e : p + 2 = q
        · rw [if_pos e, abs_zero]
          exact pow_nonneg (sub_nonneg.mpr hd) k
        · have hc := coherence_cap (ha p hp) (hb q hq) (hg p hp q hq e)
          rw [if_neg e, tensorRead, abs_mul, abs_pow, abs_of_nonneg hc.1]
          exact (mul_le_of_le_one_left (pow_nonneg hc.1 k) (hr p hp q hq)).trans
            (pow_le_pow_left₀ hc.1 hc.2 k)
      _ = _ := by simp

def modulated (K : ℕ → ℕ → ℝ) (t : ℝ) (a b : ℕ) : ℝ :=
  K a b * Real.cos ((Real.log a - Real.log b) * t)

/-- The error bound is uniform over every phase evaluation time,
including the height of the very occurrence used to test the field. -/
theorem modulated_error {T R δ : ℝ} (P Q : Finset ℕ) (K : ℕ → ℕ → ℝ) (k : ℕ) (t : ℝ)
    (h : (labels T).Nonempty) (hd : δ ≤ 1)
    (ha : ∀ p ∈ P, 0 < variance T R (p + 2))
    (hb : ∀ q ∈ Q, 0 < variance T R q)
    (hk : ∀ p ∈ P, K (p + 2) (p + 2) = 1)
    (hr : ∀ p ∈ P, ∀ q ∈ Q, |K (p + 2) q| ≤ 1)
    (hg : ∀ p ∈ P, ∀ q ∈ Q, p + 2 ≠ q →
      δ * (variance T R (p + 2) * variance T R q) +
        Complex.normSq (residual T R (p + 2) q) ≤
      variance T R q * (1 - Complex.normSq (raw T R (p + 2) q))) :
    |(∑ p ∈ P, ∑ q ∈ Q, tensorRead T R (modulated K t) k (p + 2) q) -
      ((P.filter fun p => p + 2 ∈ Q).card : ℝ)| ≤ P.card * (Q.card * (1 - δ)^k) := by
  have hk' : ∀ p ∈ P, modulated K t (p + 2) (p + 2) = 1 := by
    intro p hp
    simp [modulated, hk p hp]
  have hr' : ∀ p ∈ P, ∀ q ∈ Q, |modulated K t (p + 2) q| ≤ 1 := by
    intro p hp q hq
    rw [modulated, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hr p hp q hq)
  obtain ⟨he, hle⟩ := lag_two_error P Q (modulated K t) k h hd ha hb hk' hr' hg
  rw [he]
  exact hle

/--
info: 'RiemannResearch.Analysis.DyadicPhaseCoherence.raw_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms raw_ratio

/--
info: 'RiemannResearch.Analysis.DyadicPhaseCoherence.raw_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms raw_self

/--
info: 'RiemannResearch.Analysis.DyadicPhaseCoherence.centered_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centered_defect

/--
info: 'RiemannResearch.Analysis.DyadicPhaseCoherence.coherence_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coherence_self

/--
info: 'RiemannResearch.Analysis.DyadicPhaseCoherence.coherence_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coherence_cap

/--
info: 'RiemannResearch.Analysis.DyadicPhaseCoherence.gap_of_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gap_of_raw

/--
info: 'RiemannResearch.Analysis.DyadicPhaseCoherence.lag_two_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lag_two_error

/--
info: 'RiemannResearch.Analysis.DyadicPhaseCoherence.modulated_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulated_error

/-! ### Complex two-time comparison

Source: December 21 common prime-ordinate program, wide-band Gram calculation.
Use A = {p + 2 : p in P} and B = Q, with the source coefficient transported
from p. For a self Gram use the same set and coefficients on both sides.
The time factors below use raw phases, the kernel uses centered coherence.
-/

def twoTimeTerm (T R : ℝ) (K : ℕ → ℕ → ℝ) (k : ℕ) (u v : ℕ → ℂ)
    (t s : ℝ) (a b : ℕ) : ℂ :=
  (u a * conj (v b)) * phase (Real.log a * t - Real.log b * s) 1 *
    (tensorRead T R K k a b : ℂ)

theorem twoTime_factor (T R : ℝ) (K : ℕ → ℕ → ℝ) (k : ℕ) (u v : ℕ → ℂ)
    (t s : ℝ) (a b : ℕ) :
    twoTimeTerm T R K k u v t s a b =
      (u a * phase (Real.log a) t) * conj (v b * phase (Real.log b) s) *
        (tensorRead T R K k a b : ℂ) := by
  have he : phase (Real.log a * t - Real.log b * s) 1 =
      phase (Real.log a) t * conj (phase (Real.log b) s) := by
    simpa [phase] using phase_sub (Real.log a * t) (Real.log b * s) 1
  rw [twoTimeTerm, he, map_mul]
  ring

theorem twoTime_diagonal {T R : ℝ} {K : ℕ → ℕ → ℝ} (k : ℕ) (u v : ℕ → ℂ)
    (t s : ℝ) (a : ℕ) (h : (labels T).Nonempty) (ha : 0 < variance T R a)
    (hk : K a a = 1) :
    twoTimeTerm T R K k u v t s a a =
      u a * conj (v a) * phase (Real.log a) (t - s) := by
  simp [twoTimeTerm, tensorRead, hk, coherence_self h a ha, phase, mul_sub]

/-- Signed two-time error and a bound charging only unmatched coefficient
products. The times and the coefficients may be chosen after the sample. -/
theorem twoTime_error {T R δ : ℝ} (A B : Finset ℕ) (K : ℕ → ℕ → ℝ) (k : ℕ)
    (u v : ℕ → ℂ) (t s : ℝ)
    (h : (labels T).Nonempty)
    (ha : ∀ a ∈ A, 0 < variance T R a)
    (hb : ∀ b ∈ B, 0 < variance T R b)
    (hk : ∀ a ∈ A, a ∈ B → K a a = 1)
    (hr : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → |K a b| ≤ 1)
    (hg : ∀ a ∈ A, ∀ b ∈ B, a ≠ b →
      δ * (variance T R a * variance T R b) + Complex.normSq (residual T R a b) ≤
        variance T R b * (1 - Complex.normSq (raw T R a b))) :
    (∑ a ∈ A, ∑ b ∈ B, twoTimeTerm T R K k u v t s a b) -
      (∑ a ∈ A ∩ B, u a * conj (v a) * phase (Real.log a) (t - s)) =
        (∑ a ∈ A, ∑ b ∈ B, if a = b then 0 else twoTimeTerm T R K k u v t s a b) ∧
    ‖∑ a ∈ A, ∑ b ∈ B, if a = b then 0 else twoTimeTerm T R K k u v t s a b‖ ≤
      ((∑ a ∈ A, ‖u a‖) * (∑ b ∈ B, ‖v b‖) -
        (∑ a ∈ A ∩ B, ‖u a‖ * ‖v a‖)) * (1 - δ)^k := by
  have diag {M : Type} [AddCommMonoid M] (g : ℕ → M) :
      (∑ a ∈ A ∩ B, g a) = ∑ a ∈ A, ∑ b ∈ B, if a = b then g a else 0 := by
    simp only [sum_ite_eq]
    rw [← sum_filter]
    have he : A.filter (fun a => a ∈ B) = A ∩ B := by ext; simp
    rw [he]
  constructor
  · rw [diag, ← sum_sub_distrib]
    refine sum_congr rfl fun a ia => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun b ib => ?_
    by_cases e : a = b
    · subst b
      rw [if_pos rfl, if_pos rfl, twoTime_diagonal k u v t s a h (ha a ia) (hk a ia ib),
        sub_self]
    · simp [e]
  · rw [diag, Finset.sum_mul, ← sum_sub_distrib, Finset.sum_mul]
    refine (_root_.norm_sum_le _ _).trans (sum_le_sum fun a ia => ?_)
    rw [Finset.mul_sum, ← sum_sub_distrib, Finset.sum_mul]
    refine (_root_.norm_sum_le _ _).trans (sum_le_sum fun b ib => ?_)
    by_cases e : a = b
    · subst b
      simp
    · have hc := coherence_cap (ha a ia) (hb b ib) (hg a ia b ib e)
      have hcap : |tensorRead T R K k a b| ≤ (1 - δ)^k := by
        rw [tensorRead, abs_mul, abs_pow, abs_of_nonneg hc.1]
        exact (mul_le_of_le_one_left (pow_nonneg hc.1 k) (hr a ia b ib e)).trans
          (pow_le_pow_left₀ hc.1 hc.2 k)
      rw [if_neg e, if_neg e, sub_zero, twoTimeTerm, norm_mul, norm_mul, norm_mul,
        phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left hcap (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/--
info: 'RiemannResearch.Analysis.DyadicPhaseCoherence.twoTime_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoTime_factor

/--
info: 'RiemannResearch.Analysis.DyadicPhaseCoherence.twoTime_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoTime_diagonal

/--
info: 'RiemannResearch.Analysis.DyadicPhaseCoherence.twoTime_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoTime_error

end RiemannResearch.Analysis.DyadicPhaseCoherence
