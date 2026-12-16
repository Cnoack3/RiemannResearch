/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.PrimeMomentBlocks
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sign test using three consecutive finite prime moments

The determinant of a single nonreal conjugate pair is strictly negative
independently of its phase. The preceding finite-prime expansion supplies
a bounded error after scaling at a radius strictly inside the tangent disk.
The sign test retains this error and allows any positive multiplicity.
-/

noncomputable section
open Filter
open scoped ComplexConjugate

namespace RiemannResearch.Analysis.PrimeMomentBlocks
open PurePrimeFactorialHeads ScaledFactorialPrimeCutoff

/-- An ordinary-prime test with the same adapted cutoff as the block criterion. -/
def primeMinor (s k : ℕ) : ℝ :=
  pureCoefficient s k (ratioCutoff s k) * pureCoefficient s (k+2) (ratioCutoff s (k+2)) -
    pureCoefficient s (k+1) (ratioCutoff s (k+1)) ^ 2

/-- Exact signed two-mode determinant with the oscillating phase eliminated. -/
theorem conjugate_minor (A w : ℂ) :
    A.re * (A * w * w).re - (A * w).re ^ 2 = -(‖A‖ ^ 2 * w.im ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im]
  ring

/-- Bounded errors influence the determinant only linearly in the signal size. -/
theorem perturbed_conjugate_minor (A w : ℂ) (e f g C : ℝ)
    (he : |e| ≤ C) (hf : |f| ≤ C) (hg : |g| ≤ C) :
    (A.re + e) * ((A * w * w).re + g) - ((A * w).re + f)^2 ≤
      -(‖A‖^2 * w.im^2) + C * (1 + ‖w‖)^2 * ‖A‖ + C^2 := by
  have ha : A.re * g ≤ ‖A‖ * C :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul (Complex.abs_re_le_norm _) hg (abs_nonneg _) (norm_nonneg _)))
  have hb : (A*w*w).re * e ≤ ‖A‖ * ‖w‖ * ‖w‖ * C := by
    simpa only [norm_mul] using
      (le_abs_self ((A*w*w).re * e)).trans ((abs_mul _ _).le.trans
        (mul_le_mul (Complex.abs_re_le_norm _) he (abs_nonneg _) (norm_nonneg _)))
  have hc : -((A*w).re * f) ≤ ‖A‖ * ‖w‖ * C := by
    simpa only [norm_mul] using
      (neg_le_abs ((A*w).re * f)).trans ((abs_mul _ _).le.trans
        (mul_le_mul (Complex.abs_re_le_norm _) hf (abs_nonneg _) (norm_nonneg _)))
  have hd : e * g ≤ C*C :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul he hg (abs_nonneg _) ((abs_nonneg _).trans he)))
  linarith only [conjugate_minor A w, ha, hb, hc, hd, sq_nonneg f]

/-- A bounded remainder cannot reverse the sign for arbitrarily large indices. -/
theorem negative_minor_of_wave (u : ℕ → ℝ) (w : ℂ) (b C : ℝ) (hb : 0 < b)
    (hw : 1 < ‖w‖) (hi : w.im ≠ 0)
    (h : ∀ k : ℕ, |u k - b * (w ^ (k+1)).re| ≤ C) :
    ∀ᶠ k in atTop, u k * u (k+2) - u (k+1)^2 < 0 := by
  have ha : Tendsto (fun k : ℕ => b * ‖w‖^(k+1)) atTop atTop := by
    simp_rw [pow_succ]
    exact ((tendsto_pow_atTop_atTop_of_one_lt hw).atTop_mul_const
      (zero_lt_one.trans hw)).const_mul_atTop hb
  have hp : 0 < w.im^2 := sq_pos_of_ne_zero hi
  filter_upwards [ha.eventually (eventually_ge_atTop 1),
    ha.eventually (eventually_gt_atTop ((C*(1+‖w‖)^2 + C^2) / w.im^2))] with k hk hk'
  let A := (b : ℂ) * w^(k+1)
  have hn : ‖A‖ = b * ‖w‖^(k+1) := by
    dsimp only [A]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hb]
  have h1 : 1 ≤ ‖A‖ := hk.trans hn.ge
  have h2 : C*(1+‖w‖)^2 + C^2 < ‖A‖ * w.im^2 := by
    rw [hn]
    exact (div_lt_iff₀ hp).mp hk'
  have he : |u k - A.re| ≤ C := by simpa [A] using h k
  have hf : |u (k+1) - (A*w).re| ≤ C := by
    rw [show A*w = (b:ℂ)*w^(k+1+1) by rw [pow_succ _ (k+1), ← mul_assoc]]
    simpa using h (k+1)
  have hg : |u (k+2) - (A*w*w).re| ≤ C := by
    rw [show A*w*w = (b:ℂ)*w^(k+2+1) by
      rw [pow_succ _ (k+2), pow_succ _ (k+1), ← mul_assoc, ← mul_assoc]]
    simpa using h (k+2)
  have hm := perturbed_conjugate_minor A w _ _ _ C he hf hg
  linarith only [hm, mul_lt_mul_of_pos_right h2 (zero_lt_one.trans_le h1),
    mul_le_mul_of_nonneg_left h1 (sq_nonneg C)]

/-- The isolated pair obstruction uses only the actual finite prime sums
on the conclusion side. There is no hypothesis on their size. -/
theorem primeMinor_eventually_negative {s : ℕ} (hs : 3 ≤ s) {R : ℝ}
    (hR : 0 < R) (hRs : R < (s : ℝ) - 1 / 2) {z : ℂ}
    (hz : z ≠ conj z) (hp : poles s R = {z, conj z})
    (hw : 1 < ‖wave s R z‖) (hi : (wave s R z).im ≠ 0) :
    ∀ᶠ k in atTop, primeMinor s k < 0 := by
  classical
  have hm : z ∈ poles s R := by rw [hp]; simp
  have ho := order_pos ((mem_poles s R z).mp hm).1
  obtain ⟨C,hC⟩ := error_bound hs hR hRs
  let b : ℝ := (order z : ℝ) + (order (conj z) : ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  have he (k : ℕ) : |deficit s R k - b * (wave s R z ^ (k+1)).re| ≤ C := by
    have hc : wave s R (conj z) = conj (wave s R z) := by simp [wave]
    rw [deficit_identity hs, hp, Finset.sum_pair hz, hc, ← map_pow, Complex.conj_re]
    dsimp only [b]
    rw [← add_mul, add_sub_cancel_right]
    exact hC k
  filter_upwards [negative_minor_of_wave _ _ _ _ hb hw hi he] with k hk
  have hscale : deficit s R k * deficit s R (k+2) - deficit s R (k+1)^2 =
      primeMinor s k * R^(2*k+4) := by
    unfold deficit primeMinor
    ring
  rw [hscale] at hk
  exact neg_of_mul_neg_left hk (by positivity)

/-- A signed decomposition. The central bias is squared exactly. The
three prime sums can have different upper cutoffs. -/
theorem centered_minor (A t P Q L : ℝ) :
    (A-P) * (A*t^2-L) - (A*t-Q)^2 =
      (A-P) * (2*t*Q - t^2*P - L) - (Q-t*P)^2 := by
  ring

/-- The actual finite raw prime moment, before subtracting it from the main term. -/
def primeLogHead (s k : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (ratioCutoff s k + 1)).filter Nat.Prime,
    (Real.log (p:ℝ)^(k+1)/(k.factorial:ℝ))/(p:ℝ)^s

/-- An exact test for the actual three adaptive prime cutoffs. -/
theorem primeMinor_centered (s k : ℕ) :
    let t := ((s:ℝ) - 1)⁻¹
    let P := primeLogHead s k
    let Q := primeLogHead s (k+1)
    let L := primeLogHead s (k+2)
    primeMinor s k = (t^(k+1)-P) * (2*t*Q - t^2*P - L) - (Q-t*P)^2 := by
  dsimp only
  rw [← centered_minor]
  unfold primeMinor primeLogHead
  simp only [pureCoefficient_eq_prime_logs, one_div, ← inv_pow]
  ring

/-- Exact block sum. The negative interior energy is the sum of the
squared two-step differences. -/
theorem minor_block_balance (u : ℕ → ℝ) (k L : ℕ) :
    2 * (∑ i ∈ Finset.range L,
      (u (k+i) * u (k+i+2) - u (k+i+1)^2)) +
      (∑ i ∈ Finset.range L, (u (k+i+2) - u (k+i))^2) =
      u k^2 - u (k+1)^2 - u (k+L)^2 + u (k+L+1)^2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_succ k L]
    linear_combination ih

/-- Nearest sites are ordered by real part. The strict conclusion is
what allows a charge to a distinct zero at each tie. -/
theorem nearest_sites_order {a b u v t r : ℝ} (hab : a < b)
    (ha : (a-u)^2 + t^2 ≤ (a-v)^2 + r^2)
    (hb : (b-v)^2 + r^2 ≤ (b-u)^2 + t^2) :
    u ≤ v ∧ (u = v → t^2 = r^2) := by
  constructor
  · by_contra! h
    linarith only [ha,hb,mul_pos (sub_pos.mpr hab) (sub_pos.mpr h)]
  · rintro rfl
    linarith

/-- Pure geometry for extending a finite height check by a zero-free
strip up to the tangent height. The analytic inputs are separate. -/
theorem tangent_clearance {s u t H δ : ℝ} (hs : 3 ≤ s)
    (hu : u ≤ 1) (ht : t ≠ 0) (hh : 0 ≤ H)
    (hlow : |t| ≤ H → u ≤ 1 / 2)
    (hmid : H < |t| → t^2 ≤ s → u ≤ 1 - δ)
    (hbudget : (1-2*δ)*s ≤ H^2) :
    (s-1 / 2)^2 < (s-u)^2 + t^2 := by
  by_cases hlo : |t| ≤ H
  · have := hlow hlo
    nlinarith [sq_pos_of_ne_zero ht,
      mul_nonneg (show 0 ≤ 1/2-u by linarith) (show 0 ≤ s-1/2 by linarith)]
  have hhi : H < |t| := lt_of_not_ge hlo
  by_cases hts : t^2 ≤ s
  · have hu' := hmid hhi hts
    have ht' := pow_lt_pow_left₀ hhi hh (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at ht'
    by_cases hu0 : u ≤ 1 / 2
    · nlinarith [sq_pos_of_ne_zero ht,
      mul_nonneg (show 0 ≤ 1/2-u by linarith) (show 0 ≤ s-1/2 by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ 1-δ-u by linarith) (show 0 ≤ s by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 1-u by linarith) (show 0 ≤ s-1 by linarith)]

/-- Explicit finite range under the two indicated analytic bounds. -/
theorem tangent_clearance_160 {s u t : ℝ} (hs : 3 ≤ s)
    (hcap : 79*s ≤ 720*10^24) (hu : u ≤ 1) (ht : t ≠ 0)
    (hlow : |t| ≤ 3*10^12 → u ≤ 1 / 2)
    (hmid : 3*10^12 < |t| → |t| < 302*10^10 → u ≤ 1 - 1 / 160) :
    (s-1/2)^2 < (s-u)^2 + t^2 := by
  apply tangent_clearance (δ := 1 / 160) hs hu ht (by norm_num : (0:ℝ) ≤ 3*10^12) hlow
  · intro h ht'
    apply hmid h
    rw [abs_lt]
    constructor <;> nlinarith
  · linarith

/-- Increase of the squared-radius gain under a change of center.
Here d is the displacement from the line and a the tangent radius. -/
def radiusGain (a d t : ℝ) : ℝ := d - (d^2+t^2)/(2*a)

/-- A point realizing the gain at one center pays for its angular loss
from the gain at the next center. -/
theorem angular_charge {a b d t η : ℝ} (ha : 1 / 2 < a) (hab : a < b)
    (hd : d ≤ 1 / 2) (hη : 0 ≤ η)
    (h : η * ((a-d)^2 + t^2) ≤ t^2) :
    (b-a)*(a-1 / 2)^2 * η ≤ 2*a*b * (radiusGain b d t - radiusGain a d t) := by
  have hpos : 0 < a := by linarith
  have hb := hpos.trans hab
  have hid : 2*a*b * (radiusGain b d t - radiusGain a d t) = (b-a)*(d^2+t^2) := by
    unfold radiusGain
    field_simp
    ring
  rw [hid, mul_assoc (b-a)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab.le)
  have hc : (a-1 / 2)^2 ≤ (a-d)^2 + t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hd)]
  linarith only [h, mul_le_mul_of_nonneg_left hc hη, sq_nonneg d]

/-- Summing the angular charges at square centers costs at most 3 / 2
provided the increasing gains stay in the half interval. -/
theorem square_angular_budget (G η : ℕ → ℝ)
    (hG : ∀ m, 2 ≤ m → 0 ≤ G m ∧ G m ≤ 1 / 2)
    (hη : ∀ m, 2 ≤ m → 0 ≤ η m)
    (h : ∀ m : ℕ, 2 ≤ m →
      let a := (m:ℝ)^2 - 1 / 2
      let b := ((m:ℝ)+1)^2 - 1 / 2
      (b-a)*(a-1 / 2)^2 * η m ≤ 2*a*b * (G (m+1) - G m)) (L : ℕ) :
    (∑ i ∈ Finset.range L, ((i+2 : ℕ) : ℝ) * η (i+2)) ≤ 3 / 2 := by
  have hstep (i : ℕ) : ((i+2 : ℕ) : ℝ) * η (i+2) ≤ 3 * (G (i+2+1) - G (i+2)) := by
    let m := ((i+2 : ℕ) : ℝ)
    let a := m^2 - 1 / 2
    let b := (m+1)^2 - 1 / 2
    have hm : 2 ≤ m := by dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]
    have ha : 0 < a := by dsimp [a]; nlinarith
    have hb : 0 < b := by dsimp [b]; nlinarith
    have hp : 2*a*b*m ≤ 3*((b-a)*(a-1 / 2)^2) := by
      have hpol : 3*((b-a)*(a-1 / 2)^2) - 2*a*b*m =
          4*(m-2)^5 + 39*(m-2)^4 + 140*(m-2)^3 + 220*(m-2)^2 + 269/2*(m-2) + 16 := by
        dsimp only [a,b]
        ring
      apply sub_nonneg.mp
      rw [hpol]
      have h0 : 0 ≤ m-2 := by linarith
      positivity
    have hs : (b-a)*(a-1 / 2)^2 * η (i+2) ≤ 2*a*b * (G (i+2+1) - G (i+2)) :=
      h (i+2) (by omega)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a*b)
    change 2*a*b * (m * η (i+2)) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hp (hη (i+2) (by omega)), hs]
  have ht (n : ℕ) : (∑ i ∈ Finset.range n, ((i+2 : ℕ) : ℝ) * η (i+2)) ≤
      3 * (G (n+2) - G 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih,hstep n]
  linarith only [ht L, (hG 2 le_rfl).1, (hG (L+2) (by omega)).2]

end RiemannResearch.Analysis.PrimeMomentBlocks
