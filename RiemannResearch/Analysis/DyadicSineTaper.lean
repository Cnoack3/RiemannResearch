/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicCosineWindow
import RiemannResearch.Analysis.DyadicPhaseWindow
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Fourier synthesis for the signed logarithmic window

The path sine vector is extended by zero at both ends. Its discrete
Wronskian with a phase produces two boundary terms. Keeping those terms
makes the coefficient budget exact. Pair indexing permits repeated
frequencies, so no grouping convention is needed.
-/

noncomputable section
namespace RiemannResearch.Analysis.DyadicSineTaper
open Finset Real ZeroOrdinate DyadicPhaseWindow DyadicCosineWindow
open scoped ComplexConjugate

def amp (θ : ℝ) (i : ℕ) : ℝ := sin (i * θ)

def wave (n : ℕ) (θ x : ℝ) : ℂ :=
  ∑ i ∈ range n, (amp θ (i+1) : ℂ) * phase (↑(i+1 : ℕ)) x

def mass (n : ℕ) (θ : ℝ) : ℝ := ∑ i ∈ range n, amp θ (i+1)

def edge (n : ℕ) (θ h : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then amp θ 1 else if k = n+1 then amp θ n
  else 2 * (cos θ - cos h) * amp θ k

def flux (θ x : ℝ) (k : ℕ) : ℂ :=
  (amp θ k : ℂ) * phase (↑(k+1 : ℕ)) x - (amp θ (k+1) : ℂ) * phase k x

theorem flux_step (θ x : ℝ) (k : ℕ) :
    flux θ x (k+1) - flux θ x k =
      (2 * (cos x - cos θ) : ℝ) *
        ((amp θ (k+1) : ℂ) * phase (↑(k+1 : ℕ)) x) := by
  have hs : amp θ (k+1+1) + amp θ k = 2 * cos θ * amp θ (k+1) := by
    unfold amp
    rw [show (↑(k+1+1 : ℕ) : ℝ) * θ = ↑(k+1 : ℕ) * θ + θ by push_cast; ring,
        show (k : ℝ) * θ = ↑(k+1 : ℕ) * θ - θ by push_cast; ring, sin_add, sin_sub]
    ring
  have hz : phase 1 x + phase (-1) x = (2 : ℂ) * cos x := by
    simp only [phase, one_mul, neg_one_mul, Complex.ofReal_neg, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  have he : phase (↑(k+1+1 : ℕ)) x + phase k x =
      phase (↑(k+1 : ℕ)) x * (2 * cos x) := by
    rw [← hz, mul_add, ← phase_add, ← phase_add]
    push_cast
    ring_nf
  have hs' := congrArg (fun y : ℝ => (y : ℂ)) hs
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at hs'
  unfold flux
  rw [eq_sub_of_add_eq he, eq_sub_of_add_eq hs']
  push_cast
  ring

theorem edge_transform (n : ℕ) (θ h x : ℝ) (hθ : (↑n + 1) * θ = π) :
    (∑ k ∈ range (n+2), (edge n θ h k : ℂ) * phase k x) =
      (2 * (cos x - cos h) : ℝ) * wave n θ x := by
  have hz : amp θ (n+1) = 0 := by simp [amp, hθ]
  have hf := sum_range_sub (flux θ x) n
  simp_rw [flux_step] at hf
  rw [← Finset.mul_sum] at hf
  change (2 * (cos x - cos θ) : ℝ) * wave n θ x = _ at hf
  simp only [flux, hz, show amp θ 0 = 0 by simp [amp], Complex.ofReal_zero,
    zero_mul, Nat.cast_zero, phase_zero, zero_add, mul_one] at hf
  have hm : (∑ k ∈ range n, (edge n θ h (k+1) : ℂ) * phase (↑(k+1 : ℕ)) x) =
      (2 * (cos θ - cos h) : ℝ) * wave n θ x := by
    unfold wave
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' : k + 1 ≠ n + 1 := by have := mem_range.mp hk; omega
    simp only [edge, Nat.succ_ne_zero, hk', if_false, Complex.ofReal_mul, mul_assoc]
  rw [sum_range_succ, sum_range_succ', hm]
  simp only [edge, Nat.succ_ne_zero, if_true, if_false, Nat.cast_zero, phase_zero, mul_one]
  push_cast at hf ⊢
  linear_combination -hf

def nodes (n : ℕ) := range (n+2) ×ˢ range n

def freq (z : ℕ × ℕ) : ℝ := (z.1 : ℝ) - ↑(z.2 + 1 : ℕ)

def rawWeight (n : ℕ) (θ h : ℝ) (z : ℕ × ℕ) : ℝ :=
  edge n θ h z.1 * amp θ (z.2 + 1)

theorem raw_transform (n : ℕ) (θ h x : ℝ) (hθ : (↑n + 1) * θ = π) :
    (∑ z ∈ nodes n, (rawWeight n θ h z : ℂ) * phase (freq z) x) =
      ((2 * (cos x - cos h) * ‖wave n θ x‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = (∑ k ∈ range (n+2), (edge n θ h k : ℂ) * phase k x) * conj (wave n θ x) := by
      unfold nodes wave
      rw [sum_product, map_sum, sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [rawWeight, freq, phase_sub, Complex.ofReal_mul, map_mul,
        Complex.conj_ofReal, Complex.star_def]
      ring
    _ = _ := by
      rw [edge_transform n θ h x hθ, mul_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]

def budget (n : ℕ) (θ h : ℝ) := 2 * (1 - cos h) * mass n θ ^ 2

theorem raw_mass (n : ℕ) (θ h : ℝ) (hθ : (↑n + 1) * θ = π) :
    ∑ z ∈ nodes n, rawWeight n θ h z = budget n θ h := by
  have hw : wave n θ 0 = (mass n θ : ℂ) := by simp [wave, mass, phase]
  have ht := raw_transform n θ h 0 hθ
  rw [hw, Complex.norm_real, Real.norm_eq_abs, sq_abs, cos_zero] at ht
  apply Complex.ofReal_injective
  simpa [phase, budget] using ht

theorem amp_pos {n i : ℕ} {θ : ℝ} (hθ : (↑n + 1) * θ = π)
    (hp : 0 < θ) (hi : i < n) : 0 < amp θ (i+1) := by
  have ha : (0 : ℝ) < ↑(i+1 : ℕ) := by exact_mod_cast Nat.succ_pos i
  have hb : (↑(i+1 : ℕ) : ℝ) < ↑n + 1 := by exact_mod_cast Nat.succ_lt_succ hi
  exact sin_pos_of_pos_of_lt_pi (mul_pos ha hp)
    ((mul_lt_mul_of_pos_right hb hp).trans_eq hθ)

theorem mass_pos {n : ℕ} {θ : ℝ} (hn : 0 < n) (hθ : (↑n + 1) * θ = π)
    (hp : 0 < θ) : 0 < mass n θ := by
  exact sum_pos (fun i hi => amp_pos hθ hp (mem_range.mp hi))
    ⟨0, mem_range.mpr hn⟩

theorem raw_nonneg {n : ℕ} {θ h : ℝ} (hn : 0 < n) (hθ : (↑n + 1) * θ = π)
    (hp : 0 < θ) (ht : θ ≤ h) (hu : h ≤ π) (z : ℕ × ℕ) (hz : z ∈ nodes n) :
    0 ≤ rawWeight n θ h z := by
  obtain ⟨hk, hi⟩ := mem_product.mp hz
  have hk' := mem_range.mp hk
  have hab (j : ℕ) (hj : 0 < j) (hj' : j ≤ n) : 0 ≤ amp θ j := by
    cases j with
    | zero => omega
    | succ j => exact (amp_pos hθ hp (show j < n by omega)).le
  apply mul_nonneg _ (amp_pos hθ hp (mem_range.mp hi)).le
  unfold edge
  split
  · exact hab 1 (by omega) hn
  split
  · exact hab n hn le_rfl
  exact mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi hp.le hu ht)))
    (hab _ (by omega) (by omega))

def coeff (n : ℕ) (θ h m : ℝ) (z : ℕ × ℕ) : ℂ :=
  ((rawWeight n θ h z / budget n θ h : ℝ) : ℂ) * phase (freq z) (-m)

theorem unit_budget {n : ℕ} {θ h : ℝ} (m : ℝ) (hn : 0 < n) (hθ : (↑n + 1) * θ = π)
    (hp : 0 < θ) (ht : θ ≤ h) (hu : h ≤ π) (hc : cos h < 1) :
    ∑ z ∈ nodes n, ‖coeff n θ h m z‖ = 1 := by
  have hd : 0 < budget n θ h := mul_pos (mul_pos (by norm_num) (sub_pos.mpr hc))
    (pow_pos (mass_pos hn hθ hp) 2)
  calc
    _ = ∑ z ∈ nodes n, rawWeight n θ h z / budget n θ h := by
      refine sum_congr rfl fun z hz => ?_
      rw [coeff, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (raw_nonneg hn hθ hp ht hu z hz) hd.le)]
    _ = 1 := by rw [← sum_div, raw_mass n θ h hθ, div_self hd.ne']

def lag (X : ℕ) (z : ℕ × ℕ) : ℝ := 2 * π * freq z / log X

theorem synthesis (n X a : ℕ) (θ h m H : ℝ) (hθ : (↑n + 1) * θ = π) :
    response (nodes n) (coeff n θ h m) (fun z => H + lag X z) (fun _ => H) a =
      let x := 2 * π * coord X a - m
      (cos x - cos h) / (1 - cos h) * ‖wave n θ x / (mass n θ : ℂ)‖ ^ 2 := by
  let x := 2 * π * coord X a - m
  have he (z : ℕ × ℕ) : phase (freq z) (-m) * phase (log a) (H + lag X z - H) =
      phase (freq z) x := by
    unfold phase
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    unfold lag x coord
    rw [show freq z * -m + log a * (H + 2 * π * freq z / log X - H) =
      freq z * (2 * π * (log a / log X) - m) by ring]
  have hm : mix (nodes n) (coeff n θ h m)
      (fun z => phase (log a) (H + lag X z - H)) =
      ((2 * (cos x - cos h) * ‖wave n θ x‖ ^ 2 / budget n θ h : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, ← raw_transform n θ h x hθ, sum_div]
    unfold mix
    refine sum_congr rfl fun z _ => ?_
    rw [coeff, mul_assoc, he, Complex.ofReal_div, div_mul_eq_mul_div]
  unfold response
  rw [hm, Complex.ofReal_re]
  dsimp only
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    div_pow, sq_abs]
  unfold budget x
  rw [div_mul_div_comm, mul_assoc (2 : ℝ), mul_assoc (2 : ℝ) (1 - cos h)]
  exact mul_div_mul_left _ _ (show (2 : ℝ) ≠ 0 by norm_num)

theorem dyadic_synthesis (n X a : ℕ) (θ H : ℝ) (hθ : (↑n + 1) * θ = π) :
    let l := coord X (X+2)
    let r := coord X (2*X+3)
    let m := π * (l+r)
    response (nodes n) (coeff n θ (π * (r-l)) m) (fun z => H + lag X z)
      (fun _ => H) a =
        window X a * ‖wave n θ (2 * π * coord X a - m) / (mass n θ : ℂ)‖ ^ 2 := by
  intro l r m
  rw [synthesis n X a θ (π * (r-l)) m H hθ]
  dsimp only
  rw [show 2 * π * coord X a - m = π * (2 * coord X a - (l+r)) by unfold m; ring]
  rfl

/--
info: 'RiemannResearch.Analysis.DyadicSineTaper.flux_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flux_step

/--
info: 'RiemannResearch.Analysis.DyadicSineTaper.edge_transform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edge_transform

/--
info: 'RiemannResearch.Analysis.DyadicSineTaper.raw_transform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms raw_transform

/--
info: 'RiemannResearch.Analysis.DyadicSineTaper.raw_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms raw_mass

/--
info: 'RiemannResearch.Analysis.DyadicSineTaper.amp_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms amp_pos

/--
info: 'RiemannResearch.Analysis.DyadicSineTaper.mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mass_pos

/--
info: 'RiemannResearch.Analysis.DyadicSineTaper.raw_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms raw_nonneg

/--
info: 'RiemannResearch.Analysis.DyadicSineTaper.unit_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unit_budget

/--
info: 'RiemannResearch.Analysis.DyadicSineTaper.synthesis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms synthesis

/--
info: 'RiemannResearch.Analysis.DyadicSineTaper.dyadic_synthesis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_synthesis

end RiemannResearch.Analysis.DyadicSineTaper
