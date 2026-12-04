/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FactorialPrimeMomentTail
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Tactic.Abel

/-!
# Root growth from finite prime-power coefficients

An exponentially small coefficient error with radius at least r preserves
the assertion that a sequence has Cauchy--Hadamard root growth at most 1/r.
This makes the integer-center tangent disk test insensitive to the certified
tail of the universal finite prime cutoff.
-/

noncomputable section
open Filter
open scoped NNReal ENNReal Topology
namespace RiemannResearch.Analysis.FiniteFactorialGrowth

open FactorialPrimeMomentTail

def growth (a : ℕ → ℝ) : ℝ≥0∞ :=
  limsup (fun k : ℕ => (↑(‖a k‖₊^(1/(k:ℝ))) : ℝ≥0∞)) atTop

theorem growth_eq_inv_radius (a : ℕ → ℝ) :
    growth a = (FormalMultilinearSeries.ofScalars ℝ a).radius⁻¹ := by
  rw [FormalMultilinearSeries.radius_inv_eq_limsup]
  have hn (k : ℕ) : ‖FormalMultilinearSeries.ofScalars ℝ a k‖₊ = ‖a k‖₊ := by
    apply NNReal.eq
    exact FormalMultilinearSeries.ofScalars_norm ℝ a k
  simp only [growth,hn]

/-- A geometrically controlled error preserves the entire convergence radius
after clipping both radii at the prescribed value. -/
theorem capped_inverse_growth_eq {a b : ℕ → ℝ} (r : ℝ≥0)
    (he : ∀ k : ℕ, |a k-b k| * (r:ℝ)^k ≤ 1) :
    min (r:ℝ≥0∞) (growth a)⁻¹ = min (r:ℝ≥0∞) (growth b)⁻¹ := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  let q := FormalMultilinearSeries.ofScalars ℝ b
  have hd : (r:ℝ≥0∞) ≤ (p-q).radius := by
    change (r:ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars ℝ a-FormalMultilinearSeries.ofScalars ℝ b).radius
    rw [←FormalMultilinearSeries.ofScalars_sub]
    apply FormalMultilinearSeries.le_radius_of_bound _ 1
    intro k
    simpa only [FormalMultilinearSeries.ofScalars_norm,Pi.sub_apply,Real.norm_eq_abs] using he k
  have hn : (r:ℝ≥0∞) ≤ (-(p-q)).radius := by
    simpa only [FormalMultilinearSeries.radius_neg] using hd
  simp only [growth_eq_inv_radius,inv_inv]
  change min (r:ℝ≥0∞) p.radius = min (r:ℝ≥0∞) q.radius
  apply le_antisymm
  · apply le_min (min_le_left _ _)
    have h := (le_min (min_le_right (r:ℝ≥0∞) p.radius) ((min_le_left _ _).trans hn)).trans
      (FormalMultilinearSeries.min_radius_le_radius_add p (-(p-q)))
    rwa [show p + -(p-q) = q by abel] at h
  · apply le_min (min_le_left _ _)
    have h := (le_min (min_le_right (r:ℝ≥0∞) q.radius) ((min_le_left _ _).trans hd)).trans
      (FormalMultilinearSeries.min_radius_le_radius_add q (p-q))
    rwa [show q + (p-q) = p by abel] at h

/-- The same radius threshold holds for sequences with a geometrically
controlled difference, including when the threshold is the exact radius. -/
theorem growth_threshold_iff {a b : ℕ → ℝ} (r : ℝ≥0)
    (he : ∀ k : ℕ, |a k-b k| * (r:ℝ)^k ≤ 1) :
    growth a ≤ (r:ℝ≥0∞)⁻¹ ↔ growth b ≤ (r:ℝ≥0∞)⁻¹ := by
  have h := capped_inverse_growth_eq r he
  have einv (x : ℝ≥0∞) : x ≤ (r:ℝ≥0∞)⁻¹ ↔ (r:ℝ≥0∞) ≤ x⁻¹ := by
    constructor <;> intro hx <;> simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hx
  rw [einv,einv]
  constructor
  · intro ha
    rw [min_eq_left ha] at h
    exact h.le.trans (min_le_right _ _)
  · intro hb
    rw [min_eq_left hb] at h
    exact h.ge.trans (min_le_right _ _)

/-- A root-growth upper bound is equivalent to a family of ordinary inequalities
at strictly interior rational radii, with integer bounding constants. -/
theorem growth_iff_rational_bounds (a : ℕ → ℝ) (r : ℝ≥0) :
    growth a ≤ (r:ℝ≥0∞)⁻¹ ↔ ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < (r:ℝ) →
      ∃ B : ℕ, ∀ k : ℕ, |a k| * (q:ℝ)^k ≤ (B:ℝ) := by
  rw [growth_eq_inv_radius,ENNReal.inv_le_inv]
  let p := FormalMultilinearSeries.ofScalars ℝ a
  constructor
  · intro h q hq hqr
    let v : ℝ≥0 := ⟨(q:ℝ),hq.le⟩
    have hv : v < r := hqr
    have hv' : (v:ℝ≥0∞) < p.radius := (show (v:ℝ≥0∞) < (r:ℝ≥0∞) by exact_mod_cast hv).trans_le h
    obtain ⟨C,_,hC⟩ := p.norm_mul_pow_le_of_lt_radius hv'
    obtain ⟨B,hB⟩ := exists_nat_ge C
    refine ⟨B,fun k => ?_⟩
    have hvq : (v : ℝ) = (q : ℝ) := rfl
    have hh : ‖p k‖ * (v : ℝ) ^ k ≤ (B : ℝ) := (hC k).trans hB
    rw [hvq] at hh
    simpa only [p,FormalMultilinearSeries.ofScalars_norm,Real.norm_eq_abs] using hh
  · intro h
    by_contra! hr
    obtain ⟨v,hv,hv'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
    have hvr : (v:ℝ) < (r:ℝ) := by exact_mod_cast hv'
    obtain ⟨q,hvq,hqr⟩ := exists_rat_btwn hvr
    have hq := v.property.trans_lt hvq
    obtain ⟨B,hB⟩ := h q hq hqr
    let w : ℝ≥0 := ⟨(q:ℝ),hq.le⟩
    have hw : (w:ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound (B:ℝ) (fun k => by
      have hwq : (w : ℝ) = (q : ℝ) := rfl
      rw [hwq]
      simpa only [p,FormalMultilinearSeries.ofScalars_norm,Real.norm_eq_abs] using hB k)
    have hvw : v < w := hvq
    have hvwe : (v:ℝ≥0∞) < (w:ℝ≥0∞) := by exact_mod_cast hvw
    exact (hv.trans hvwe).not_ge hw

private theorem radius_weight_from_error {E R : ℝ} (hR : 0 < R) (r : ℝ≥0) (hr : (r:ℝ) ≤ R)
    (k : ℕ) (hE : E ≤ 1/R^k) : E*(r:ℝ)^k ≤ 1 := by
  calc
    E * (r : ℝ) ^ k ≤ (1 / R ^ k) * (r : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hE (pow_nonneg r.property k)
    _ ≤ (1 / R ^ k) * R ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.property hr k) (by positivity)
    _ = 1 := div_mul_cancel₀ 1 (pow_pos hR k).ne'

/-- The elementary center-dependent cutoff retains every radius through 2s at
each integer center s≥3, including s=3. -/
theorem center_cutoff_growth_iff {s : ℕ} (hs : 3 ≤ s) (r : ℝ≥0) (hr : (r:ℝ) ≤ 2*(s:ℝ)) :
    growth (fun k => headCoefficient s k (centerCutoff s k)) ≤ (r:ℝ≥0∞)⁻¹ ↔
      growth (fullCoefficient s) ≤ (r:ℝ≥0∞)⁻¹ := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  exact growth_threshold_iff r (fun k => radius_weight_from_error (by positivity) r hr k (centerCutoff_error hs k))

/-- The universal dyadic cutoff controls the coefficient error at any radius up
to 2^(s−2), including the full real-center radius for s≥4. -/
theorem dyadic_error_at_radius {s : ℕ} (hs : 3 ≤ s) (r : ℝ≥0)
    (hr : (r:ℝ) ≤ (2:ℝ)^(s-2)) (k : ℕ) :
    |headCoefficient s k (dyadicCutoff k)-fullCoefficient s k| * (r:ℝ)^k ≤ 1 :=
  radius_weight_from_error (by positivity) r hr k (dyadicCutoff_error hs k)

theorem dyadic_growth_iff {s : ℕ} (hs : 3 ≤ s) (r : ℝ≥0) (hr : (r:ℝ) ≤ (2:ℝ)^(s-2)) :
    growth (fun k => headCoefficient s k (dyadicCutoff k)) ≤ (r:ℝ≥0∞)⁻¹ ↔
      growth (fullCoefficient s) ≤ (r:ℝ≥0∞)⁻¹ :=
  growth_threshold_iff r (dyadic_error_at_radius hs r hr)

theorem nat_le_two_pow_sub_two {s : ℕ} (hs : 4 ≤ s) : s ≤ 2^(s-2) := by
  have h (m : ℕ) : m+4 ≤ 2^(m+2) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [show m.succ+2 = (m+2)+1 by omega,pow_succ]
      omega
  have hm := h (s-4)
  simpa only [show s-4+4=s by omega,show s-4+2=s-2 by omega] using hm

theorem dyadic_clipped_radius_eq {s : ℕ} (hs : 4 ≤ s) :
    min (s:ℝ≥0∞) (growth (fun k => headCoefficient s k (dyadicCutoff k)))⁻¹ =
      min (s:ℝ≥0∞) (growth (fullCoefficient s))⁻¹ := by
  have hr : (s:ℝ) ≤ (2:ℝ)^(s-2) := by exact_mod_cast nat_le_two_pow_sub_two hs
  simpa using
    capped_inverse_growth_eq (s:ℝ≥0) (dyadic_error_at_radius (by omega : 3 ≤ s) (s:ℝ≥0) hr)

/-- Every integer real center from four onward meets the required dyadic
truncation range for the disk tangent to the critical line. -/
theorem dyadic_growth_tangent_iff {s : ℕ} (hs : 4 ≤ s) :
    let r : ℝ≥0 := ⟨(s:ℝ)-1/2,by
      have h : (4:ℝ) ≤ s := by exact_mod_cast hs
      linarith⟩
    growth (fun k => headCoefficient s k (dyadicCutoff k)) ≤ (r:ℝ≥0∞)⁻¹ ↔
      growth (fullCoefficient s) ≤ (r:ℝ≥0∞)⁻¹ := by
  dsimp only
  apply dyadic_growth_iff (by omega : 3 ≤ s)
  have h : (s:ℝ) ≤ (2:ℝ)^(s-2) := by exact_mod_cast nat_le_two_pow_sub_two hs
  change (s:ℝ)-1/2 ≤ (2:ℝ)^(s-2)
  linarith only [h]

/--
info: 'RiemannResearch.Analysis.FiniteFactorialGrowth.dyadic_growth_tangent_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_growth_tangent_iff

end RiemannResearch.Analysis.FiniteFactorialGrowth
