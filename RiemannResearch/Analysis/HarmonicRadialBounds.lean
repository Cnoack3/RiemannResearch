/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HarmonicCentralDiagonal
import RiemannResearch.Analysis.HarmonicCentralLimit
import RiemannResearch.Analysis.HarmonicHeightBlocks
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A free radial split for circle harmonics

Source: the Compact Orbit harmonic band question. Use the proved Ingham
curve on the whole radial interval. The same mesh controls the squared
central diagonal and the unsigned outer sum, at different exponents.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology NNReal
namespace RiemannResearch.Analysis.HorizontalTransferDensity
open ActualZeroOrdinate HorizontalBlocks

/-- The first-moment and second-moment budgets share this finite mesh.
The coefficients c and R are the frequency slope and total growth exponent. -/
theorem radial_exponential_budget {a b c R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (hc : 0 ≤ c) (hc' : c ≤ 4)
    (hR : ∀ y ∈ Icc a b, 3 * y / (1 + y) + c * (1 / 2 - y) ≤ R)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ V : ℝ, V ≤ (c + ε/8) * Real.log X →
      realSum X (fun ρ => if radialCoordinate ρ ∈ Icc a b then
        Real.exp (V * |ρ.re - 1/2|) else 0) ≤ C * Real.exp ((R + ε) * Real.log X) := by
  classical
  let h := ε/8
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨n,p,hp,hm⟩ := right_mesh hab hh
  choose C hC hcnt using fun i => fixed_radial_count_ingham_nonneg
    (y := p i) ⟨ha.trans (hp i).1, (hp i).2.trans hb⟩ hh
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  filter_upwards [eventually_all.mpr hcnt, eventually_ge_atTop (1:ℝ)] with X hu ht V hv
  have hL := Real.log_nonneg ht
  let W (i : Fin (n+1)) := Real.exp ((c*(1/2-p i) + 5*h)*Real.log X)
  let I (ρ : ℂ) (i : Fin (n+1)) := if radialCoordinate ρ ≤ p i then (1:ℝ) else 0
  calc
    _ ≤ realSum X (fun ρ => ∑ i, I ρ i * W i) := by
      apply realSum_mono
      intro ρ hρ
      have hpos (i : Fin (n+1)) : 0 ≤ I ρ i * W i := by
        unfold I W
        split <;> positivity
      split
      · next hy =>
        obtain ⟨i,hi,hi'⟩ := hm _ hy
        have hd := abs_nonneg (ρ.re-1/2)
        have hd' := (displacement_lt_half hρ).le
        have h1 : c * |ρ.re-1/2| ≤ c*(1/2-p i) + 4*h := by
          unfold radialCoordinate at hi'
          linarith only [mul_le_mul_of_nonneg_left hi' hc, mul_le_mul_of_nonneg_right hc' hh.le]
        have h2 : (c+h)*|ρ.re-1/2| ≤ c*(1/2-p i) + 5*h := by
          linarith only [h1, mul_le_mul_of_nonneg_left hd' hh.le,hh]
        have h3 := (mul_le_mul_of_nonneg_right hv hd)
        change V * _ ≤ (c+h)*Real.log X*_ at h3
        have he' : V * |ρ.re-1/2| ≤ (c*(1/2-p i) + 5*h)*Real.log X := by
          linarith only [h3, mul_le_mul_of_nonneg_right h2 hL]
        refine (Real.exp_le_exp.mpr he').trans ?_
        exact (show W i ≤ I ρ i * W i by simp [I,hi]).trans
          (Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i))
      · exact Finset.sum_nonneg (fun i _ => hpos i)
    _ = ∑ i, radialCount X (p i) * W i := by
      simp only [radialCount, realSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ρ _ => (mul_assoc _ (I ρ i) (W i)).symm
    _ ≤ ∑ i, C i * Real.exp ((R+ε)*Real.log X) := by
      apply Finset.sum_le_sum
      intro i _
      refine (mul_le_mul_of_nonneg_right (hu i) (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add, ← add_mul]
      apply mul_le_mul_of_nonneg_left _ (hC i)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ hL
      unfold h
      linarith only [he, hR (p i) (hp i)]
    _ = _ := (Finset.sum_mul ..).symm

/-- Dimension cost for truncating the central sum at radial coordinate b. -/
def radialDimension (b : ℝ) : ℝ := 1 - 4*b + 3*b/(1+b)

theorem radialDimension_bounds {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) (1 / 2)) :
    0 ≤ radialDimension b ∧ radialDimension b < 1 := by
  have hp : 0 < 1+b := by linarith [hb.1]
  unfold radialDimension
  constructor
  · rw [← neg_le_iff_add_nonneg, neg_le, le_div_iff₀ hp]
    nlinarith only [hb.1,hb.2]
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hp]
    nlinarith only [hb.1]

theorem radial_saving {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) (1 / 2)) :
    DiagonalSaving b tilted ⟨radialDimension b,(radialDimension_bounds hb).1⟩ := by
  intro δ hδ
  change δ < 1 - radialDimension b at hδ
  let ε := 1 - radialDimension b - δ
  have he : 0 < ε := sub_pos.mpr hδ
  have hR (y) (hy : y ∈ Icc b (1/2 : ℝ)) :
      3*y/(1+y) + 4*(1/2-y) ≤ 1 + radialDimension b := by
    have h1 : 0 < 1+y := by linarith [hb.1, hy.1]
    have h2 : 0 < 1+b := by linarith [hb.1]
    have h3 : 3*y/(1+y) - 3*b/(1+b) = 3*(y-b)/((1+y)*(1+b)) := by field_simp; ring
    have h4 : 3*(y-b)/((1+y)*(1+b)) ≤ 4*(y-b) := by
      apply (div_le_iff₀ (mul_pos h1 h2)).mpr
      have h5 : 1 ≤ (1+y)*(1+b) := one_le_mul_of_one_le_of_one_le
        (by linarith [hy.1,hb.1]) (by linarith [hb.1])
      linarith only [mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4*(y-b) by linarith [hy.1]),hy.1]
    unfold radialDimension
    linarith only [h3,h4]
  obtain ⟨C,hC,h⟩ := radial_exponential_budget hb.1.le hb.2 le_rfl
    (by norm_num : (0:ℝ) ≤ 4) le_rfl hR he
  refine ⟨C,hC,?_⟩
  filter_upwards [h,grid_slope (ε/16) (by positivity), eventually_gt_atTop (0:ℝ)] with X hu hg hx
  have hv := hu (2*(bandTop X + 2)) (by linarith only [hg])
  apply (div_le_iff₀ (sq_pos_of_pos hx)).mpr
  calc
    _ ≤ _ := (show diagonal b tilted X (bandTop X+2) ≤ _ from
      le_trans (by
        apply realSum_mono
        intro ρ _
        have hρ : radialCoordinate ρ ≤ 1/2 := sub_le_self _ (abs_nonneg _)
        simp only [mem_Icc, hρ, and_true]
        simp [tilted]) hv)
    _ = _ := by
      rw [Real.rpow_def_of_pos hx, show (1 + radialDimension b + ε) * Real.log X =
        Real.log X * (-δ) + (Real.log X + Real.log X) by unfold ε; ring,
        Real.exp_add, Real.exp_add, Real.exp_log hx]
      ring

/--
info: 'RiemannResearch.Analysis.HorizontalTransferDensity.radial_exponential_budget'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms radial_exponential_budget

/--
info: 'RiemannResearch.Analysis.HorizontalTransferDensity.radial_saving'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms radial_saving

end RiemannResearch.Analysis.HorizontalTransferDensity
