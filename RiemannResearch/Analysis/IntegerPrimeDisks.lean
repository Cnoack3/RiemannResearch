/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.RationalZeroFreeDisks
import Mathlib.Analysis.Complex.Basic

/-!
# Real integer centers for testing the right half of the critical strip

The disk with center σ and radius σ−1 / 2 is tangent to the critical line.
Its squared membership inequality captures every fixed zero to the right
once σ exceeds a completely explicit threshold. It suffices to test a
cofinal sequence of the integer centers σ=2,3,…
-/

noncomputable section
open Metric Set Zeta23
namespace RiemannResearch.Analysis.IntegerPrimeDisks

open RiemannResearch.RH.RationalZeroFreeDisks

def center (n : ℕ) : ℝ := n+2
def radius (n : ℕ) : ℝ := center n-1 / 2

theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius center
  linarith only [Nat.cast_nonneg (α:=ℝ) n]

def DiskSafe (n : ℕ) : Prop :=
  ∀ z : ℂ, IsNontrivialZero z → z ∉ ball (center n : ℂ) (radius n)

/-- The height and horizontal mark determine the exact first disk that can see a zero. -/
theorem mem_tangent_ball (n : ℕ) (z : ℂ) :
    z ∈ ball (center n : ℂ) (radius n) ↔
      (z.re-1 / 2)^2+z.im^2 < 2*radius n*(z.re-1 / 2) := by
  rw [mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (radius_pos n).le,
    Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  unfold radius
  constructor <;> intro h <;> nlinarith only [h]

theorem mem_tangent_ball_iff_threshold {z : ℂ} (hz : 1 / 2 < z.re) (n : ℕ) :
    z ∈ ball (center n : ℂ) (radius n) ↔
      ((z.re-1 / 2)^2+z.im^2)/(2*(z.re-1 / 2)) < radius n := by
  rw [mem_tangent_ball,div_lt_iff₀ (mul_pos (by norm_num : 0 < (2:ℝ)) (sub_pos.mpr hz))]
  constructor <;> intro h <;> linarith only [h]

theorem re_gt_half_of_mem {n : ℕ} {z : ℂ}
    (hz : z ∈ ball (center n : ℂ) (radius n)) : 1 / 2 < z.re := by
  have h := (mem_tangent_ball n z).1 hz
  by_contra! hn
  have hh := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (radius_pos n).le) (sub_nonpos.mpr hn)
  nlinarith only [h,hh,sq_nonneg (z.re-1 / 2),sq_nonneg z.im]

/-- Cofinal radii at integer real centers cover the entire half-plane Re(s)>1 / 2. -/
theorem cofinal_integer_disks_iff_RH :
    (∀ n₀ : ℕ, ∃ n ≥ n₀, DiskSafe n) ↔ RiemannHypothesis := by
  have hrh : RiemannHypothesis ↔ ∀ z : ℂ, IsNontrivialZero z → z.re ≤ 1 / 2 := by
    simpa only [show (1-(1 / 2):ℝ) = 1 / 2 by norm_num] using
      riemannHypothesis_iff_half_disks.trans (rationalDiskBound_iff (by norm_num : 0 ≤ (1 / 2:ℝ)))
  rw [hrh]
  constructor
  · intro h z hz
    by_contra! hright
    obtain ⟨N,hN⟩ := exists_nat_gt (((z.re-1 / 2)^2+z.im^2)/(2*(z.re-1 / 2)))
    obtain ⟨n,hn,hs⟩ := h N
    have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    apply hs z hz
    apply (mem_tangent_ball_iff_threshold hright n).2
    unfold radius center
    linarith only [hN,hn']
  · intro h n₀
    refine ⟨n₀,le_rfl,?_⟩
    intro z hz hmem
    exact (not_lt_of_ge (h z hz)) (re_gt_half_of_mem hmem)

/--
info: 'RiemannResearch.Analysis.IntegerPrimeDisks.cofinal_integer_disks_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_integer_disks_iff_RH

end RiemannResearch.Analysis.IntegerPrimeDisks
