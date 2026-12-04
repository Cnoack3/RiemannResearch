/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.IntegerPrimeDisks
import RiemannResearch.Analysis.FactorialPrimeMoments
import RiemannResearch.RH.XiTaylorCoefficientRadius
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A real Euler-series coefficient criterion for the Riemann hypothesis

For σ=n+2 and αₖ=1/(σ−1)^(k+1) − ∑ Λ(v)(log v)^k/(k! v^σ), the open disk
tangent to the critical line is zero-free exactly when the inverse convergence
radius of these coefficients is at most 1/(σ−1/2). A cofinal subsequence of
integer real centers suffices. Every term of αₖ uses the absolutely convergent
Euler series at the real center.
-/

noncomputable section
open Metric Filter Set Zeta23 Zeta23.XiPrime
open scoped NNReal ENNReal Topology
namespace RiemannResearch.Analysis.IntegerPrimeMomentCriterion

open IntegerPrimeDisks FactorialPrimeMoments RiemannResearch.RH.RationalZeroFreeDisks

def tangentRadius (n : ℕ) : ℝ≥0 := ⟨radius n,(radius_pos n).le⟩

theorem center_one_lt (n : ℕ) : 1 < (center n : ℂ).re := by
  rw [Complex.ofReal_re]
  unfold IntegerPrimeDisks.center
  linarith only [Nat.cast_nonneg (α:=ℝ) n]

theorem real_center_dist_sq (n : ℕ) (z : ℂ) :
    (dist z (center n : ℂ))^2 = (center n-z.re)^2+z.im^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
  ring

theorem re_pos_of_interior {n : ℕ} {R : ℝ≥0} (hR : (R : ℝ) ≤ center n)
    {z : ℂ} (hz : z ∈ ball (center n : ℂ) (R : ℝ)) : 0 < z.re := by
  have hd := mem_ball.mp hz
  rw [dist_eq_norm] at hd
  have ha := Complex.abs_re_le_norm (z - (center n : ℂ))
  simp only [Complex.sub_re,Complex.ofReal_re] at ha
  linarith only [(abs_lt.mp (ha.trans_lt hd)).1,hR]

/-- Every smaller closed disk has a Cauchy expansion when the open tangent disk
is zero-free. In the converse, an interior zero contradicts the analytic
extension supplied by any adequate radius of the arithmetic series. -/
theorem disk_zero_free_iff_prime_radius_of_arch (n : ℕ) (R : ℝ≥0) (a : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ a (ball (center n : ℂ) (R : ℝ)))
    (hs : HasFPowerSeriesAt (fun z => logDeriv xi z - a z)
      (series (center n : ℂ)) (center n : ℂ)) :
    (∀ z : ℂ, IsNontrivialZero z → z ∉ ball (center n : ℂ) (R : ℝ)) ↔
      (R : ℝ≥0∞) ≤ (series (center n : ℂ)).radius := by
  let c : ℂ := (center n : ℂ)
  let p := series c
  have hcenter : 1 < c.re := center_one_lt n
  have hseries : HasFPowerSeriesAt (fun z => logDeriv xi z - a z) p c := hs
  constructor
  · intro hs
    by_contra! h
    obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hpos : 0 < r := by
      exact_mod_cast (show (0 : ℝ≥0∞) < r from bot_le.trans_lt hr)
    have hrr : (r : ℝ) < (R : ℝ) := by exact_mod_cast hr'
    have hd : DifferentiableOn ℂ (fun z => logDeriv xi z - a z) (closedBall c (r : ℝ)) := by
      intro z hz
      have hi : z ∈ ball (center n : ℂ) (R : ℝ) :=
        mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hrr)
      have hxi := (xi_logDerivative_analyticAt_iff z).mpr (fun hzero => hs z hzero hi)
      exact (hxi.sub (ha z hi)).differentiableAt.differentiableWithinAt
    have hball := hd.hasFPowerSeriesOnBall hpos
    have he := hball.hasFPowerSeriesAt.eq_formalMultilinearSeries hseries
    have hl := hball.r_le
    rw [he] at hl
    exact hr.not_ge hl
  · intro h z hz hin
    change (R : ℝ≥0∞) ≤ p.radius at h
    have hpos : 0 < (R : ℝ) := dist_nonneg.trans_lt (mem_ball.mp hin)
    have hn : (0 : ℝ≥0∞) < R := by exact_mod_cast hpos
    have hp := hn.trans_le h
    let g : ℂ → ℂ := fun w => p.sum (w-c)
    have hg : HasFPowerSeriesOnBall g p c p.radius := by
      refine ⟨le_rfl,hp,?_⟩
      intro y hy
      simpa [g,add_comm] using (p.hasFPowerSeriesOnBall hp).hasSum hy
    have hloc : (fun z => logDeriv xi z - a z) =ᶠ[𝓝 c] g := by
      filter_upwards [hasFPowerSeriesAt_iff'.mp hseries,
        hasFPowerSeriesAt_iff'.mp hg.hasFPowerSeriesAt] with w hw hw'
      exact hw.unique hw'
    have hga : AnalyticOnNhd ℂ g (ball c (R : ℝ)) := by
      intro w hw
      apply hg.analyticAt_of_mem
      have hw' : w ∈ eball c (R : ℝ≥0∞) := by rwa [eball_coe]
      exact lt_of_lt_of_le hw' h
    have haut : AnalyticOnNhd ℂ (fun w => g w + a w) (ball c (R : ℝ)) := by
      intro w hw
      exact (hga w hw).add (ha w hw)
    have hsame : logDeriv xi =ᶠ[𝓝 c] fun w => g w + a w := by
      filter_upwards [hloc] with w hw
      rw [← hw]
      simp
    have hc : xi c ≠ 0 := by
      intro he
      have hzc := (ZeroFree.xi_eq_zero_iff c).mp he
      linarith only [hcenter,hzc.2.2]
    exact xi_zero_free_of_analytic_extension hpos hc haut hsame hin hz

theorem disk_zero_free_iff_prime_radius (n : ℕ) (R : ℝ≥0) (hR : (R : ℝ) ≤ center n) :
    (∀ z : ℂ, IsNontrivialZero z → z ∉ ball (center n : ℂ) (R : ℝ)) ↔
      (R : ℝ≥0∞) ≤ (series (center n : ℂ)).radius :=
  disk_zero_free_iff_prime_radius_of_arch n R arch
    (fun _ hz => arch_analyticAt (re_pos_of_interior hR hz))
    (regularized_series_at (center_one_lt n))

theorem diskSafe_iff_prime_radius (n : ℕ) :
    DiskSafe n ↔ (tangentRadius n : ℝ≥0∞) ≤ (series (center n : ℂ)).radius :=
  disk_zero_free_iff_prime_radius n (tangentRadius n)
    (by change center n - 1/2 ≤ center n; linarith)

theorem diskSafe_iff_factorial_prime_growth (n : ℕ) :
    DiskSafe n ↔ rootGrowth (center n : ℂ) ≤ (tangentRadius n : ℝ≥0∞)⁻¹ := by
  rw [diskSafe_iff_prime_radius,rootGrowth_eq]
  exact ENNReal.inv_le_inv.symm

/-- A specified off-line zero forces infinitely many actual Euler coefficient
root tests beyond the RH threshold at each center past its explicit capture
threshold. -/
theorem offLine_frequently_forces_prime_growth {z : ℂ} (hz : IsNontrivialZero z)
    (hright : 1 / 2 < z.re) (n : ℕ)
    (hcap : ((z.re - 1 / 2) ^ 2 + z.im ^ 2) / (2 * (z.re - 1 / 2)) < radius n) :
    ∃ᶠ k : ℕ in atTop, (tangentRadius n : ℝ≥0∞)⁻¹ <
      (↑(‖coefficient (center n : ℂ) k‖₊^(1/(k : ℝ))) : ℝ≥0∞) := by
  have hin := (mem_tangent_ball_iff_threshold hright n).mpr hcap
  have hg : (tangentRadius n : ℝ≥0∞)⁻¹ < rootGrowth (center n : ℂ) := by
    apply lt_of_not_ge
    intro hs
    exact (diskSafe_iff_factorial_prime_growth n).mpr hs z hz hin
  exact frequently_lt_of_lt_limsup (h:=hg)

/-- A direct prime-only test for every individual zero, using solely real
integer centers and absolutely convergent von Mangoldt factorial moments. -/
theorem cofinal_factorial_prime_growth_iff_RH :
    (∀ N : ℕ, ∃ n ≥ N, rootGrowth (center n : ℂ) ≤ (tangentRadius n : ℝ≥0∞)⁻¹) ↔
      RiemannHypothesis := by
  simp only [← diskSafe_iff_factorial_prime_growth]
  exact cofinal_integer_disks_iff_RH

/-- The same equivalence written entirely in real Euler coefficients. -/
theorem cofinal_real_factorial_prime_growth_iff_RH :
    (∀ N : ℕ, ∃ n ≥ N,
      limsup (fun k : ℕ => (↑(‖realCoefficient (center n) k‖₊^(1/(k : ℝ))) : ℝ≥0∞)) atTop ≤
        (tangentRadius n : ℝ≥0∞)⁻¹) ↔ RiemannHypothesis := by
  simpa only [← rootGrowth_ofReal] using cofinal_factorial_prime_growth_iff_RH

/--
info: 'RiemannResearch.Analysis.IntegerPrimeMomentCriterion.cofinal_factorial_prime_growth_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_factorial_prime_growth_iff_RH

end RiemannResearch.Analysis.IntegerPrimeMomentCriterion

namespace RiemannResearch.Analysis.FiniteHeightPrimeMomentBounds

open IntegerPrimeDisks FactorialPrimeMoments IntegerPrimeMomentCriterion

/-- A finite right-edge bound, uniform through H, controls every Taylor
coefficient at an integer center by a single explicit disk. -/
theorem factorial_growth_of_height_strip (n : ℕ) {H B : ℝ} (hH : 0 ≤ H)
    (hstrip : ∀ z : ℂ, IsNontrivialZero z → |z.im| ≤ H → z.re ≤ B)
    (R : ℝ≥0) (hRc : (R : ℝ) ≤ center n) (hRB : (R : ℝ) ≤ center n-B)
    (htail : (R : ℝ)^2 ≤ (center n-1)^2+H^2) :
    rootGrowth (center n : ℂ) ≤ (R : ℝ≥0∞)⁻¹ := by
  rw [rootGrowth_eq]
  apply ENNReal.inv_le_inv.mpr
  apply (disk_zero_free_iff_prime_radius n R hRc).mp
  intro z hz hin
  have hdist := (sq_lt_sq₀ dist_nonneg R.property).mpr (mem_ball.mp hin)
  rw [real_center_dist_sq] at hdist
  by_cases hlow : |z.im| ≤ H
  · have hr : (R : ℝ) ≤ center n-z.re := by linarith only [hRB,hstrip z hz hlow]
    have hsq := pow_le_pow_left₀ R.property hr 2
    nlinarith only [hdist,hsq,sq_nonneg z.im]
  · have him := pow_le_pow_left₀ hH (le_of_not_ge hlow) 2
    rw [sq_abs] at him
    have hs : 0 ≤ center n-1 := by
      have h := center_one_lt n
      rw [Complex.ofReal_re] at h
      linarith
    have hr := pow_le_pow_left₀ hs (by linarith only [hz.2.2] : center n-1 ≤ center n-z.re) 2
    exact hdist.not_ge (htail.trans (add_le_add hr him))

/-- A line certificate through height H controls all integer centers
σ ≤ H²+3/4 at the exact RH tangent threshold. -/
theorem factorial_growth_of_height_square (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hline : ∀ z : ℂ, IsNontrivialZero z → |z.im| ≤ H → z.re ≤ 1/2)
    (hcenter : center n ≤ H^2+3/4) :
    rootGrowth (center n : ℂ) ≤ (tangentRadius n : ℝ≥0∞)⁻¹ := by
  apply factorial_growth_of_height_strip n (B:=1/2) hH hline (tangentRadius n)
    (by change center n-1/2 ≤ center n; linarith) (by rfl)
  change (center n-1/2)^2 ≤ (center n-1)^2+H^2
  nlinarith only [hcenter]

end RiemannResearch.Analysis.FiniteHeightPrimeMomentBounds
