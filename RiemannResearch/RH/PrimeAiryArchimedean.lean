/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeMomentBlocks
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.Series
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The archimedean correction on the prime-moment disks

The pole at the origin cancels before applying the digamma partial fractions.
The bound is uniform both in the Taylor order and in the choice of radius
strictly below the center. No information on the zeta zeros is used.
-/

noncomputable section
open Filter Metric Set Zeta23
open scoped Topology
open RiemannResearch.Analysis.FactorialPrimeMoments
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

private theorem airy_psi_term {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ‖1 / ((n : ℂ) + 1) - 1 / (z + n + 1)‖ ≤
      2 * ‖z‖ / ((n : ℝ) + 1) - 2 * ‖z‖ / ((n : ℝ) + 2) := by
  have hd : (n : ℝ) + 1 ≤ ‖z + n + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.add_re, Complex.one_re, Complex.natCast_re]
    linarith
  have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have hm : z + n + 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hd)
  have he : 1 / ((n : ℂ) + 1) - 1 / (z + n + 1) =
      z / (((n : ℂ) + 1) * (z + n + 1)) := by
    field_simp
    ring
  have hcast : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  rw [he, norm_div, norm_mul, hcast]
  calc
    _ ≤ ‖z‖ / (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hd (by positivity))
    _ ≤ _ := by
      field_simp
      linarith only [mul_nonneg (norm_nonneg z) (Nat.cast_nonneg (α := ℝ) n),
        mul_nonneg (norm_nonneg z) (sq_nonneg (n : ℝ))]

private theorem airy_psi_bound {z : ℂ} (hz : 0 < z.re) (hn : z ∈ Complex.integerComplement) :
    ‖Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z‖ ≤ 2 * ‖z‖ := by
  let f := fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)
  have h (N : ℕ) : ‖∑ n ∈ Finset.range N, f n‖ ≤
      2 * ‖z‖ - 2 * ‖z‖ / ((N : ℝ) + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, show (N : ℝ) + 1 + 1 = N + 2 by ring]
      refine (norm_add_le _ _).trans ((add_le_add ih (airy_psi_term hz N)).trans_eq ?_)
      ring
  apply le_of_tendsto (DigammaSeries.hasSum_digamma_series hn).tendsto_sum_nat.norm
  exact Eventually.of_forall fun N => (h N).trans (sub_le_self _ (by positivity))

private theorem airy_arch_nonreal {w : ℂ} (hw : 0 < w.re) (hi : w.im ≠ 0) :
    ‖arch w‖ ≤ ‖w‖ / 2 + 2 := by
  have hn : w / 2 ∈ Complex.integerComplement := by
    rintro ⟨m, hm⟩
    have h := congrArg Complex.im hm
    rw [Complex.intCast_im, Complex.div_ofNat_im] at h
    exact hi (by linarith)
  have hz : 0 < (w / 2).re := by rw [Complex.div_ofNat_re]; positivity
  have hp := airy_psi_bound hz hn
  rw [norm_div, Complex.norm_ofNat] at hp
  have hc : ‖(Real.eulerMascheroniConstant : ℂ) + (Real.log Real.pi : ℂ)‖ ≤ 4 := by
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    have hπ := Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
    have hsum : 0 ≤ Real.eulerMascheroniConstant + Real.log Real.pi := by
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    rw [abs_of_nonneg hsum]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds,
      Real.log_le_sub_one_of_pos Real.pi_pos, Real.pi_lt_four]
  have he : arch w = (Complex.digamma (w / 2) + (Real.eulerMascheroniConstant : ℂ) +
      1 / (w / 2) - ((Real.eulerMascheroniConstant : ℂ) + (Real.log Real.pi : ℂ))) / 2 := by
    rw [arch, Zeta23.RvM.logDeriv_Gammaℝ hw, div_div_eq_mul_div]
    ring
  rw [he, norm_div, Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  linarith only [hp, hc]

/-- Extend the estimate over the positive real axis by continuity. -/
theorem airy_arch_norm {w : ℂ} (hw : 0 < w.re) : ‖arch w‖ ≤ ‖w‖ / 2 + 2 := by
  by_cases hi : w.im = 0
  · let u := fun t : ℝ => w + (t : ℂ) * Complex.I
    have hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      have h : Continuous u := by unfold u; fun_prop
      have h0 : ContinuousWithinAt u (Ioi 0) 0 := h.continuousWithinAt
      simpa [u] using h0.tendsto
    have ha := (arch_analyticAt hw).continuousAt.tendsto.comp hu
    refine le_of_tendsto_of_tendsto ha.norm
      ((hu.norm.div_const 2).add_const 2) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    exact airy_arch_nonreal (w := u t) (by simpa [u] using hw) (by simp [u, hi, ht'.ne'])
  · exact airy_arch_nonreal hw hi

/-- Explicit Cauchy bound for the correction to the normalized coefficient. -/
theorem airy_arch_iterated {s : ℕ} (hs : 3 ≤ s) {R : ℝ} (hR : 0 < R)
    (hRs : R < s) (k : ℕ) :
    ‖iteratedDeriv k arch (s : ℂ) / (k.factorial : ℂ) * (R : ℂ) ^ (k + 1)‖ ≤
      2 * (s : ℝ) ^ 2 := by
  have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hre (w : ℂ) (hw : w ∈ closedBall (s : ℂ) R) : 0 < w.re := by
    have hd := mem_closedBall.mp hw
    rw [dist_eq_norm] at hd
    have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hd)).1
    rw [Complex.sub_re, Complex.natCast_re] at hh
    linarith
  have ha : AnalyticOnNhd ℂ arch (closedBall (s : ℂ) R) :=
    fun w hw => arch_analyticAt (hre w hw)
  have hb (w : ℂ) (hw : w ∈ sphere (s : ℂ) R) : ‖arch w‖ ≤ 2 * (s : ℝ) := by
    have hd := mem_sphere.mp hw
    rw [dist_eq_norm] at hd
    have hh := norm_sub_norm_le w (s : ℂ)
    rw [hd, Complex.norm_natCast] at hh
    refine (airy_arch_norm (hre w (sphere_subset_closedBall hw))).trans ?_
    linarith
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR
    (ha.differentiableOn.diffContOnCl_ball (by exact Set.Subset.rfl)) hb
  have hk : 0 < (k.factorial : ℝ) := by positivity
  simp only [norm_mul, norm_pow, norm_div, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hk.le)
    (pow_nonneg hR.le _)).trans ?_
  calc
    _ = 2 * (s : ℝ) * R := by field_simp; ring
    _ ≤ 2 * (s : ℝ) ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hRs.le (by positivity)

end RiemannResearch.RH.Burnol.PrimeAiryGrid
