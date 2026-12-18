/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryXi
import RiemannResearch.RH.PrimeAiryArchimedean
import RiemannResearch.RH.PrimeAiryCorrections
import RiemannResearch.Analysis.LiCriterionImport.FunctionsOfOneComplexVariable.BorelCaratheodory
import RiemannResearch.Analysis.PrimeMomentBlocks
import RiemannResearch.RH.LegalTailPrimeMoments
import RiemannResearch.RH.XiLogDerivativeDisk

/-!
# Simultaneous control of the regular part

The Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/deficit.html#stride.
Use the positive real part of the xi logarithmic derivative on the whole
right half-plane under RH. Borel–Carathéodory on a slightly larger disk
makes the Cauchy constant polynomial in the center. This argument controls
every positive derivative order at once, with no zero-spacing input.
-/

noncomputable section
open Filter Metric Set Zeta23 Zeta23.XiPrime LZCBorelCaratheodory
open RiemannResearch.Analysis.FactorialPrimeMoments
open RiemannResearch.Analysis.FactorialPrimeMomentTail
open RiemannResearch.Analysis.FinitePrimeMomentCriterion
open RiemannResearch.RH.RationalZeroFreeDisks
open RiemannResearch.RH.Burnol.PrimeMomentCapacity

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

private theorem halfplane_analytic (hRH : RiemannHypothesis) {z : ℂ} (hz : 1 / 2 < z.re) :
    AnalyticAt ℂ (logDeriv xi) z := by
  apply (xi_logDerivative_analyticAt_iff z).mpr
  intro h
  exact hz.ne' (RH_implies_on_line hRH h)

theorem radius_buffer {s : ℕ} (hs : 3 ≤ s) :
    testRadius s + 1 / (16 * (s:ℝ)) < (s:ℝ) - 1/2 := by
  have h : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hr := airy_radius_bounds hs
  have hq : testRadius s ^ 2 = (s:ℝ)^2 - s := Real.sq_sqrt (by nlinarith)
  have hm := mul_le_mul_of_nonneg_right (show (s:ℝ)-1/2 + testRadius s ≤ 2*s by linarith)
    (sub_nonneg.mpr hr.2.le)
  have h1 : 1 / (16 * (s:ℝ)) < (s:ℝ)-1/2-testRadius s := by
    rw [div_lt_iff₀ (by positivity : 0 < 16 * (s:ℝ))]
    nlinarith only [hm, hq]
  linarith

theorem xi_circle_variation (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s)
    {w : ℂ} (hw : w ∈ closedBall (s:ℂ) (testRadius s)) :
    ‖logDeriv xi (s:ℂ) - logDeriv xi w‖ ≤ 16 * (s:ℝ)^2 * Real.log s := by
  let r := testRadius s
  let R := r + 1 / (16 * (s:ℝ))
  let g := fun z : ℂ => logDeriv xi (s:ℂ) - logDeriv xi ((s:ℂ)+z)
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0:ℝ) < s := by linarith
  have hr : 0 < r := (airy_radius_bounds hs).1
  have hd : r < R := lt_add_of_pos_right _ (by positivity)
  have hR : 0 < R := hr.trans hd
  have hre (z : ℂ) (hz : ‖z‖ ≤ R) : 1/2 < ((s:ℂ)+z).re := by
    rw [Complex.add_re, Complex.natCast_re]
    have ha : R < (s:ℝ)-1/2 := radius_buffer hs
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1, ha]
  have ha (z : ℂ) (hz : ‖z‖ ≤ R) : DifferentiableAt ℂ g z := by
    exact (differentiableAt_const _).sub ((halfplane_analytic hRH (hre z hz)).differentiableAt.comp
      z ((differentiableAt_const _).add differentiableAt_id))
  have hb : ∀ v ∈ {x | ∃ ζ : ℂ, ‖ζ‖ = R ∧ x = (g ζ).re}, v ≤ Real.log s / 2 := by
    rintro _ ⟨z, hz, rfl⟩
    have hu := airy_xi_re_upper hs'
    rw [Complex.ofReal_natCast] at hu
    unfold g
    rw [Complex.sub_re]
    exact (sub_le_self _ (airy_xi_re_nonneg hRH (hre z hz.le))).trans hu
  have hsup : boundaryRealSup g R ≤ Real.log s / 2 := by
    apply csSup_le _ hb
    exact ⟨_, (R:ℂ), by simp [abs_of_pos hR], rfl⟩
  have h := borel_caratheodory_point g R r hR hd ha ⟨_, hb⟩ (w - s)
    (by rw [← dist_eq_norm]; exact mem_closedBall.mp hw)
  have gh : g 0 = 0 := by simp [g]
  rw [gh, Complex.zero_re, sub_zero, norm_zero, add_zero] at h
  have hme := h.trans (mul_le_mul_of_nonneg_left hsup
    (div_nonneg (by positivity) (sub_nonneg.mpr hd.le)))
  have hr' : r ≤ s := by have hx : r < (s:ℝ) - 1/2 := (airy_radius_bounds hs).2; linarith
  rw [show g (w-s) = logDeriv xi (s:ℂ) - logDeriv xi w by simp [g],
    show R-r = 1 / (16 * (s:ℝ)) by unfold R; ring] at hme
  refine hme.trans ?_
  calc
    _ = (16 * (s:ℝ) * Real.log s) * r := by field_simp
    _ ≤ (16 * (s:ℝ) * Real.log s) * s := mul_le_mul_of_nonneg_left hr'
      (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
    _ = _ := by ring

theorem xi_cauchy (hRH : RiemannHypothesis) {s k : ℕ} (hs : 3 ≤ s) (hk : 0 < k) :
    ‖iteratedDeriv k (logDeriv xi) (s : ℂ) / (k.factorial : ℂ) *
      (testRadius s : ℂ) ^ (k + 1)‖ ≤ 16 * (s:ℝ)^3 * Real.log s := by
  obtain ⟨hR,hRs⟩ := airy_radius_bounds hs
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have ha : AnalyticOnNhd ℂ (logDeriv xi) (closedBall (s : ℂ) (testRadius s)) := by
    intro z hz
    apply halfplane_analytic hRH
    have hd := mem_closedBall.mp hz
    rw [dist_eq_norm] at hd
    have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hd)).1
    rw [Complex.sub_re, Complex.natCast_re] at hh
    linarith
  let F := (fun _ : ℂ => logDeriv xi (s:ℂ)) - logDeriv xi
  have hF : AnalyticOnNhd ℂ F (closedBall (s:ℂ) (testRadius s)) :=
    fun z hz => analyticAt_const.sub (ha z hz)
  have hb (z : ℂ) (hz : z ∈ sphere (s : ℂ) (testRadius s)) :
      ‖F z‖ ≤ 16 * (s:ℝ)^2 * Real.log s := xi_circle_variation hRH hs (sphere_subset_closedBall hz)
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR
    (hF.differentiableOn.diffContOnCl_ball (by exact Set.Subset.rfl)) hb
  have hct : iteratedDeriv k (fun _ : ℂ => logDeriv xi (s:ℂ)) (s:ℂ) = 0 := by
    rw [iteratedDeriv_const, if_neg hk.ne']
  unfold F at hc
  rw [iteratedDeriv_sub analyticAt_const.contDiffAt
    (ha _ (mem_closedBall_self hR.le)).contDiffAt, hct, zero_sub, norm_neg] at hc
  have hkp : 0 < (k.factorial : ℝ) := by positivity
  simp only [norm_mul, norm_pow, norm_div, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hkp.le)
    (pow_nonneg hR.le _)).trans ?_
  calc
    _ = 16 * (s:ℝ)^2 * Real.log s * testRadius s := by field_simp; ring
    _ ≤ 16 * (s:ℝ)^2 * Real.log s * s := mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
    _ = _ := by ring

/-- Exact normalized derivative identity before bounding either term. -/
theorem full_at_radius {s : ℕ} (hs : 3 ≤ s) (R : ℝ) (k : ℕ) :
    ((-1:ℂ)^k * (fullCoefficient s k:ℂ)) * (R:ℂ)^(k+1) =
    iteratedDeriv k (logDeriv xi) (s : ℂ) / (k.factorial : ℂ) * (R:ℂ)^(k+1) -
    iteratedDeriv k arch (s : ℂ) / (k.factorial : ℂ) * (R:ℂ)^(k+1) := by
  have hsc : 1 < (s:ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < s by omega)
  have hc := (regularized_series_at hsc).analyticAt
  have ha := arch_analyticAt (zero_lt_one.trans hsc)
  have hx : AnalyticAt ℂ (logDeriv xi) (s:ℂ) := by
    rw [show logDeriv xi = fun z => regularized z + arch z by funext z; simp [regularized]]
    exact hc.add ha
  rw [← coefficient_eq_real, ← iterated_regularized hsc,
    show regularized = logDeriv xi - arch from rfl,
    iteratedDeriv_sub hx.contDiffAt ha.contDiffAt, sub_div, sub_mul]

theorem full_cauchy (hRH : RiemannHypothesis) {s k : ℕ} (hs : 3 ≤ s) (hk : 0 < k) :
    |fullCoefficient s k| * testRadius s ^ (k+1) ≤
      16 * (s:ℝ)^3 * Real.log s + 2 * (s:ℝ)^2 := by
  obtain ⟨hR,hRs⟩ := airy_radius_bounds hs
  have h := (norm_sub_le _ _).trans (add_le_add (xi_cauchy hRH hs hk)
    (airy_arch_iterated hs hR (by linarith) k))
  rw [← full_at_radius hs] at h
  simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hR] using h


end RiemannResearch.RH.Burnol.PrimeAiryGrid
