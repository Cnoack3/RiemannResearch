/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.ParetoPrimePalmWindow
import RiemannResearch.RH.ParetoResidueMovingGrowth
import RiemannResearch.RH.ParetoResidueMovingHeightBand
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Moving the center of the prime-period unfolded chart

The microscopic Gram error remains small when the center is sublogarithmic
in the modulus. The separate estimate on the legal feature is uniform at all
heights. The moving center enters only the auxiliary kernel comparison.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace RiemannResearch.RH.Pareto.ResidueMellin
open SpectralObstruction (logPhaseKernel)

/-- For centers of size o(log(N+1)), the original unfolded residue kernel has
the same pointwise limit as at a fixed center. -/
theorem unfoldedResidueKernel_slowCenter_tendsto (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (c : ℕ → ℝ)
    (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((N j : ℝ) + 1)) atTop (𝓝 0))
    (x y : ℝ) :
    Tendsto (fun j => unfoldedResidueKernel (N j) (c j) x y) atTop
      (𝓝 (logPhaseKernel (2 * Real.pi * (x-y)))) := by
  let L := fun j : ℕ => Real.log ((N j : ℝ) + 1)
  let t := fun j : ℕ => fun a : ℝ => c j + 2 * Real.pi * a / L j
  let D := max |2 * Real.pi * x| |2 * Real.pi * y|
  have hD : 0 ≤ D := (abs_nonneg _).trans (le_max_left _ _)
  have hNat : Tendsto (fun j => (N j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => by change (N j : ℝ) ≤ (N j : ℝ) + 1; linarith)
      (tendsto_natCast_atTop_atTop.comp hN)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hNat
  have hDsmall : Tendsto (fun j => D / L j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
  have hB : Tendsto (fun j => criticalHeightConstant * (1 + (|c j| + D)) / L j) atTop (𝓝 0) := by
    have he : (fun j => criticalHeightConstant * (1 + (|c j| + D)) / L j) =
        (fun j => criticalHeightConstant * ((1 + |c j|) / L j + D / L j)) := by
      funext j
      ring
    rw [he]
    simpa only [add_zero, mul_zero] using (hc.add hDsmall).const_mul criticalHeightConstant
  let z := logPhaseKernel (2 * Real.pi * (x-y))
  have hd : Tendsto (fun j => unfoldedResidueKernel (N j) (c j) x y - z) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hB
    filter_upwards [hN.eventually (eventually_gt_atTop 0),
      hL.eventually (eventually_ge_atTop (1 : ℝ))] with j hj hLj
    have hLpos : 0 < L j := lt_of_lt_of_le zero_lt_one hLj
    have ht (a : ℝ) (ha : |2 * Real.pi * a| ≤ D) : |t j a| ≤ |c j| + D := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_div, abs_of_pos hLpos]
      exact (div_le_self (abs_nonneg _) hLj).trans ha
    have he : (t j x - t j y) * L j = 2 * Real.pi * (x-y) := by
      dsimp only [t]
      field_simp [hLpos.ne'] <;> ring
    have hentry := phaseStrippedCross_sub_logPhaseKernel_le (t j x) (t j y) (N j) hj
    change ‖phaseStrippedCross (t j x) (t j y) (N j) -
      logPhaseKernel ((t j x - t j y) * L j)‖ ≤ _ at hentry
    rw [he] at hentry
    exact hentry.trans (div_le_div_of_nonneg_right
      (microscopicCrossBudget_height_le _ _ _ (add_nonneg (abs_nonneg _) hD)
        (ht x (le_max_left _ _)) (ht y (le_max_right _ _))) hLpos.le)
  simpa only [Pi.add_apply, sub_add_cancel, zero_add] using
    hd.add (tendsto_const_nhds (x := z))

/-- Schur subtraction at a moving center in the sublogarithmic-height range.
Identify the resulting limit by the existing fixed-center Palm theorem. -/
theorem unfoldedPalm_diag_slowCenter_tendsto (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (c : ℕ → ℝ)
    (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((N j : ℝ) + 1)) atTop (𝓝 0))
    (x : ℝ) :
    Tendsto (fun j => palmAtOrigin (unfoldedResidueKernel (N j) (c j)) x x) atTop
      (𝓝 ((1 - Real.sinc (Real.pi * x) ^ 2 : ℝ) : ℂ)) := by
  let P := fun u v : ℝ => logPhaseKernel (2 * Real.pi * (u-v))
  have hA (d : ℕ → ℝ) (h : ∀ u v, Tendsto (fun j => unfoldedResidueKernel (N j) (d j) u v)
        atTop (𝓝 (P u v))) :
      Tendsto (fun j => palmAtOrigin (unfoldedResidueKernel (N j) (d j)) x x) atTop
        (𝓝 (palmAtOrigin P x x)) :=
    (h x x).sub (((h x 0).mul (h 0 x)).div (h 0 0) (by simp [P]))
  have hid := tendsto_nhds_unique (hA (fun _ => 0) (unfoldedResidueKernel_tendsto N hN 0))
    (unfoldedResidueKernel_palm_diag_tendsto N hN 0 x)
  rw [← hid]
  exact hA c (unfoldedResidueKernel_slowCenter_tendsto N hN c hc)

/-- The full fixed-window lower threshold persists for sublogarithmic centers. -/
theorem unfoldedPalm_slowCenter_eventually_trace_deficit
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hp : ∀ j, (N j + 1).Prime)
    (c : ℕ → ℝ)
    (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((N j : ℝ) + 1)) atTop (𝓝 0))
    {a b δ : ℝ} (hab : a ≤ b) (hδ : δ < ∫ x in a..b, 1 - Real.sinc (Real.pi * x) ^ 2) :
    ∀ᶠ j in atTop, δ < (∫ x in a..b, (palmAtOrigin (unfoldedResidueKernel (N j) (c j)) x x).re) -
      ∫ x in a..b, ‖actualPrimeUnfoldedFeature (N j + 1) (c j) x‖ ^ 2 :=
  unfoldedPalm_eventually_trace_deficit_of_moving_diag_limit N hN hp c hab
    (fun x => (Complex.continuous_re.tendsto _).comp
      (unfoldedPalm_diag_slowCenter_tendsto N hN c hc x)) hδ

open MellinFrequency (criticalPoint)

/-- Uniform numerator from the empty retained harmonic band at cutoff N. -/
def comparableHeightPalmBound : ℝ := 2 * (1 + criticalTailMass) ^ 2 + 32 + 11

/-- If the center is comparable to the period, the ordinary class diagonal
is uniformly bounded on bounded unfolded windows by a quantity tending to zero. -/
theorem unfoldedOrdinary_comparableCenter_le {N : ℕ} {c x : ℝ} (hN : 2 ≤ N)
    (hc : (N : ℝ) ≤ c ∧ c ≤ 2 * (N : ℝ))
    (hx : |2 * Real.pi * x| ≤ Real.log ((N : ℝ) + 1)) :
    (unfoldedResidueKernel N c x x).re ≤
      comparableHeightPalmBound / Real.log ((N : ℝ) + 1) := by
  let L := Real.log ((N : ℝ) + 1)
  let t := c + 2 * Real.pi * x / L
  have hn : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn0 : 0 < (N : ℝ) := by linarith only [hn]
  have hL : 0 < L := Real.log_pos (by linarith only [hn])
  have hoff : |2 * Real.pi * x / L| ≤ 1 := by
    rw [abs_div, abs_of_pos hL]
    exact (div_le_one hL).mpr hx
  have ht : (N : ℝ) / 2 ≤ t ∧ t ≤ 3 * (N : ℝ) := by
    dsimp only [t]
    constructor <;> linarith only [hc.1, hc.2, (abs_le.mp hoff).1, (abs_le.mp hoff).2, hn]
  have ht0 : 0 ≤ t := by linarith only [ht.1, hn]
  have hs : (N : ℝ) / 2 ≤ ‖criticalPoint t‖ := by
    refine ht.1.trans (le_trans (le_abs_self _) ?_)
    simpa [MellinFrequency.criticalPoint] using (Complex.abs_im_le_norm (criticalPoint t))
  have hprod : 0 < ‖criticalPoint t‖ * ‖criticalPoint t‖ :=
    mul_pos (by linarith only [hs, hn]) (by linarith only [hs, hn])
  have hfrac : 8 * (N : ℝ) ^ 2 / (‖criticalPoint t‖ * ‖criticalPoint t‖) ≤ 32 := by
    apply (div_le_iff₀ hprod).mpr
    have hsq := mul_self_le_mul_self (by positivity : 0 ≤ (N : ℝ) / 2) hs
    nlinarith only [hsq]
  have ht' : ‖criticalPoint t + 1‖ ≤ 2 + 3 * (N : ℝ) := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp [MellinFrequency.criticalPoint, abs_of_nonneg ht0]
    linarith only [ht.2]
  have hmid : (1 + ‖criticalPoint t + 1‖ + ‖criticalPoint t + 1‖) / (N : ℝ) ≤ 11 := by
    apply (div_le_iff₀ hn0).mpr
    linarith only [ht', hn]
  have hraw := classFrequencyKernel_cutoff_band_le t t N 0 (by omega)
  simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, sub_zero] at hraw
  refine (Complex.re_le_norm _).trans ?_
  change ‖phaseStrippedCross t t N‖ ≤ comparableHeightPalmBound / L
  rw [phaseStrippedCross_eq_classFrequencyKernel_div]
  change ‖classFrequencyKernel N t t / (L : ℂ)‖ ≤ _
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  exact div_le_div_of_nonneg_right (hraw.trans (by
    unfold comparableHeightPalmBound
    linarith only [hfrac, hmid])) hL.le

/-- With height comparable to the period, no high harmonic band remains.
The diagonal is O(1/log(N+1)) throughout every bounded unfolded window. -/
theorem unfoldedPalm_comparableCenter_le {N : ℕ} {c x : ℝ} (hN : 2 ≤ N)
    (hc : (N : ℝ) ≤ c ∧ c ≤ 2 * (N : ℝ))
    (hx : |2 * Real.pi * x| ≤ Real.log ((N : ℝ) + 1)) :
    (palmAtOrigin (unfoldedResidueKernel N c) x x).re ≤
      comparableHeightPalmBound / Real.log ((N : ℝ) + 1) :=
  (unfoldedPalm_diag_le_diag N c x).trans (unfoldedOrdinary_comparableCenter_le hN hc hx)

private theorem comparableCenter_log_atTop (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => Real.log ((N j : ℝ) + 1)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun j =>
    show (N j : ℝ) ≤ (N j : ℝ) + 1 by linarith) (tendsto_natCast_atTop_atTop.comp hN))

theorem unfoldedPalm_diag_comparableCenter_tendsto_zero (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (c : ℕ → ℝ) (hc : ∀ᶠ j in atTop, (N j : ℝ) ≤ c j ∧ c j ≤ 2 * (N j : ℝ)) (x : ℝ) :
    Tendsto (fun j => (palmAtOrigin (unfoldedResidueKernel (N j) (c j)) x x).re) atTop (𝓝 0) := by
  have hl := comparableCenter_log_atTop N hN
  refine squeeze_zero' (Eventually.of_forall (fun j => unfoldedPalm_diag_nonneg _ _ _)) ?_
    ((tendsto_const_nhds (x := comparableHeightPalmBound)).div_atTop hl)
  filter_upwards [hc, hN.eventually (eventually_ge_atTop 2),
    hl.eventually (eventually_ge_atTop |2 * Real.pi * x|)] with j hj hn hw
  exact unfoldedPalm_comparableCenter_le hn hj hw

/-- The whole auxiliary trace vanishes when N ≤ c ≤ 2N, including c=N+1=p. -/
theorem unfoldedPalm_trace_comparableCenter_tendsto_zero (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (c : ℕ → ℝ) (hc : ∀ᶠ j in atTop, (N j : ℝ) ≤ c j ∧ c j ≤ 2 * (N j : ℝ))
    (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun j => ∫ x in a..b, (palmAtOrigin (unfoldedResidueKernel (N j) (c j)) x x).re)
      atTop (𝓝 0) := by
  let R := max |a| |b|
  have hl := comparableCenter_log_atTop N hN
  have hu : Tendsto (fun j => comparableHeightPalmBound / Real.log ((N j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_mul] using hu.mul_const |b-a|)
  filter_upwards [hc, hN.eventually (eventually_ge_atTop 2),
    hl.eventually (eventually_ge_atTop (2 * Real.pi * R))] with j hj hn hw
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hab] at hx
  have hax : |x| ≤ R := abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hx.1.le),
      hx.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  have hoff : |2 * Real.pi * x| ≤ Real.log ((N j : ℝ) + 1) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact (mul_le_mul_of_nonneg_left hax (by positivity)).trans hw
  rw [Real.norm_eq_abs, abs_of_nonneg (unfoldedPalm_diag_nonneg _ _ _)]
  exact unfoldedPalm_comparableCenter_le hn hj hoff

/-- In the comparable-height range the two traces both vanish. -/
theorem unfoldedPalm_comparableCenter_trace_deficit_tendsto_zero
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hp : ∀ j, (N j + 1).Prime)
    (c : ℕ → ℝ) (hc : ∀ᶠ j in atTop, (N j : ℝ) ≤ c j ∧ c j ≤ 2 * (N j : ℝ))
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun j =>
      (∫ x in a..b, (palmAtOrigin (unfoldedResidueKernel (N j) (c j)) x x).re) -
        ∫ x in a..b, ‖actualPrimeUnfoldedFeature (N j + 1) (c j) x‖ ^ 2)
      atTop (𝓝 0) := by
  have hφ := actualPrimeUnfoldedFeature_window_mass_tendsto_zero (fun j => N j + 1)
    (tendsto_atTop_mono (fun j => Nat.le_succ (N j)) hN) hp c hab
  simpa using (unfoldedPalm_trace_comparableCenter_tendsto_zero N hN c hc a b hab).sub hφ

/-- Sublogarithmic centers give a bound on the entire compact window, not just
pointwise convergence. No primality or critical-zero assumption is used. -/
theorem unfoldedOrdinary_slowCenter_eventually_window_le
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (c : ℕ → ℝ)
    (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((N j : ℝ) + 1)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ j in atTop, ∀ x, |x| ≤ R →
      (unfoldedResidueKernel (N j) (c j) x x).re ≤ 2 := by
  let L := fun j : ℕ => Real.log ((N j : ℝ) + 1)
  let D := 2 * Real.pi * R
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hNat : Tendsto (fun j => (N j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => by change (N j : ℝ) ≤ (N j : ℝ) + 1; linarith)
      (tendsto_natCast_atTop_atTop.comp hN)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hNat
  have hDsmall : Tendsto (fun j => D / L j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have hB : Tendsto (fun j => criticalHeightConstant * (1 + (|c j| + D)) / L j)
      atTop (𝓝 0) := by
    have he : (fun j => criticalHeightConstant * (1 + (|c j| + D)) / L j) =
        (fun j => criticalHeightConstant * ((1 + |c j|) / L j + D / L j)) := by
      funext j
      ring
    rw [he]
    simpa only [add_zero, mul_zero] using (hc.add hDsmall).const_mul criticalHeightConstant
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    hL.eventually (eventually_ge_atTop (1 : ℝ)),
    hB.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with j hj hLj hBj
  intro x hx
  have hLpos : 0 < L j := lt_of_lt_of_le zero_lt_one hLj
  let t := c j + 2 * Real.pi * x / L j
  have ht : |t| ≤ |c j| + D := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div, abs_mul, abs_of_pos hLpos,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact (div_le_self (by positivity) hLj).trans
      (mul_le_mul_of_nonneg_left hx (by positivity))
  have he := phaseStrippedCross_sub_logPhaseKernel_le t t (N j) hj
  simp only [sub_self, zero_mul, SpectralObstruction.logPhaseKernel_zero] at he
  have hbud : microscopicCrossBudget t t / L j ≤
      criticalHeightConstant * (1 + (|c j| + D)) / L j :=
    div_le_div_of_nonneg_right
      (microscopicCrossBudget_height_le t t (|c j| + D)
        (add_nonneg (abs_nonneg _) hD) ht ht) hLpos.le
  have hre := (Complex.re_le_norm (phaseStrippedCross t t (N j) - 1)).trans
    (he.trans hbud)
  change (phaseStrippedCross t t (N j)).re ≤ 2
  simp only [Complex.sub_re, Complex.one_re] at hre
  linarith only [hre, hBj]

/-- The auxiliary reduced-Palm trace converges on every bounded measurable
window for sublogarithmic centers. This does not assert a legal trace limit. -/
theorem unfoldedPalm_slowCenter_set_trace_tendsto
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (c : ℕ → ℝ)
    (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((N j : ℝ) + 1)) atTop (𝓝 0))
    (W : Set ℝ) (hW : MeasurableSet W) {a b : ℝ} (hsub : W ⊆ Icc a b) :
    Tendsto (fun j => ∫ x in W,
      (palmAtOrigin (unfoldedResidueKernel (N j) (c j)) x x).re)
      atTop (𝓝 (∫ x in W, 1 - Real.sinc (Real.pi * x) ^ 2)) := by
  have hfin : volume W ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top).ne
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (2 : ℝ))
  · exact Eventually.of_forall fun j =>
      (continuous_unfoldedPalm_diag (N j) (c j)).aestronglyMeasurable
  · filter_upwards [unfoldedOrdinary_slowCenter_eventually_window_le N hN c hc
      (max |a| |b|) ((abs_nonneg a).trans (le_max_left _ _))] with j hj
    exact (ae_restrict_mem hW).mono fun x hx => by
      have hax : |x| ≤ max |a| |b| := abs_le.mpr
        ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans (hsub hx).1),
          (hsub hx).2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (unfoldedPalm_diag_nonneg _ _ _)]
      exact (unfoldedPalm_diag_le_diag _ _ _).trans (hj x hax)
  · exact integrableOn_const hfin
  · exact ae_of_all _ fun x => (Complex.continuous_re.tendsto _).comp
      (unfoldedPalm_diag_slowCenter_tendsto N hN c hc x)


end RiemannResearch.RH.Pareto.ResidueMellin
