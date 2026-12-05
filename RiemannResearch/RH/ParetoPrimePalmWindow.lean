/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.ParetoPrimeFeatureEscape

/-! # Prime-period trace deficit on bounded unfolded intervals

The grouped auxiliary kernel is a finite Gram kernel. Its continuous features
give continuous, nonnegative reduced Palm diagonals even with a vanishing
origin denominator in Lean's division convention. The arithmetic single
feature escapes every bounded window. Source: user-provided comparison.
-/
noncomputable section

namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)
open RiemannResearch.Analysis.Cesaro (mellinFirst mellinFirst_norm_le)

theorem continuous_classFrequencyFeature (N : ℕ) (r : Fin N) :
    Continuous (classFrequencyFeature N r) := by
  let m : ℕ → ℕ := fun k => r.val + (N + 1) * k + 1
  let F : ℕ → ℝ → ℂ := fun k t => mellinFirst (criticalPoint t) (m k) / criticalPoint t
  have hm (k : ℕ) : 0 < m k := Nat.succ_pos _
  have hc : Continuous criticalPoint := by unfold MellinFrequency.criticalPoint; fun_prop
  have hF : Continuous (fun t => ∑' k, F k t) := by
    apply continuous_tsum (f := F) (u := fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(3/2 : ℝ)))
    · intro k
      apply Continuous.div _ hc (fun t => MellinFrequency.criticalPoint_ne_zero t)
      dsimp only [mellinFirst, m]
      unfold MellinFrequency.criticalPoint
      fun_prop (disch := positivity)
    · exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
    · intro k t
      change ‖mellinFirst (criticalPoint t) (m k) / criticalPoint t‖ ≤ _
      rw [norm_div]
      apply (div_le_iff₀ (norm_pos_iff.mpr (MellinFrequency.criticalPoint_ne_zero t))).2
      have hn : k + 1 ≤ m k := by dsimp [m]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hbase : ((k + 1 : ℕ) : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hn
      have he := mellinFirst_norm_le (criticalPoint t) (by simp) (m k) (hm k)
      rw [MellinFrequency.criticalPoint_re, show -(1/2 : ℝ) - 1 = -(3/2) by norm_num] at he
      rw [mul_comm]
      exact he.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num)) (norm_nonneg _))
  have he : classFrequencyFeature N r =
      fun t => (∑' k, F k t) / (Real.sqrt (classWeight N r.castSucc) : ℂ) := by
    funext t
    simp only [F, tsum_div_const, div_div]
    rfl
  rw [he]
  exact hF.div_const _

private def palmChartFeature (N : ℕ) (c : ℝ) (r : Fin N) (x : ℝ) : ℂ :=
  classFrequencyFeature N r (c + 2 * Real.pi * x / Real.log ((N : ℝ) + 1)) /
    (Real.sqrt (Real.log ((N : ℝ) + 1)) : ℂ)

private theorem unfolded_eq_feature_sum (N : ℕ) (c x y : ℝ) :
    unfoldedResidueKernel N c x y =
      ∑ r, palmChartFeature N c r x * star (palmChartFeature N c r y) := by
  have hL : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hs : (Real.sqrt (Real.log ((N : ℝ) + 1)) : ℂ) * (Real.sqrt (Real.log ((N : ℝ) + 1)) : ℂ) =
      (Real.log ((N : ℝ) + 1) : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hL]
  rw [unfoldedResidueKernel, phaseStrippedCross_eq_classFrequencyKernel_div,
    classFrequencyKernel, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  simp only [palmChartFeature, Complex.star_def, map_div₀, Complex.conj_ofReal,
    div_mul_div_comm, hs]

theorem continuous_unfoldedPalm_diag (N : ℕ) (c : ℝ) :
    Continuous (fun x => (palmAtOrigin (unfoldedResidueKernel N c) x x).re) := by
  have hc (r : Fin N) : Continuous (palmChartFeature N c r) :=
    ((continuous_classFrequencyFeature N r).comp (by fun_prop)).div_const _
  have hk (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun x => unfoldedResidueKernel N c (f x) (g x)) := by
    simp_rw [unfolded_eq_feature_sum]
    exact continuous_finsetSum _ fun r _ => ((hc r).comp hf).mul (((hc r).comp hg).star)
  apply Complex.continuous_re.comp
  exact (hk id id continuous_id continuous_id).sub
    (((hk id (fun _ => 0) continuous_id continuous_const).mul
      (hk (fun _ => 0) id continuous_const continuous_id)).div_const _)

theorem unfoldedPalm_diag_nonneg (N : ℕ) (c x : ℝ) :
    0 ≤ (palmAtOrigin (unfoldedResidueKernel N c) x x).re := by
  let F := palmChartFeature N c
  let K := unfoldedResidueKernel N c
  let A := fun t : ℝ => ∑ r : Fin N, ‖F r t‖ ^ 2
  have hA (t : ℝ) : 0 ≤ A t := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs (u v : ℝ) : K u v = ∑ r, F r u * star (F r v) := unfolded_eq_feature_sum N c u v
  have hD (t : ℝ) : K t t = (A t : ℂ) := by
    rw [hs]
    simp only [A, Complex.ofReal_sum, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hH : K 0 x = star (K x 0) := by
    simp only [hs, star_sum, star_mul, star_star]
  have hcs : ‖K x 0‖ ^ 2 ≤ A x * A 0 := by
    have hle : ‖K x 0‖ ≤ ∑ r, ‖F r x‖ * ‖F r 0‖ := by
      rw [hs]
      simpa only [norm_mul, norm_star] using
        (norm_sum_le Finset.univ (fun r : Fin N => F r x * star (F r 0)))
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => ‖F r x‖) (fun r => ‖F r 0‖))
  change 0 ≤ (K x x - K x 0 * K 0 x / K 0 0).re
  rw [hD x, hD 0, hH, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re]
  by_cases hz : A 0 = 0
  · simpa [hz] using hA x
  · exact sub_nonneg.mpr ((div_le_iff₀ (lt_of_le_of_ne (hA 0) (Ne.symm hz))).2 hcs)

end RiemannResearch.RH.Pareto.ResidueMellin


open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.RH.Pareto.ResidueMellin
open RiemannResearch.Analysis.MontgomeryPositiveGap

/-- Lower trace comparison on an arbitrary ordered interval, allowing a
comparison feature whose local mass escapes. -/
theorem eventually_window_trace_deficit_of_local_escape
    (U : ℕ → ℝ → ℝ) (φ : ℕ → ℝ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hcont : ∀ j, Continuous (U j)) (hnon : ∀ j x, 0 ≤ U j x)
    (hlim : ∀ x, Tendsto (fun j => U j x) atTop (𝓝 (1 - Real.sinc (Real.pi * x) ^ 2)))
    (hφ : Tendsto (fun j => ∫ x in a..b, ‖φ j x‖ ^ 2) atTop (𝓝 0))
    {δ : ℝ} (hδ : δ < ∫ x in a..b, 1 - Real.sinc (Real.pi * x) ^ 2) :
    ∀ᶠ j in atTop, δ < (∫ x in a..b, U j x) - ∫ x in a..b, ‖φ j x‖ ^ 2 := by
  let B := fun j x => min (U j x) 1
  have hB (j : ℕ) : Continuous (B j) := (hcont j).min continuous_const
  have hBlim : Tendsto (fun j => ∫ x in a..b, B j x) atTop
      (𝓝 (∫ x in a..b, 1 - Real.sinc (Real.pi * x) ^ 2)) := by
    simp only [intervalIntegral.integral_of_le hab]
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    · exact fun j => (hB j).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hnon j x) zero_le_one)]
        exact min_le_right _ _
    · apply ae_of_all _
      intro x
      have h := (hlim x).min (tendsto_const_nhds (x := (1 : ℝ)))
      simpa [B, min_eq_left (show 1 - Real.sinc (Real.pi * x) ^ 2 ≤ 1 by
        linarith only [sq_nonneg (Real.sinc (Real.pi * x))])] using h
  have hlt := (hBlim.sub hφ).eventually_const_lt (by simpa only [sub_zero] using hδ)
  filter_upwards [hlt] with j hj
  have hBU : (∫ x in a..b, B j x) ≤ ∫ x in a..b, U j x :=
    intervalIntegral.integral_mono_on hab ((hB j).intervalIntegrable _ _)
      ((hcont j).intervalIntegrable _ _) (fun x _ => min_le_left _ _)
  exact lt_of_lt_of_le hj (sub_le_sub_right hBU _)

/-- Every bounded interval's target can also be read from the signed primitive
of the reduced sine diagonal. -/
theorem sineWindow_eq_sineGapMass_sub (a b : ℝ) :
    (∫ x in a..b, 1 - Real.sinc (Real.pi * x) ^ 2) = sineGapMass b - sineGapMass a := by
  have h : Continuous (fun x : ℝ => 1 - Real.sinc (Real.pi * x) ^ 2) := by fun_prop
  have e := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (h.intervalIntegrable 0 a) (h.intervalIntegrable a b)
  unfold sineGapMass
  linarith only [e]

/-- A finite auxiliary Palm diagonal never exceeds the unconditioned diagonal.
This includes the case of a zero origin intensity. -/
theorem unfoldedPalm_diag_le_diag (N : ℕ) (c x : ℝ) :
    (palmAtOrigin (unfoldedResidueKernel N c) x x).re ≤ (unfoldedResidueKernel N c x x).re := by
  let K := unfoldedResidueKernel N c
  let F := palmChartFeature N c
  let A := ∑ r : Fin N, ‖F r 0‖ ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs (u v : ℝ) : K u v = ∑ r, F r u * star (F r v) := unfolded_eq_feature_sum N c u v
  have hD : K 0 0 = (A : ℂ) := by
    rw [hs]
    simp only [A, Complex.ofReal_sum, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hH : K 0 x = star (K x 0) := by
    simp only [hs, star_sum, star_mul, star_star]
  change (K x x - K x 0 * K 0 x / K 0 0).re ≤ (K x x).re
  rw [hD, hH, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div, Complex.sub_re, Complex.ofReal_re]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) hA)

open SpectralObstruction

/-- For fixed center and bounded offsets the diagonal is bounded uniformly in
all positive stages. The reciprocal-log scale is a parameter in a compact
interval, so the finite microscopic error estimate supplies the bound. -/
private theorem unfoldedPalm_diag_window_bound (c a b : ℝ) :
    ∃ C : ℝ, ∀ (N : ℕ), 0 < N → ∀ x ∈ Icc a b,
      ‖(palmAtOrigin (unfoldedResidueKernel N c) x x).re‖ ≤ C := by
  let K := Icc a b ×ˢ Icc (0 : ℝ) (Real.log 2)⁻¹
  let t : ℝ × ℝ → ℝ := fun v => c + 2 * Real.pi * v.1 * v.2
  let G : ℝ × ℝ → ℝ := fun v => microscopicCrossBudget (t v) (t v) * v.2
  have ht : Continuous t := by dsimp [t]; fun_prop
  have hG : Continuous G :=
    (continuous_microscopicCrossBudget.comp (ht.prodMk ht)).mul continuous_snd
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image (K := K) hG.continuousOn
  refine ⟨1+D, ?_⟩
  intro N hN x hx
  let L := Real.log ((N : ℝ) + 1)
  have h2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have h1 : (1:ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hN)
    linarith
  have hl : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2
  have h2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLp : 0 < L := h2p.trans_le hl
  have hr : L⁻¹ ∈ Icc (0:ℝ) (Real.log 2)⁻¹ := ⟨inv_nonneg.mpr hLp.le, inv_anti₀ h2p hl⟩
  have hm : (x,L⁻¹) ∈ K := ⟨hx,hr⟩
  have hbudget : G (x,L⁻¹) ≤ D := hD (Set.mem_image_of_mem G hm)
  let u := t (x,L⁻¹)
  have he := phaseStrippedCross_sub_logPhaseKernel_le u u N hN
  simp only [sub_self, zero_mul, logPhaseKernel_zero] at he
  have hdiag : unfoldedResidueKernel N c x x = phaseStrippedCross u u N := by
    simp only [unfoldedResidueKernel, u, t, L, div_eq_mul_inv]
  have hbud : microscopicCrossBudget u u / L ≤ D := by
    simpa only [u, G, div_eq_mul_inv] using hbudget
  have hK : (unfoldedResidueKernel N c x x).re ≤ 1 + D := by
    rw [hdiag]
    have hre := (Complex.re_le_norm (phaseStrippedCross u u N - 1)).trans (he.trans hbud)
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith only [hre]
  rw [Real.norm_eq_abs, abs_of_nonneg (unfoldedPalm_diag_nonneg N c x)]
  exact (unfoldedPalm_diag_le_diag N c x).trans hK

/-- The fixed-center auxiliary trace converges exactly on every bounded
measurable window, including disconnected windows. -/
theorem unfoldedPalm_set_trace_tendsto (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hpos : ∀ j, 0 < N j) (c : ℝ) (W : Set ℝ) (hW : MeasurableSet W)
    {a b : ℝ} (hsub : W ⊆ Icc a b) :
    Tendsto (fun j => ∫ x in W, (palmAtOrigin (unfoldedResidueKernel (N j) c) x x).re)
      atTop (𝓝 (∫ x in W, 1 - Real.sinc (Real.pi * x) ^ 2)) := by
  obtain ⟨C, hC⟩ := unfoldedPalm_diag_window_bound c a b
  have hfin : volume W ≠ ⊤ := (lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top).ne
  apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => C)
  · exact fun j => (continuous_unfoldedPalm_diag (N j) c).aestronglyMeasurable
  · exact integrableOn_const hfin
  · intro j
    exact (ae_restrict_mem hW).mono (fun x hx => hC (N j) (hpos j) x (hsub hx))
  · exact ae_of_all _ fun x => (Complex.continuous_re.tendsto _).comp
      (unfoldedResidueKernel_palm_diag_tendsto N hN c x)

/-- The actual trace deficit converges to the sine trace on every bounded
measurable set. The membership of the period in the primes ensures positivity
of the auxiliary stage and that the subtracted feature has unit total mass. -/
theorem unfoldedPalm_actual_prime_set_trace_deficit_tendsto
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hp : ∀ j, (N j + 1).Prime)
    (c : ℝ) (W : Set ℝ) (hW : MeasurableSet W) {a b : ℝ} (hsub : W ⊆ Icc a b) :
    Tendsto (fun j =>
      (∫ x in W, (palmAtOrigin (unfoldedResidueKernel (N j) c) x x).re) -
      ∫ x in W, ‖actualPrimeUnfoldedFeature (N j + 1) c x‖ ^ 2)
      atTop (𝓝 (∫ x in W, 1 - Real.sinc (Real.pi * x) ^ 2)) := by
  have hpos (j : ℕ) : 0 < N j := by have := (hp j).one_lt; omega
  have hfin : volume W ≠ ⊤ := (lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top).ne
  have hφ := actualPrimeUnfoldedFeature_set_mass_tendsto_zero (fun j => N j + 1)
    (tendsto_atTop_mono (fun j => Nat.le_succ (N j)) hN) hp (fun _ => c) W hW hfin
  simpa only [sub_zero] using (unfoldedPalm_set_trace_tendsto N hN hpos c W hW hsub).sub hφ

theorem unfoldedPalm_actual_prime_window_trace_deficit_tendsto
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hp : ∀ j, (N j + 1).Prime)
    (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun j =>
      (∫ x in a..b, (palmAtOrigin (unfoldedResidueKernel (N j) c) x x).re) -
      ∫ x in a..b, ‖actualPrimeUnfoldedFeature (N j + 1) c x‖ ^ 2)
      atTop (𝓝 (∫ x in a..b, 1 - Real.sinc (Real.pi * x) ^ 2)) := by
  simpa only [intervalIntegral.integral_of_le hab] using
    unfoldedPalm_actual_prime_set_trace_deficit_tendsto N hN hp c (Ioc a b) measurableSet_Ioc
      (show Ioc a b ⊆ Icc a b from fun _ h => ⟨h.1.le, h.2⟩)

/-- The finite window retains strictly less than half the total sine hole on
the positive half-line. In particular the interval theorem permits δ = 5/2. -/
theorem five_halves_lt_sineGapMass_three :
    (5 : ℝ) / 2 < sineGapMass 3 := by
  let f : ℝ → ℝ := fun x => Real.sinc (Real.pi * x) ^ 2
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hp : 0 < ∫ x in (3 : ℝ)..4, f x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    · intro x hx
      have h3 : 3 < x := hx.1
      have h4 : x < 4 := hx.2
      have hxπ : Real.pi * x ≠ 0 := (mul_pos Real.pi_pos (by linarith)).ne'
      have hs : Real.sin (Real.pi * x) ≠ 0 := by
        intro hz
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hz
        rw [mul_comm Real.pi x] at hn
        have he : (n : ℝ) = x := mul_right_cancel₀ Real.pi_ne_zero hn
        rw [← he] at h3 h4
        have hn3 : (3 : ℤ) < n := by exact_mod_cast h3
        have hn4 : n < (4 : ℤ) := by exact_mod_cast h4
        omega
      dsimp only [f]
      rw [Real.sinc_of_ne_zero hxπ]
      exact sq_pos_of_ne_zero (div_ne_zero hs hxπ)
    · norm_num
  have h₄ := sineGapMass_lower (by norm_num : (0 : ℝ) ≤ 4)
  have hsub (b : ℝ) : sineGapMass b = b - ∫ x in (0 : ℝ)..b, f x := by
    rw [sineGapMass, intervalIntegral.integral_sub intervalIntegrable_const
      (hc.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp [f]
  rw [hsub] at h₄ ⊢
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 3) (hc.intervalIntegrable 3 4)
  linarith only [h₄, he, hp]

/-- For any moving center, the only remaining input for the lower trace
comparison is the local auxiliary Palm limit. -/
theorem unfoldedPalm_eventually_trace_deficit_of_moving_diag_limit
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hp : ∀ j, (N j + 1).Prime)
    (c : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hlim : ∀ x, Tendsto (fun j => (palmAtOrigin (unfoldedResidueKernel (N j) (c j)) x x).re)
      atTop (𝓝 (1 - Real.sinc (Real.pi * x) ^ 2)))
    {δ : ℝ} (hδ : δ < ∫ x in a..b, 1 - Real.sinc (Real.pi * x) ^ 2) :
    ∀ᶠ j in atTop, δ < (∫ x in a..b, (palmAtOrigin (unfoldedResidueKernel (N j) (c j)) x x).re) -
      ∫ x in a..b, ‖actualPrimeUnfoldedFeature (N j + 1) (c j) x‖ ^ 2 := by
  apply eventually_window_trace_deficit_of_local_escape _ _ a b hab
    (fun j => continuous_unfoldedPalm_diag _ _) (fun j x => unfoldedPalm_diag_nonneg _ _ x)
    hlim _ hδ
  exact actualPrimeUnfoldedFeature_window_mass_tendsto_zero _
    (tendsto_atTop_mono (fun j => Nat.le_succ (N j)) hN) hp c hab

/-- The fixed-center legal-to-auxiliary trace deficit on every bounded
unfolded interval, with no auxiliary regularity premises. -/
theorem unfoldedPalm_eventually_trace_deficit_actual_prime_window
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hp : ∀ j, (N j + 1).Prime)
    (c : ℝ) {a b : ℝ} (hab : a ≤ b)
    {δ : ℝ} (hδ : δ < ∫ x in a..b, 1 - Real.sinc (Real.pi * x) ^ 2) :
    ∀ᶠ j in atTop, δ < (∫ x in a..b, (palmAtOrigin (unfoldedResidueKernel (N j) c) x x).re) -
      ∫ x in a..b, ‖actualPrimeUnfoldedFeature (N j + 1) c x‖ ^ 2 := by
  exact unfoldedPalm_eventually_trace_deficit_of_moving_diag_limit N hN hp (fun _ => c) hab
    (fun x => (Complex.continuous_re.tendsto _).comp
      (unfoldedResidueKernel_palm_diag_tendsto N hN c x)) hδ

/-- All strict thresholds below the full sine mass on [0,3]. -/
theorem unfoldedPalm_eventually_full_trace_deficit_three
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hp : ∀ j, (N j + 1).Prime)
    (c : ℝ) {δ : ℝ} (hδ : δ < sineGapMass 3) :
    ∀ᶠ j in atTop, δ < (∫ x in (0:ℝ)..3, (palmAtOrigin (unfoldedResidueKernel (N j) c) x x).re) -
      ∫ x in (0:ℝ)..3, ‖actualPrimeUnfoldedFeature (N j + 1) c x‖ ^ 2 :=
  unfoldedPalm_eventually_trace_deficit_actual_prime_window N hN hp c (by norm_num) hδ

theorem unfoldedPalm_eventually_five_halves_lt_trace_deficit
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hp : ∀ j, (N j + 1).Prime) (c : ℝ) :
    ∀ᶠ j in atTop, (5 : ℝ)/2 <
      (∫ x in (0:ℝ)..3, (palmAtOrigin (unfoldedResidueKernel (N j) c) x x).re) -
        ∫ x in (0:ℝ)..3, ‖actualPrimeUnfoldedFeature (N j + 1) c x‖ ^ 2 :=
  unfoldedPalm_eventually_full_trace_deficit_three N hN hp c five_halves_lt_sineGapMass_three

end RiemannResearch.RH.Pareto.ResidueMellin
