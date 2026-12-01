/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ConreyHorizontalStopLoss
import RiemannResearch.Analysis.ActualZeroDisplacementMoments
import RiemannResearch.Analysis.ActualSizeBiasedDisplacement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The actual-zero stop-loss transform in the reflected character estimate

Ford–Zaharescu, Lemma 2, https://arxiv.org/abs/math/0405459, compares
ordinate characters with the reflected Landau sum. Here a second primitive
keeps the complete finite stop-loss profile as input, at the height-dependent
microscopic scale used in ConreyHorizontalStopLoss. All displays include
analytic multiplicities. The two integral identities have no density input.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

private theorem integral_positivePart_of_deriv {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b)
    {f F : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ t : ℝ, HasDerivAt F (f t * (x - t)) t) :
    (∫ t in (0 : ℝ)..b, f t * max (x - t) 0) = F x - F 0 := by
  have hcont : Continuous (fun t : ℝ => f t * max (x - t) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x b)]
  have hfirst : (∫ t in (0 : ℝ)..x, f t * max (x - t) 0) = F x - F 0 := by
    calc
      _ = ∫ t in (0 : ℝ)..x, f t * (x - t) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hx
        intro t ht
        dsimp only
        rw [max_eq_left (sub_nonneg.mpr ht.2.le)]
      _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((hf.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
  have hlast : (∫ t in x..b, f t * max (x - t) 0) = 0 := by
    calc
      _ = ∫ _t in x..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hxb
        intro t ht
        dsimp only
        rw [max_eq_right (sub_nonpos.mpr ht.1.le), mul_zero]
      _ = _ := by simp
  rw [hfirst, hlast, add_zero]

private theorem cosh_positivePart {x b : ℝ} (r : ℝ) (hx : 0 ≤ x) (hxb : x ≤ b) :
    (∫ t in (0 : ℝ)..b, (r ^ 2 * Real.cosh (r * t)) * max (x - t) 0) =
      Real.cosh (r * x) - 1 := by
  let F := fun t : ℝ => r * (x - t) * Real.sinh (r * t) + Real.cosh (r * t)
  have hd (t : ℝ) : HasDerivAt F ((r ^ 2 * Real.cosh (r * t)) * (x - t)) t := by
    have hr : HasDerivAt (fun y : ℝ => r * y) r t := by
      simpa using (hasDerivAt_id t).const_mul r
    have hdif := (hasDerivAt_const t x).sub (hasDerivAt_id t)
    apply (((hdif.const_mul r).mul hr.sinh).add hr.cosh).congr_deriv
    dsimp
    ring
  simpa [F] using integral_positivePart_of_deriv hx hxb
    (f := fun t : ℝ => r ^ 2 * Real.cosh (r * t)) (by fun_prop) hd

private theorem square_positivePart {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) :
    (∫ t in (0 : ℝ)..b, 2 * max (x - t) 0) = x ^ 2 := by
  let F := fun t : ℝ => 2 * x * t - t ^ 2
  have hd (t : ℝ) : HasDerivAt F (2 * (x - t)) t := by
    apply (((hasDerivAt_id t).const_mul (2 * x)).sub (hasDerivAt_pow 2 t)).congr_deriv
    dsimp
    ring
  rw [integral_positivePart_of_deriv hx hxb (f := fun _ : ℝ => 2) continuous_const hd]
  dsimp [F]
  ring

private theorem microscopicExcess_integral (T b : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..b, f t * microscopicExcess T t) =
      (∑ j : Copies T, ∫ t in (0 : ℝ)..b,
        f t * max (copyDisplacement T j * Real.log T - t) 0) / (Ncount 0 T : ℝ) := by
  simp_rw [microscopicExcess, ← mul_div_assoc, Finset.mul_sum]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum]
  intro j _
  apply Continuous.intervalIntegrable
  fun_prop

private theorem microscopicMark_bounds {T : ℝ} (hT : 1 ≤ T) (j : Copies T) :
    0 ≤ copyDisplacement T j * Real.log T ∧
      copyDisplacement T j * Real.log T ≤ Real.log T / 2 := by
  have hL := Real.log_nonneg hT
  exact ⟨mul_nonneg (abs_nonneg _) hL, by
    calc
      _ ≤ (1 / 2 : ℝ) * Real.log T :=
        mul_le_mul_of_nonneg_right (displacement_lt_half j.1.property).le hL
      _ = _ := by ring⟩

/-- The actual squared horizontal displacement is the complete area under
the empirical microscopic stop-loss curve, with the exact zero-count normalization. -/
theorem scaled_horizontalEnergy_eq_stopLoss_integral {T : ℝ} (hT : 1 ≤ T) :
    horizontalEnergy T / (Ncount 0 T : ℝ) * Real.log T ^ 2 =
      ∫ t in (0 : ℝ)..(Real.log T / 2), 2 * microscopicExcess T t := by
  rw [microscopicExcess_integral _ _ (fun _ => 2) continuous_const]
  simp_rw [square_positivePart (microscopicMark_bounds hT _).1 (microscopicMark_bounds hT _).2,
    mul_pow]
  rw [← Finset.sum_mul, ← displacementMoment_two, displacementMoment]
  ring

/-- Integrating the individual hinge against 12 t² recovers its fourth power. -/
private theorem fourth_positivePart {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) :
    (∫ t in (0:ℝ)..b, (12*t^2) * max (x-t) 0) = x^4 := by
  let F := fun t : ℝ => (4*x)*t^3 - 3*t^4
  have hd (t : ℝ) : HasDerivAt F ((12*t^2)*(x-t)) t := by
    apply (((hasDerivAt_pow 3 t).const_mul (4*x)).sub
      ((hasDerivAt_pow 4 t).const_mul 3)).congr_deriv
    dsimp
    ring
  rw [integral_positivePart_of_deriv hx hxb (f := fun t => 12*t^2) (by fun_prop) hd]
  dsimp [F]
  ring

/-- Exact occurrence-law fourth moment, including the factor 12 and the whole half-line. -/
theorem scaled_fourthMoment_eq_stopLoss_integral {T : ℝ} (hT : 1 ≤ T) :
    (Real.log T)^4 * displacementMoment T 4 =
      12 * ∫ v in Ioi (0:ℝ), v^2 * microscopicExcess T v := by
  let b := Real.log T / 2
  have hb : 0 ≤ b := div_nonneg (Real.log_nonneg hT) (by norm_num)
  have hs : Ioc 0 b ⊆ Ioi (0:ℝ) := fun _ h => h.1
  have hcut : (∫ v in Ioi (0:ℝ), v^2 * microscopicExcess T v) =
      ∫ v in (0:ℝ)..b, v^2 * microscopicExcess T v := by
    rw [intervalIntegral.integral_of_le hb]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs
    intro v hv
    have hlarge : b ≤ v := le_of_not_ge (fun huv => hv.2 ⟨hv.1, huv⟩)
    have hx (j : Copies T) : copyDisplacement T j * Real.log T - v ≤ 0 :=
      sub_nonpos.mpr ((microscopicMark_bounds hT j).2.trans hlarge)
    simp [microscopicExcess, hx]
  have hrow (j : Copies T) :
      (∫ v in (0:ℝ)..b, (12*v^2) * max (copyDisplacement T j * Real.log T - v) 0) =
        copyDisplacement T j ^ 4 * (Real.log T)^4 :=
    (fourth_positivePart (b := b) (microscopicMark_bounds hT j).1
      (microscopicMark_bounds hT j).2).trans (mul_pow _ _ 4)
  have hrows := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hrow j)
  have h := microscopicExcess_integral T b (fun v => 12*v^2) (by fun_prop)
  rw [hrows, ← Finset.sum_mul] at h
  calc
    (Real.log T)^4 * displacementMoment T 4 =
        ((∑ j : Copies T, copyDisplacement T j ^ 4) * (Real.log T)^4) / (Ncount 0 T : ℝ) := by
      unfold displacementMoment
      ring
    _ = ∫ v in (0:ℝ)..b, (12*v^2) * microscopicExcess T v := h.symm
    _ = _ := by
      rw [hcut, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v _
      ring

/-- At every signed scaled frequency r, the normalized positive cosh
majorant equals the integral of the actual stop-loss against r² cosh(rt). -/
theorem microscopic_cosh_eq_stopLoss_integral {T : ℝ} (hT : 1 ≤ T) (r : ℝ) :
    (∑ j : Copies T, (Real.cosh (r * (copyDisplacement T j * Real.log T)) - 1)) /
        (Ncount 0 T : ℝ) =
      ∫ t in (0 : ℝ)..(Real.log T / 2), (r ^ 2 * Real.cosh (r * t)) * microscopicExcess T t := by
  rw [microscopicExcess_integral _ _ _ (by fun_prop)]
  simp_rw [cosh_positivePart r (microscopicMark_bounds hT _).1 (microscopicMark_bounds hT _).2]

/-- The Fourier transfer uses the same full stop-loss integral. No slope
hypothesis is needed until the actual excess curve is bounded. -/
theorem ordinate_landau_le_stopLoss_integral {T : ℝ} (hT : 1 ≤ T) (r : ℝ) :
    ‖ordinateSum T (r * Real.log T) - landauSum T (r * Real.log T)‖ / (Ncount 0 T : ℝ) ≤
      ∫ t in (0 : ℝ)..(Real.log T / 2), (r ^ 2 * Real.cosh (r * t)) * microscopicExcess T t := by
  rw [← microscopic_cosh_eq_stopLoss_integral hT]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (ordinate_landau_error_le_coshSum T (r * Real.log T)).trans_eq
  unfold badWeightedSum FiniteStrictTail.badSum
  apply Finset.sum_congr rfl
  intro j _
  have hx : 0 ≤ copyDisplacement T j := abs_nonneg _
  by_cases hp : 0 < copyDisplacement T j
  · rw [if_pos hp]
    have he := Real.cosh_abs ((r * Real.log T) * copyDisplacement T j)
    rw [abs_mul, abs_of_nonneg hx] at he
    dsimp only
    rw [he]
    ring_nf
  · have hz := le_antisymm (not_lt.mp hp) hx
    rw [if_neg hp, hz]
    simp

/-- Any continuous majorant of the actual positive-part excess may now be
inserted directly, including a majorant localized near the critical line. -/
theorem ordinate_landau_le_stopLoss_envelope {T : ℝ} (hT : 1 ≤ T) (r : ℝ)
    {G : ℝ → ℝ} (hG : Continuous G)
    (hdom : ∀ t ∈ Icc (0 : ℝ) (Real.log T / 2), microscopicExcess T t ≤ G t) :
    ‖ordinateSum T (r * Real.log T) - landauSum T (r * Real.log T)‖ / (Ncount 0 T : ℝ) ≤
      ∫ t in (0 : ℝ)..(Real.log T / 2), (r ^ 2 * Real.cosh (r * t)) * G t := by
  apply (ordinate_landau_le_stopLoss_integral hT r).trans
  apply intervalIntegral.integral_mono_on (div_nonneg (Real.log_nonneg hT) (by norm_num))
  · apply Continuous.intervalIntegrable
    unfold microscopicExcess
    fun_prop
  · apply Continuous.intervalIntegrable
    fun_prop
  · intro t ht
    exact mul_le_mul_of_nonneg_left (hdom t ht)
      (mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le)

theorem microscopicExcess_antitone (T : ℝ) : Antitone (microscopicExcess T) := by
  intro u v huv
  unfold microscopicExcess
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro j _
  exact max_le_max_right 0 (sub_le_sub_left huv _)

/-- A finite positive strike propagates in both directions, keeping the
actual off-line fraction in the linear part of the envelope. -/
theorem microscopicExcess_le_strike {T t v : ℝ} (ht : 0 ≤ t) :
    microscopicExcess T t ≤ microscopicExcess T v +
      max (v - t) 0 * (strictTail T 0 / (Ncount 0 T : ℝ)) := by
  rcases le_total t v with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    exact microscopicExcess_le_shifted ht h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul, add_zero]
    exact microscopicExcess_antitone T h

theorem microscopicExcess_le_tilt {T a t : ℝ} (hT : 1 ≤ T) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    microscopicExcess T t ≤ microscopicSizeBiasedTilt T a * Real.exp (-(a * t)) := by
  simp only [microscopicExcess, microscopicSizeBiasedTilt]
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro j _
  let x := copyDisplacement T j * Real.log T
  change max (x - t) 0 ≤ x * Real.exp (a * x) * Real.exp (-(a * t))
  have hx : 0 ≤ x := (microscopicMark_bounds hT j).1
  rw [mul_assoc, ← Real.exp_add]
  apply max_le
  · by_cases hxt : t ≤ x
    · have hpos : 0 ≤ a * x + -(a * t) := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hxt)]
      have he := Real.one_le_exp hpos
      calc
        _ ≤ x := sub_le_self _ ht
        _ = x * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left he hx
    · exact (sub_nonpos.mpr (le_of_not_ge hxt)).trans (mul_nonneg hx (Real.exp_nonneg _))
  · exact mul_nonneg hx (Real.exp_nonneg _)

/-- Fixed Conrey strikes and a single subcritical one-log density input
supply simultaneous bounds at every threshold. The strike set may be
chosen arbitrarily before sending T to infinity. -/
theorem eventual_microscopicExcess_strike_and_tilt {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hD : UniformSelbergDensity b)
    (hF : ConreyStopLossHypothesis) (s : Finset ℝ) (hs : ∀ v ∈ s, 0 ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, 0 ≤ t →
      microscopicExcess T t ≤ M * Real.exp (-(a * t)) ∧
      ∀ v ∈ s, microscopicExcess T t ≤ conreyStopLossProfile v + ε +
        max (v - t) 0 * (strictTail T 0 / (Ncount 0 T : ℝ)) := by
  obtain ⟨M, hM, hcap⟩ := exists_actual_sizeBiased_cap_of_uniformSelberg ha hab hD
  have hstr : ∀ᶠ T : ℝ in atTop, ∀ v ∈ s, microscopicExcess T v ≤ conreyStopLossProfile v + ε := by
    exact (Filter.eventually_all_finset s).mpr fun v hv =>
      hF v (hs v hv) (conreyStopLossProfile v + ε) (lt_add_of_pos_right _ hε)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hcap, hstr, eventually_ge_atTop (1 : ℝ)] with T hcapT hstrT hT
  intro t ht
  refine ⟨(microscopicExcess_le_tilt hT ha.le ht).trans
    (mul_le_mul_of_nonneg_right hcapT.1 (Real.exp_nonneg _)), ?_⟩
  intro v hv
  exact (microscopicExcess_le_strike (v := v) ht).trans (add_le_add (hstrT v hv) le_rfl)

theorem microscopicExcess_nonnegative (T t : ℝ) : 0 ≤ microscopicExcess T t := by
  unfold microscopicExcess
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- Integrating a fixed-strike upper profile against the cosh kernel loses
only a term tending to zero. A single stronger one-log slope gives the
integrable majorant; no uniform height in the pointwise profile is assumed. -/
theorem tendsto_weighted_stopLoss_overshoot {G : ℝ → ℝ} (hG : Measurable G)
    (hlim : ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, microscopicExcess T t ≤ G t + ε)
    {r b : ℝ} (hrb : |r| < b) (hD : UniformSelbergDensity b) :
    Tendsto (fun T : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.cosh (r * t) * max (microscopicExcess T t - G t) 0) atTop (𝓝 0) := by
  obtain ⟨a, hra, hab⟩ := exists_between hrb
  have ha := (abs_nonneg r).trans_lt hra
  obtain ⟨M, hM, hcap⟩ := exists_actual_sizeBiased_cap_of_uniformSelberg ha hab hD
  have hG0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ G t := by
    by_contra! hneg
    obtain ⟨T, hT⟩ := (hlim t ht (-(G t) / 2) (by linarith)).exists
    linarith [microscopicExcess_nonnegative T t]
  let f := fun T t : ℝ => Real.cosh (r * t) * max (microscopicExcess T t - G t) 0
  let bound := fun t : ℝ => M * Real.exp ((|r| - a) * t)
  have hmeas (T : ℝ) : Measurable (f T) := by
    have hcont : Continuous (microscopicExcess T) := by
      unfold microscopicExcess
      fun_prop
    dsimp [f]
    fun_prop
  have hbound : ∀ᶠ T : ℝ in atTop, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖f T t‖ ≤ bound t := by
    filter_upwards [hcap, eventually_ge_atTop (1 : ℝ)] with T hcapT hT
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hres : max (microscopicExcess T t - G t) 0 ≤ microscopicExcess T t :=
      max_le (sub_le_self _ (hG0 t ht0)) (microscopicExcess_nonnegative T t)
    have hcosh : Real.cosh (r * t) ≤ Real.exp (|r| * t) := by
      rw [Real.cosh_eq]
      have hp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self r) ht0)
      have hn := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs r) ht0)
      rw [neg_mul] at hn
      linarith
    have he := (microscopicExcess_le_tilt hT ha.le ht0).trans
      (mul_le_mul_of_nonneg_right hcapT.1 (Real.exp_nonneg _))
    dsimp [f, bound]
    rw [abs_of_nonneg (mul_nonneg (Real.cosh_pos _).le (le_max_right _ _))]
    calc
      _ ≤ Real.exp (|r| * t) * (M * Real.exp (-(a * t))) :=
        mul_le_mul hcosh (hres.trans he) (le_max_right _ _) (Real.exp_nonneg _)
      _ = M * (Real.exp (|r| * t) * Real.exp (-(a * t))) := by ring
      _ = _ := by rw [← Real.exp_add, sub_mul, sub_eq_add_neg]
  have hpt : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), Tendsto (fun T => f T t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hres : Tendsto (fun T : ℝ => max (microscopicExcess T t - G t) 0) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hlim t (le_of_lt ht) (ε / 2) (half_pos hε)] with T hT
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
      apply max_lt <;> linarith
    simpa [f] using hres.const_mul (Real.cosh (r * t))
  have hint : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_exp_mul_Ioi (sub_neg.mpr hra) 0).const_mul M
  simpa [f] using (tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := f) (f := fun _ => (0 : ℝ))
    bound (Filter.Eventually.of_forall fun T => (hmeas T).aestronglyMeasurable)
    hbound hint hpt)

/-- The published shifted mollified moment, in the form of the named
Conrey stop-loss hypothesis, can be passed through the cosh kernel at
every subcritical frequency using the named one-log density input. -/
theorem tendsto_conrey_weighted_stopLoss_overshoot (hF : ConreyStopLossHypothesis)
    {r b : ℝ} (hrb : |r| < b) (hD : UniformSelbergDensity b) :
    Tendsto (fun T : ℝ => ∫ t in Ioi (0 : ℝ), Real.cosh (r * t) *
      max (microscopicExcess T t - conreyStopLossProfile t) 0) atTop (𝓝 0) := by
  apply tendsto_weighted_stopLoss_overshoot _ _ hrb hD
  · unfold conreyStopLossProfile
    apply Measurable.ite (measurableSet_singleton (0 : ℝ)) <;> fun_prop
  · exact fun t ht ε hε => hF t ht _ (lt_add_of_pos_right _ hε)

end RiemannResearch.Analysis.ActualZeroOrdinate
