/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ConreyHorizontalStopLoss
import RiemannResearch.Analysis.ActualZeroDisplacementMoments
import RiemannResearch.Analysis.ActualSizeBiasedDisplacement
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

private theorem microscopicExcess_antitone (T : ℝ) : Antitone (microscopicExcess T) := by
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

private theorem microscopicExcess_le_tilt {T a t : ℝ} (hT : 1 ≤ T) (ha : 0 ≤ a) (ht : 0 ≤ t) :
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


end RiemannResearch.Analysis.ActualZeroOrdinate
