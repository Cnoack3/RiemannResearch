/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.StopLossMeshIntegration
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform signed transfer from weighted stop-loss integrals

The outer eventual quantifier precedes the frequency quantifier. The
window may tend to a positive width or shrink to zero. The frequency and
the zero count use the physical height normalization in HorizontalTransferProfile.md.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The integral which bounds the normalized energy and the reflected-character error. -/
def stopLossIntegral (G : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.cosh (q * t) * G t

private theorem count_div_height_log_limit :
    Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * Real.log T)) atTop (𝓝 (1 / (2 * Real.pi))) := by
  apply (tendsto_count_div_mainTerm.div_const (2 * Real.pi)).congr
  intro T
  rw [div_div, div_mul_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]

private theorem integrable_band {G : ℝ → ℝ} (hG : Measurable G) (h0 : ∀ t, 0 ≤ t → 0 ≤ G t)
    {q Λ : ℝ} (hq : |q| ≤ Λ)
    (hI : IntegrableOn (fun t => Real.cosh (Λ * t) * G t) (Ioi (0 : ℝ))) :
    IntegrableOn (fun t => Real.cosh (q * t) * G t) (Ioi (0 : ℝ)) := by
  apply hI.mono' (by fun_prop : Measurable (fun t => Real.cosh (q * t) * G t)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.cosh_pos _).le (h0 t ht.le))]
  exact mul_le_mul_of_nonneg_right (cosh_mul_le_band hq ht.le) (h0 t ht.le)

private theorem stopLossIntegral_tendsto {G : ℝ → ℝ} (hG : Measurable G)
    (h0 : ∀ t, 0 ≤ t → 0 ≤ G t) {w : ℝ → ℝ} {k Λ : ℝ}
    (hw : Tendsto w atTop (𝓝 k)) (hband : ∀ᶠ T : ℝ in atTop, |w T| ≤ Λ)
    (hI : IntegrableOn (fun t => Real.cosh (Λ * t) * G t) (Ioi (0 : ℝ))) :
    Tendsto (fun T => stopLossIntegral G (w T)) atTop (𝓝 (stopLossIntegral G k)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => Real.cosh (Λ * t) * G t)
  · exact .of_forall fun T =>
      (by fun_prop : Measurable (fun t => Real.cosh (w T * t) * G t)).aestronglyMeasurable
  · filter_upwards [hband] with T hT
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.cosh_pos _).le (h0 t ht.le))]
    exact mul_le_mul_of_nonneg_right (cosh_mul_le_band hT ht.le) (h0 t ht.le)
  · exact hI
  · exact .of_forall fun t =>
      ((Real.continuous_cosh.tendsto _).comp (hw.mul_const t)).mul_const (G t)

private theorem eventually_integrable_overshoot {G : ℝ → ℝ} (hG : Measurable G)
    (h0 : ∀ t, 0 ≤ t → 0 ≤ G t) {Λ b : ℝ} (hΛ : 0 ≤ Λ) (hb : Λ < b) (hD : UniformSelbergDensity b) :
    ∀ᶠ T : ℝ in atTop,
      IntegrableOn (fun t => Real.cosh (Λ * t) * max (microscopicExcess T t - G t) 0)
      (Ioi (0 : ℝ)) := by
  obtain ⟨a, hΛa, hab⟩ := exists_between hb
  obtain ⟨M, _, hcap⟩ := exists_actual_sizeBiased_cap_of_uniformSelberg (hΛ.trans_lt hΛa) hab hD
  filter_upwards [hcap, eventually_ge_atTop (1 : ℝ)] with T hT h1
  apply (integrableOn_cosh_of_exp (M := M) (a := a) (R := 0) (width := Λ) (q := Λ)
    (f := fun t => max (microscopicExcess T t - G t) 0) (by unfold microscopicExcess; fun_prop)
    le_rfl (by rw [abs_of_nonneg hΛ]) hΛa ?_).1
  intro t ht
  have hS := (microscopicExcess_le_tilt h1 (hΛ.trans hΛa.le) ht).trans
    (mul_le_mul_of_nonneg_right hT.1 (Real.exp_pos _).le)
  exact ⟨le_max_right _ _, max_le ((sub_le_self _ (h0 t ht)).trans hS)
    ((microscopicExcess_nonnegative T t).trans hS)⟩

private theorem stopLoss_integral_le_profile_add_overshoot {G : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → 0 ≤ G t)
    {T B q w Λ : ℝ} (hB : 0 ≤ B) (hq : |q| ≤ w) (hw : w ≤ Λ)
    (hI : IntegrableOn (fun t => Real.cosh (w * t) * G t) (Ioi (0 : ℝ)))
    (hE : IntegrableOn (fun t => Real.cosh (Λ * t) * max (microscopicExcess T t - G t) 0)
      (Ioi (0 : ℝ))) :
    (∫ t in (0 : ℝ)..B, Real.cosh (q * t) * microscopicExcess T t) ≤
      stopLossIntegral G w + stopLossIntegral (fun t => max (microscopicExcess T t - G t) 0) Λ := by
  let f := fun t => Real.cosh (w * t) * G t
  let e := fun t => Real.cosh (Λ * t) * max (microscopicExcess T t - G t) 0
  have hs : Ioc 0 B ⊆ Ioi (0 : ℝ) := fun _ ht => ht.1
  have hS : Continuous (fun t => Real.cosh (q * t) * microscopicExcess T t) := by
    unfold microscopicExcess; fun_prop
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t + e t := add_nonneg
    (mul_nonneg (Real.cosh_pos _).le (h0 t ht)) (mul_nonneg (Real.cosh_pos _).le (le_max_right _ _))
  rw [intervalIntegral.integral_of_le hB]
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) B, f t + e t := by
      apply setIntegral_mono_on (hS.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((hI.add hE).mono_set hs) measurableSet_Ioc
      intro t ht
      have ht₀ := ht.1.le
      have hx : microscopicExcess T t ≤ G t + max (microscopicExcess T t - G t) 0 := by
        linarith only [le_max_left (microscopicExcess T t - G t) 0]
      calc
        _ ≤ Real.cosh (q * t) * (G t + max (microscopicExcess T t - G t) 0) :=
          mul_le_mul_of_nonneg_left hx (Real.cosh_pos _).le
        _ ≤ f t + e t := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right (cosh_mul_le_band hq ht₀) (h0 t ht₀))
            (mul_le_mul_of_nonneg_right (cosh_mul_le_band (hq.trans hw) ht₀) (le_max_right _ _))
    _ ≤ ∫ t in Ioi (0 : ℝ), f t + e t := setIntegral_mono_set (hI.add hE)
        ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun _ ht => hpos _ ht.le)
        (Filter.Eventually.of_forall hs)
    _ = _ := integral_add hI hE

/-- Every strict upper constant works at all nonzero frequencies in the same
height-dependent band. Taking w constant is the simultaneous fixed band;
taking w tending to zero gives the moving, sublogarithmic result. -/
theorem eventually_uniform_frequency_transfer {G : ℝ → ℝ} (hG : Measurable G)
    (h0 : ∀ t, 0 ≤ t → 0 ≤ G t) (hstr : EventualStrikeBound G)
    {w : ℝ → ℝ} {k Λ b C : ℝ} (hw : Tendsto w atTop (𝓝 k))
    (hband : ∀ᶠ T : ℝ in atTop, 0 ≤ w T ∧ w T ≤ Λ) (hΛ : 0 ≤ Λ)
    (hb : Λ < b) (hD : UniformSelbergDensity b)
    (hI : IntegrableOn (fun t => Real.cosh (Λ * t) * G t) (Ioi (0 : ℝ)))
    (hC : (1 / (2 * Real.pi)) * stopLossIntegral G k < C) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, u ≠ 0 → |u| ≤ w T * Real.log T →
      Real.log T * (‖ordinateSum T u - landauSum T u‖ / T) / u ^ 2 < C := by
  let E := fun T => stopLossIntegral (fun t => max (microscopicExcess T t - G t) 0) Λ
  have hE : Tendsto E atTop (𝓝 0) := tendsto_weighted_stopLoss_overshoot hG hstr
    (by simpa only [abs_of_nonneg hΛ] using hb) hD
  have hwb := hband.mono (fun T h => (abs_of_nonneg h.1).trans_le h.2)
  have hJ := stopLossIntegral_tendsto hG h0 hw hwb hI
  have hlim := count_div_height_log_limit.mul (hJ.add hE)
  rw [add_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hC, hband, eventually_gt_atTop (1 : ℝ),
    eventually_count_pos,
    eventually_integrable_overshoot hG h0 hΛ hb hD] with T hlt hwin hT hN hIE
  intro u hu huwin
  have hL := Real.log_pos hT
  have hTp := zero_lt_one.trans hT
  have hNp : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hN
  let q := u / Real.log T
  have hq : |q| ≤ w T := by
    dsimp [q]; rw [abs_div, abs_of_pos hL]; exact (div_le_iff₀ hL).mpr huwin
  have hq₀ : 0 < q ^ 2 := sq_pos_of_ne_zero (div_ne_zero hu hL.ne')
  have hraw := ordinate_landau_le_stopLoss_integral hT.le q
  rw [show q * Real.log T = u from div_mul_cancel₀ _ hL.ne'] at hraw
  simp_rw [mul_assoc (q ^ 2)] at hraw
  rw [intervalIntegral.integral_const_mul] at hraw
  have hJ' := stopLoss_integral_le_profile_add_overshoot h0 (B := Real.log T / 2)
    (div_nonneg hL.le (by norm_num))
    hq hwin.2 (integrable_band hG h0 ((abs_of_nonneg hwin.1).trans_le hwin.2) hI) hIE
  calc
    _ = ((Ncount 0 T : ℝ) / (T * Real.log T)) *
      ((‖ordinateSum T u - landauSum T u‖ / (Ncount 0 T : ℝ)) / q ^ 2) := by
      dsimp [q]; field_simp [hL.ne', hTp.ne', hNp.ne', hu] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (((div_le_iff₀ hq₀).mpr (by simpa only [mul_comm (q ^ 2)] using hraw)).trans hJ')
      (div_nonneg hNp.le (mul_nonneg hTp.le hL.le))
    _ < C := hlt

/-- The energy normalization contains twice the unweighted stop-loss integral. -/
theorem eventually_horizontalEnergy_of_stopLoss {G : ℝ → ℝ} (hG : Measurable G)
    (h0 : ∀ t, 0 ≤ t → 0 ≤ G t) (hstr : EventualStrikeBound G)
    {b C : ℝ} (hb : 0 < b) (hD : UniformSelbergDensity b)
    (hI : IntegrableOn G (Ioi (0 : ℝ))) (hC : stopLossIntegral G 0 / Real.pi < C) :
    ∀ᶠ T : ℝ in atTop, Real.log T * horizontalEnergy T / T < C := by
  let E := fun T => stopLossIntegral (fun t => max (microscopicExcess T t - G t) 0) 0
  have hE : Tendsto E atTop (𝓝 0) :=
    tendsto_weighted_stopLoss_overshoot hG hstr (by simpa using hb) hD
  have hJ : Tendsto (fun T : ℝ => 2 * (stopLossIntegral G 0 + E T)) atTop
      (𝓝 (2 * stopLossIntegral G 0)) := by
    simpa using (tendsto_const_nhds.add hE).const_mul 2
  have hlim := count_div_height_log_limit.mul hJ
  have hC' : 1 / (2 * Real.pi) * (2 * stopLossIntegral G 0) < C := by
    convert hC using 1 <;> ring
  filter_upwards [hlim.eventually_lt_const hC', eventually_gt_atTop (1 : ℝ), eventually_count_pos,
    eventually_integrable_overshoot hG h0 (Λ := 0) le_rfl hb hD] with T hlt hT hN hIE
  have hL := Real.log_pos hT
  have hTp := zero_lt_one.trans hT
  have hNp : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hN
  have hJ' := stopLoss_integral_le_profile_add_overshoot h0 (T := T) (q := 0) (w := 0) (Λ := 0)
    (B := Real.log T / 2) (by positivity) (by simp) le_rfl (by simpa using hI) hIE
  simp only [zero_mul, Real.cosh_zero, one_mul] at hJ'
  have hid := scaled_horizontalEnergy_eq_stopLoss_integral hT.le
  rw [intervalIntegral.integral_const_mul] at hid
  calc
    _ = ((Ncount 0 T : ℝ) / (T * Real.log T)) *
      (horizontalEnergy T / (Ncount 0 T : ℝ) * Real.log T ^ 2) := by
      field_simp [hL.ne', hTp.ne', hNp.ne'] <;> ring
    _ ≤ _ := by
      rw [hid]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ' (by norm_num : (0 : ℝ) ≤ 2))
        (div_nonneg hNp.le (mul_nonneg hTp.le hL.le))
    _ < C := hlt

theorem fractionStopLoss_integrable {d Λ : ℝ} (hd : 0 ≤ d) (hΛ : 0 ≤ Λ) (hΛa : Λ < 8 / 7) :
    IntegrableOn (fun t => Real.cosh (Λ * t) * fractionStopLossProfile d t) (Ioi (0 : ℝ)) := by
  apply (integrableOn_cosh_of_exp (M := 267 / 250) (a := 8 / 7) (R := 0)
    (fractionStopLoss_measurable hd) le_rfl (by simpa [abs_of_nonneg hΛ] : |Λ| ≤ Λ) hΛa ?_).1
  intro t ht
  have h := fractionStopLoss_bounds hd ht
  exact ⟨h.1, h.2.trans (by simpa only [neg_mul] using conreyStopLossProfile_le_endpoint ht)⟩

/-- A positive cosh tilt dominates the quadratic strike weight on the whole half-line. -/
private theorem square_le_cosh_tilt {r : ℝ} (hr : 0 < r) (v : ℝ) :
    v ^ 2 ≤ (2 / r ^ 2) * Real.cosh (r*v) := by
  have h := Real.sq_div_two_le_cosh_sub_one (r*v)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr)]
  nlinarith only [h]

/-- A strict upper bound on the weighted envelope area holds eventually for the
actual fourth moment. Only the positive overshoot is sent to zero. -/
theorem eventual_scaled_fourthMoment_of_strikeBound {G : ℝ → ℝ} (hG : Measurable G)
    (hpos : ∀ v, 0 ≤ v → 0 ≤ G v) (hs : EventualStrikeBound G)
    (hint : IntegrableOn (fun v => v ^ 2 * G v) (Ioi (0 : ℝ)))
    {a : ℝ} (ha : 0 < a) (hD : UniformSelbergDensity a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (Real.log T)^4 * displacementMoment T 4 ≤
      12 * (∫ v in Ioi (0 : ℝ), v ^ 2 * G v) + ε := by
  let r := a / 2
  have hr : 0 < r := half_pos ha
  have hra : r < a := half_lt_self ha
  let e (T v : ℝ) := Real.cosh (r*v) * max (microscopicExcess T v - G v) 0
  let c := 2 / r ^ 2
  have hlim := (tendsto_weighted_stopLoss_overshoot hG hs
    (by rwa [abs_of_pos hr] : |r| < a) hD).const_mul (12*c)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hε,
    eventually_integrable_overshoot hG hpos hr.le hra hD, eventually_ge_atTop (1 : ℝ)]
    with T hterr hie hT
  have hi : IntegrableOn (fun v => v ^ 2 * G v + c * e T v) (Ioi (0 : ℝ)) :=
    hint.add (hie.const_mul c)
  have hcompare (v : ℝ) : v ^ 2 * microscopicExcess T v ≤ v ^ 2*G v + c*e T v := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (microscopicExcess T v - G v) 0) (sq_nonneg v)
    have h2 := mul_le_mul_of_nonneg_right (square_le_cosh_tilt hr v)
      (le_max_right (microscopicExcess T v - G v) 0)
    dsimp only [e, c]
    linarith only [h1, h2]
  have hS : IntegrableOn (fun v => v ^ 2 * microscopicExcess T v) (Ioi (0 : ℝ)) := by
    apply hi.mono' (by unfold microscopicExcess; fun_prop)
    filter_upwards with v
    have hnn := mul_nonneg (sq_nonneg v) (microscopicExcess_nonnegative T v)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hcompare v
  have hJ := setIntegral_mono_on hS hi measurableSet_Ioi (fun v _ => hcompare v)
  rw [integral_add hint (hie.const_mul c), integral_const_mul] at hJ
  rw [scaled_fourthMoment_eq_stopLoss_integral hT]
  change 12*c * (∫ v in Ioi (0 : ℝ), e T v) < ε at hterr
  linarith only [hJ, hterr]

/-- Finiteness of the quadratic PRZZ envelope area. -/
theorem fractionStopLoss_square_integrable {d : ℝ} (hd : 0 ≤ d) :
    IntegrableOn (fun v => v ^ 2 * fractionStopLossProfile d v) (Ioi (0 : ℝ)) := by
  have h := (fractionStopLoss_integrable (Λ := 1) hd (by norm_num) (by norm_num)).const_mul 2
  apply h.mono' (((show Measurable (fun v : ℝ => v ^ 2) by fun_prop).mul
    (fractionStopLoss_measurable hd)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  have hp := (fractionStopLoss_bounds hd (show 0 ≤ v from hv.le)).1
  change ‖v ^ 2 * fractionStopLossProfile d v‖ ≤
    2 * (Real.cosh (1 * v) * fractionStopLossProfile d v)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
  simpa only [one_pow, div_one, mul_assoc] using
    (mul_le_mul_of_nonneg_right (square_le_cosh_tilt (r := 1) (by norm_num) v) hp)

/-- PRZZ or any other explicitly supplied line proportion, and a single
strictly larger density slope, suffice for the full simultaneous transfer. -/
theorem eventually_fractionStopLoss_uniform_transfer (hF : ConreyStopLossHypothesis)
    {d Λ b C k : ℝ} (hd : 0 ≤ d)
    (hp : ∀ e : ℝ, 0 < e → ∀ᶠ T : ℝ in atTop, strictTail T 0 / (Ncount 0 T : ℝ) ≤ d + e)
    (hΛ : 0 ≤ Λ) (hΛa : Λ < 8 / 7) (hb : Λ < b) (hD : UniformSelbergDensity b)
    {w : ℝ → ℝ} (hw : Tendsto w atTop (𝓝 k))
    (hband : ∀ᶠ T : ℝ in atTop, 0 ≤ w T ∧ w T ≤ Λ)
    (hC : 1 / (2 * Real.pi) * stopLossIntegral (fractionStopLossProfile d) k < C) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, u ≠ 0 → |u| ≤ w T * Real.log T →
      Real.log T * (‖ordinateSum T u - landauSum T u‖ / T) / u ^ 2 < C :=
  eventually_uniform_frequency_transfer (fractionStopLoss_measurable hd)
    (fun _ ht => (fractionStopLoss_bounds hd ht).1) (fractionStopLoss_strikeBound hF hp)
    hw hband hΛ hb hD (fractionStopLoss_integrable hd hΛ hΛa) hC

/-- Limsup of the actual simultaneous supremum on a positive fixed band. -/
theorem fractionStopLoss_frequency_limsup (hF : ConreyStopLossHypothesis)
    {d width b : ℝ} (hd : 0 ≤ d)
    (hp : ∀ e : ℝ, 0 < e → ∀ᶠ T : ℝ in atTop, strictTail T 0 / (Ncount 0 T : ℝ) ≤ d + e)
    (hw : 0 < width) (hwa : width < 8 / 7) (hwb : width < b) (hD : UniformSelbergDensity b) :
    limsup (fun T : ℝ => sSup ((fun u : ℝ =>
      Real.log T * (‖ordinateSum T u - landauSum T u‖ / T) / u ^ 2) ''
        {u : ℝ | u ≠ 0 ∧ |u| ≤ width * Real.log T})) atTop ≤
      1 / (2 * Real.pi) * stopLossIntegral (fractionStopLossProfile d) width := by
  let c := 1 / (2 * Real.pi) * stopLossIntegral (fractionStopLossProfile d) width
  let V := fun T : ℝ => ((fun u : ℝ => Real.log T *
    (‖ordinateSum T u - landauSum T u‖ / T) / u ^ 2) '' {u : ℝ | u ≠ 0 ∧ |u| ≤ width * Real.log T})
  change limsup (fun T => sSup (V T)) atTop ≤ c
  have hup (C : ℝ) (hC : c < C) : ∀ᶠ T : ℝ in atTop, ∀ x ∈ V T, x ≤ C := by
    have h := eventually_fractionStopLoss_uniform_transfer hF hd hp hw.le hwa hwb hD
      (w := fun _ => width) tendsto_const_nhds (.of_forall (fun _ => ⟨hw.le, le_rfl⟩)) hC
    filter_upwards [h] with T hT
    rintro _ ⟨u, hu, rfl⟩
    exact (hT u hu.1 hu.2).le
  have hmem (T : ℝ) (hT : 1 < T) :
      ∃ x ∈ V T, 0 ≤ x := by
    let u := width * Real.log T
    have hu : 0 < u := mul_pos hw (Real.log_pos hT)
    refine ⟨_, ⟨u, ⟨hu.ne', (abs_of_pos hu).le⟩, rfl⟩, ?_⟩
    exact div_nonneg (mul_nonneg (Real.log_pos hT).le
      (div_nonneg (norm_nonneg _) (zero_lt_one.trans hT).le)) (sq_nonneg _)
  have hlo : ∀ᶠ T : ℝ in atTop, 0 ≤ sSup (V T) := by
    filter_upwards [hup (c + 1) (by linarith), eventually_gt_atTop (1 : ℝ)] with T hT h1
    obtain ⟨x, hx, hx₀⟩ := hmem T h1
    exact hx₀.trans (le_csSup ⟨_, hT⟩ hx)
  by_contra! hlt
  obtain ⟨C, hcC, hCs⟩ := exists_between hlt
  apply (not_le.mpr hCs)
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlo)
  filter_upwards [hup C hcC, eventually_gt_atTop (1 : ℝ)] with T hT h1
  obtain ⟨x, hx, _⟩ := hmem T h1
  exact csSup_le ⟨x, hx⟩ hT

end RiemannResearch.Analysis.ActualZeroOrdinate
