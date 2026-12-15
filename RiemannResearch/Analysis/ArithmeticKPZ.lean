/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParabolicGrowth
import RiemannResearch.Analysis.IntegratedThetaActualDisplacement
import RiemannResearch.Analysis.IntegratedThetaCutoff
import RiemannResearch.Analysis.IntegratedThetaGaussianPassage
import RiemannResearch.Analysis.IntegratedThetaPrimePowerCorrection
import RiemannResearch.Analysis.IntegratedThetaTraceHolder
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.IntegratedThetaPrimeCriterion
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Consequences
import RiemannResearch.Analysis.RunPrimeCriterion

/-!
# Zeta zeros as initial data for parabolic growth

Source: Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/kpz.html
for the target and normalizations. Use the existing signed cutoff and half-Hölder
estimates in place of retuning a Gaussian transform. The comparison of integrated
Chebyshev error and the trace is explicitly a hypothesis where needed, as in
IntegratedThetaPrimeCriterion. The PNT endpoint uses no such hypothesis.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.ArithmeticKPZ
open IntegratedThetaHeatTrace PrimePhasePassage.SharedArray IntegratedThetaPrimePassage
/-- Peaks at every large spatial cutoff persist on an interval whose length
costs an arbitrarily small exponential loss as p increases to the supremum. -/
theorem peak_interval (p : ℝ) (hp : 0 < p) (hpD : p < maximalDisplacement) :
    ∀ᶠ U : ℝ in atTop, ∃ u : ℝ, 0 ≤ u ∧ u ≤ U ∧
      ∀ v ∈ Set.Icc (u - Real.exp (-(4*(maximalDisplacement-p))*U)) u,
        0 ≤ v ∧ Real.exp (p*U) ≤ trace 0 v := by
  let D := maximalDisplacement
  let q := (D+p)/2
  change p < D at hpD
  have hpq : p < q := by dsimp [q]; linarith
  have hqD : q < D := by dsimp [q]; linarith
  have hq := hp.trans hpq
  obtain ⟨z,hz⟩ := exists_right_displacement hq.le hqD
  let δ := displacement z
  change q < δ at hz
  have hd := hq.trans hz
  let η := (δ-q)/(4*δ)
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  have he : η*δ=(δ-q)/4 := by dsimp [η]; field_simp
  have hη4 : η ≤ 1/4 := by
    change (δ-q)/(4*δ) ≤ 1/4
    exact (div_le_iff₀ (by positivity : 0 < 4*δ)).mpr (by linarith)
  have hgap : q < (1-η)*δ := by linarith
  obtain ⟨U₀,hU₀⟩ := positive_below_every_cutoff z η q hη (by linarith) hq.le hgap
  obtain ⟨V,_,hV⟩ := eventual_exponential_gap 1 (holderConstant+1) q p (by norm_num)
    (by linarith [holderConstant_nonneg]) hpq
  filter_upwards [eventually_ge_atTop U₀,eventually_ge_atTop V,eventually_ge_atTop (2:ℝ)]
    with U h1 h2 h3
  obtain ⟨u,hlo,hu,hm⟩ := hU₀ U h1
  have hU : 0 ≤ U := by linarith
  have hu1 : 1 ≤ u := by nlinarith [mul_le_mul_of_nonneg_right hη4 hU]
  have hu0 : 0 ≤ u := by linarith
  refine ⟨u,hu0,hu,?_⟩
  intro v hv
  rcases hv with ⟨hv,hvu⟩
  change u - Real.exp (-(4*(D-p))*U) ≤ v at hv
  have hl : |v-u| ≤ Real.exp (-(4*(D-p))*U) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hvu)]
    linarith
  have hsmall : Real.exp (-(4*(D-p))*U) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hU)
  have hv0 : 0 ≤ v := by linarith
  refine ⟨hv0,?_⟩
  have hcont := trace_half_holder actual_displacement_le hu0
    (show 0 ≤ u+(v-u) by linarith) (hl.trans hsmall)
  rw [show u+(v-u)=v by ring] at hcont
  have hs : Real.sqrt |v-u| ≤ Real.exp ((p-D)*U) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le,hl.trans ?_⟩
    rw [pow_two, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hpD.le) hU]
  have hc := holderConstant_nonneg
  have hD : 0 ≤ D := maximalDisplacement_nonneg
  have hbound : holderConstant * Real.exp (D*u) * Real.sqrt |v-u| ≤
      holderConstant * Real.exp (p*U) := by
    calc
      _ ≤ holderConstant * Real.exp (D*U) * Real.exp ((p-D)*U) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hD)) hc)
          hs (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add, show D*U+(p-D)*U=p*U by ring]
  have hsub := (abs_le.mp (hcont.trans hbound)).1
  linarith only [hsub,hm,hV U h2]


/-- The site's complex series with an overall minus sign, immaterial to its norm.
Both signs of the ordinate and all analytic multiplicities are included. -/
def spectrum (u : ℝ) : ℂ := ∑' ρ : ActualZero, mode ρ u

private theorem mode_majorant {u : ℝ} (hu : 0 ≤ u) (ρ : ActualZero) :
    ‖mode ρ u‖ ≤ coeffRe ρ * (2*Real.exp (maximalDisplacement*u)) := by
  simp only [mode,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,center_re]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (actual_displacement_le ρ) hu)
  have h := mul_le_mul (coefficient_norm_le ρ) he (Real.exp_pos _).le
    (by have h' := coeffRe_pos ρ; positivity)
  linarith only [h]

theorem spectrum_bounds {u : ℝ} (hu : 0 ≤ u) :
    trace 0 u ≤ ‖spectrum u‖ ∧ ‖spectrum u‖ ≤
      (∑' ρ : ActualZero, coeffRe ρ) * (2*Real.exp (maximalDisplacement*u)) := by
  have hc := coeffRe_summable.mul_right (2 * Real.exp (maximalDisplacement*u))
  have hs : Summable (fun ρ : ActualZero => mode ρ u) :=
    Summable.of_norm_bounded hc (mode_majorant hu)
  have hre : (spectrum u).re = trace 0 u := by
    unfold spectrum trace
    rw [Complex.re_tsum hs]
    exact tsum_congr fun ρ => mode_re ρ u
  exact ⟨hre ▸ Complex.re_le_norm (spectrum u),
    tsum_of_norm_bounded (coeffRe_summable.hasSum.mul_right _) (mode_majorant hu)⟩

theorem measurable_spectrum : Measurable spectrum := by
  have : Countable ActualZero := by
    have h := coeffRe_summable.countable_support
    have hs : Function.support coeffRe = Set.univ :=
      Set.eq_univ_of_forall fun ρ => (coeffRe_pos ρ).ne'
    rw [hs] at h
    exact Set.countable_univ_iff.mp h
  exact Measurable.tsum (fun ρ : ActualZero => (show Continuous (mode ρ) by
    unfold mode; fun_prop).measurable)

/-- Tilt the initial mass by a nonnegative strip offset. -/
def tilt (F : ℝ → ℝ) (c x : ℝ) := 1 + Real.exp (-(c*|x|)) * F |x|

def zeroMass := tilt (fun u => ‖spectrum u‖)

def strip (c : ℝ) := max (maximalDisplacement-c) 0

theorem measurable_tilt {F : ℝ → ℝ} (hm : Measurable F) (c : ℝ) :
    Measurable (tilt F c) := by
  unfold tilt
  fun_prop

theorem measurable_zeroMass (c : ℝ) : Measurable (zeroMass c) :=
  measurable_tilt measurable_spectrum.norm c

theorem tilt_envelope {F : ℝ → ℝ} {B D c : ℝ}
    (hB : 0 ≤ B) (h : ∀ u : ℝ, 0 ≤ u → 0 ≤ F u ∧ F u ≤ B * Real.exp (D*u)) :
    Envelope (tilt F c) (max (D-c) 0) := by
  refine ⟨1+B,by positivity,fun x => ?_⟩
  obtain ⟨hx0,hx⟩ := h |x| (abs_nonneg x)
  have hz := mul_le_mul_of_nonneg_left hx (Real.exp_pos (-(c*|x|))).le
  rw [mul_left_comm, ← Real.exp_add, show -(c*|x|)+D*|x|=(D-c)*|x| by ring] at hz
  have he := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left (D-c) 0) (abs_nonneg x))
  have ho := Real.one_le_exp_iff.mpr (mul_nonneg (le_max_right (D-c) 0) (abs_nonneg x))
  unfold tilt
  exact ⟨le_add_of_nonneg_right (by positivity),
    by linarith only [hz,ho,mul_le_mul_of_nonneg_left he hB]⟩

theorem zero_envelope (c : ℝ) : Envelope (zeroMass c) (strip c) := by
  have h : 0 ≤ ∑' ρ : ActualZero, coeffRe ρ := tsum_nonneg fun ρ => (coeffRe_pos ρ).le
  apply tilt_envelope (B := (∑' ρ : ActualZero, coeffRe ρ)*2) (by positivity)
  intro u hu
  exact ⟨norm_nonneg _,by rw [mul_assoc]; exact (spectrum_bounds hu).2⟩

/-- A bounded additive error on the untilted series costs no limiting speed. -/
theorem tilt_peaks {F : ℝ → ℝ} {c E : ℝ} (hc : 0 ≤ c) (hE : 0 ≤ E)
    (h : ∀ u : ℝ, 0 ≤ u → trace 0 u ≤ F u + E) : Peaks (tilt F c) (strip c) := by
  intro p hp hpd
  have hd : maximalDisplacement - c > 0 := by
    by_contra! hh
    rw [strip,max_eq_right hh] at hpd
    linarith
  rw [strip,max_eq_left hd.le] at hpd ⊢
  let q := (p+c+maximalDisplacement)/2
  have hq : p+c < q := by unfold q; linarith
  have hqD : q < maximalDisplacement := by unfold q; linarith
  obtain ⟨V,_,hV⟩ := eventual_exponential_gap 1 (1+E) q (p+c) (by norm_num)
    (by positivity) hq
  filter_upwards [peak_interval q (by linarith) hqD, eventually_ge_atTop V,
    eventually_ge_atTop (0:ℝ)] with U hpeak hUV hU
  obtain ⟨u,hu,huU,hpeak⟩ := hpeak
  refine ⟨u,hu,huU,?_⟩
  intro v hv
  have hw : Real.exp (-(4*(maximalDisplacement-c-p))*U) ≤
      Real.exp (-(4*(maximalDisplacement-q))*U) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hU)
  obtain ⟨hv0,hl⟩ := hpeak v ⟨by linarith [hv.1],hv.2⟩
  refine ⟨hv0,?_⟩
  have hcU : 1 ≤ Real.exp ((p+c)*U) := Real.one_le_exp_iff.mpr (by positivity)
  have hlow : Real.exp ((p+c)*U) ≤ F v := by
    linarith only [hl,h v hv0,hV U hUV,mul_le_mul_of_nonneg_left hcU hE]
  unfold tilt
  rw [abs_of_nonneg hv0]
  calc
    _ ≤ Real.exp (-(c*v))*Real.exp ((p+c)*U) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (hv.2.trans huU) hc])
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hlow (Real.exp_pos (-(c*v))).le]

theorem zero_peaks {c : ℝ} (hc : 0 ≤ c) : Peaks (zeroMass c) (strip c) :=
  tilt_peaks (F := fun u => ‖spectrum u‖) hc (le_refl 0) fun _ hu => by
    rw [add_zero]; exact (spectrum_bounds hu).1


theorem strip_zero_iff {c : ℝ} :
    (strip c) ^ 2 / 4 = 0 ↔ maximalDisplacement ≤ c := by
  constructor
  · intro h
    have h0 : strip c = 0 := by nlinarith
    have hle : maximalDisplacement-c ≤ strip c := le_max_left _ _
    linarith
  · intro h
    rw [strip, max_eq_right (sub_nonpos.mpr h)]
    norm_num

theorem zero_speed_iff (H : ℝ → ℝ) {c : ℝ}
    (h : Speed H ((strip c) ^ 2 / 4)) :
    Speed H 0 ↔ maximalDisplacement ≤ c := by
  rw [← strip_zero_iff]
  exact ⟨fun hz => tendsto_nhds_unique h hz,fun he => by rwa [he] at h⟩

variable {K : ℝ → ℝ → ℝ}

theorem zero_airy_speed (hK : Shape K) {c : ℝ} (hc : 0 ≤ c) :
    Speed (airy (zeroMass c) K) ((strip c) ^ 2 / 4) :=
  airy_speed (le_max_right _ _) (zero_envelope c) (zero_peaks hc) hK

theorem zero_kpz_speed (hK : Shape K) (hk : ∀ t, Measurable (K t)) {c : ℝ} (hc : 0 ≤ c) :
    Speed (kpz (zeroMass c) K) ((strip c) ^ 2 / 4) :=
  kpz_speed (le_max_right _ _) (zero_envelope c) (zero_peaks hc) hK (measurable_zeroMass c) hk

theorem airy_zero_iff_RH (hK : Shape K) :
    Speed (airy (zeroMass 0) K) 0 ↔ RiemannHypothesis := by
  rw [zero_speed_iff _ (zero_airy_speed hK le_rfl), ← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => le_antisymm h maximalDisplacement_nonneg, fun h => h.le⟩

theorem kpz_zero_iff_RH (hK : Shape K) (hk : ∀ t, Measurable (K t)) :
    Speed (kpz (zeroMass 0) K) 0 ↔ RiemannHypothesis := by
  rw [zero_speed_iff _ (zero_kpz_speed hK hk le_rfl), ← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => le_antisymm h maximalDisplacement_nonneg, fun h => h.le⟩

open PrimeRuns in
theorem speeds_iff_prime_runs (hK : Shape K) (hk : ∀ t, Measurable (K t)) :
    (Speed (airy (zeroMass 0) K) 0 ∧ Speed (kpz (zeroMass 0) K) 0) ↔
      LongRuns (fun n => sampled runPrimeSum n ≤ sampled runMain n) := by
  rw [airy_zero_iff_RH hK,kpz_zero_iff_RH hK hk,prime_runs_iff_RH,and_self]

open PrimeRuns in
theorem speeds_iff_sparse (hK : Shape K) (hk : ∀ t, Measurable (K t))
    {c : ℝ} (hc : 0 ≤ c) :
    (Speed (airy (zeroMass c) K) 0 ∧ Speed (kpz (zeroMass c) K) 0) ↔
      SparseIntervals (upperPrimeOvershoot c) := by
  rw [zero_speed_iff _ (zero_airy_speed hK hc),zero_speed_iff _ (zero_kpz_speed hK hk hc),
    upper_overshoots_iff_strip hc,and_self]

theorem deterministic_iff_RH :
    (Speed (airy (zeroMass 0) (fun t x => -(x^2/t))) 0 ∧
     Speed (kpz (zeroMass 0) (fun t x => -(x^2/t))) 0) ↔ RiemannHypothesis := by
  rw [airy_zero_iff_RH parabola_shape, kpz_zero_iff_RH parabola_shape (by intro t; fun_prop),
    and_self]

/-- The actual integrated Chebyshev profile is continuous on the full log line. -/
theorem psi_continuous : Continuous (fun u : ℝ => psiReward (Real.exp u)) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => Chebyshev.psi t - t) volume a b :=
    fun a b => Chebyshev.psi_mono.intervalIntegrable.sub
      (continuous_id.intervalIntegrable a b)
  have hc : Continuous (fun u : ℝ => ∫ t in (2 : ℝ)..Real.exp u, Chebyshev.psi t - t) :=
    (intervalIntegral.continuous_primitive hi 2).comp Real.continuous_exp
  have hd : Continuous (fun u : ℝ => (Real.exp u) ^ (3 / 2 : ℝ)) := by
    simp only [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    exact Real.continuous_exp.comp (continuous_id.mul continuous_const)
  exact hc.div hd (fun _ => (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne')


/-- The PNT gives little-o at the unconditional outer exponent.
This still permits every positive exponent below one half. -/
theorem psi_scaled_tendsto :
    Tendsto (fun u : ℝ => psiReward (Real.exp u) / Real.exp ((1/2)*u)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,hC,hbound⟩ :=
    RiemannResearch.NumberTheory.PrimeNumberTheorem.R_linear_bound (ε/2) (half_pos hε)
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (C / (ε/2)))] with u hx hux
  have hp := Real.exp_pos u
  have hc : C < Real.exp u * (ε/2) := (div_lt_iff₀ (half_pos hε)).mp hux
  have hd : 0 < Real.exp u ^ (3/2:ℝ) := Real.rpow_pos_of_pos hp _
  change dist (psiReward (Real.exp u) / Real.exp ((1/2)*u)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (Real.exp_pos _),
    div_lt_iff₀ (Real.exp_pos _), psiReward, abs_div, abs_of_pos hd, div_lt_iff₀ hd,
    ← Real.norm_eq_abs]
  calc
    _ ≤ (ε/2 * Real.exp u + C) * |Real.exp u - 2| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le hx] at ht
      rw [Real.norm_eq_abs]
      exact (hbound t (by linarith [ht.1])).trans
        (add_le_add (mul_le_mul_of_nonneg_left ht.2 (half_pos hε).le) (le_refl C))
    _ ≤ (ε/2 * Real.exp u + C) * Real.exp u := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ < ε * Real.exp u * Real.exp u :=
      mul_lt_mul_of_pos_right (by linarith only [hc]) hp
    _ = ε * Real.exp ((1/2)*u) * Real.exp u ^ (3/2:ℝ) := by
      rw [Real.rpow_def_of_pos hp, Real.log_exp, mul_assoc, mul_assoc,
        ← Real.exp_add, ← Real.exp_add, show u + u = 1 / 2 * u + u * (3 / 2) by ring]


/-- Exact initial signal in the integrated Chebyshev convention. At X=exp u
the 2 X^(-3/2) accounts for the primitive starting at 2 instead of 0. -/
def primeSignal (u : ℝ) := |psiReward (Real.exp u) - 2 * Real.exp (-(3/2)*u)|

def primeMass := tilt primeSignal

theorem prime_continuous : Continuous primeSignal := by
  unfold primeSignal
  exact (psi_continuous.sub (by fun_prop)).abs

theorem prime_measurable (c : ℝ) : Measurable (primeMass c) :=
  measurable_tilt prime_continuous.measurable c

theorem prime_scaled_tendsto :
    Tendsto (fun u : ℝ => primeSignal u / Real.exp ((1/2)*u)) atTop (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ => 2 * Real.exp (-(2*u))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))).const_mul (2:ℝ)
  have h := (psi_scaled_tendsto.sub ht).abs
  simp only [sub_zero, abs_zero] at h
  refine h.congr' (Eventually.of_forall fun u => ?_)
  change _ = |psiReward (Real.exp u) - 2 * Real.exp (-(3/2)*u)| / Real.exp ((1/2)*u)
  rw [show |psiReward (Real.exp u) - 2 * Real.exp (-(3/2)*u)| / Real.exp ((1/2)*u) =
      |(psiReward (Real.exp u) - 2 * Real.exp (-(3/2)*u))/Real.exp ((1/2)*u)| by
        rw [abs_div,abs_of_pos (Real.exp_pos _)]]
  rw [sub_div, mul_div_assoc, ← Real.exp_sub,show -(3/2)*u-1/2*u= -(2*u) by ring]

theorem prime_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 0 ≤ u → primeSignal u ≤ B * Real.exp ((1/2)*u) := by
  let f (u : ℝ) := primeSignal u / Real.exp ((1/2)*u)
  have hc : Continuous f := prime_continuous.div (by fun_prop) (fun _ => (Real.exp_pos _).ne')
  obtain ⟨V,hV⟩ := eventually_atTop.1 (prime_scaled_tendsto.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_max_left (0:ℝ) V)) hc.continuousOn
  refine ⟨max 1 (f x),le_trans zero_le_one (le_max_left _ _),fun u hu => ?_⟩
  apply (div_le_iff₀ (Real.exp_pos _)).mp
  rcases le_total V u with h|h
  · exact (hV u h).le.trans (le_max_left _ _)
  · exact (hx (show u ∈ Icc 0 (max 0 V) from ⟨hu,h.trans (le_max_right _ _)⟩)).trans
      (le_max_right _ _)


theorem prime_half_envelope (c : ℝ) : Envelope (primeMass c) (max (1/2-c) 0) := by
  obtain ⟨B,hB,h⟩ := prime_bound
  exact tilt_envelope hB fun u hu => ⟨abs_nonneg _,h u hu⟩

/-- The PNT alone gives zero speed after damping at the outer endpoint.
No explicit formula and no critical-line hypothesis are used. -/
theorem prime_outer_zero (hK : Shape K) (hk : ∀ t, Measurable (K t))
    {c : ℝ} (hc : 1 / 2 ≤ c) :
    Speed (airy (primeMass c) K) 0 ∧ Speed (kpz (primeMass c) K) 0 := by
  have he := prime_half_envelope c
  rw [max_eq_right (sub_nonpos.mpr hc)] at he
  have hp : Peaks (primeMass c) 0 := fun _ h h' => False.elim (h.not_ge h'.le)
  constructor
  · simpa using airy_speed le_rfl he hp hK
  · simpa using kpz_speed le_rfl he hp hK (prime_measurable c) hk

theorem prime_untilted_upper (hK : Shape K) (hk : ∀ t, Measurable (K t))
    {b : ℝ} (hb : 1 / 16 < b) :
    ∀ᶠ t : ℝ in atTop, airy (primeMass 0) K t / t < b ∧ kpz (primeMass 0) K t / t < b := by
  have he := prime_half_envelope 0
  have h : (max (1/2-(0:ℝ)) 0)^2/4 < b := by norm_num; linarith
  exact (airy_upper he hK h).and (kpz_upper he hK (prime_measurable 0) hk h)


/-- For the exact parabola, PNT forces an unbounded saving in height over
the endpoint line t/16. This allows a positive speed, even speed 1/16. -/
theorem prime_parabolic_deficit :
    Tendsto (fun t : ℝ => airy (primeMass 0) (fun s x => -(x^2/s)) t - t/16)
      atTop atBot := by
  apply tendsto_atBot.2
  intro b
  have he : Tendsto (fun u : ℝ => 1 / Real.exp ((1/2)*u)) atTop (𝓝 0) := by
    have ht : Tendsto (fun u : ℝ => (1/2)*u) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 1/2)
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).congr' (Eventually.of_forall ?_)
    intro u
    change Real.exp (-((1/2)*u)) = 1 / Real.exp ((1/2)*u)
    simp only [Real.exp_neg,one_div]
  have hh := he.add prime_scaled_tendsto
  rw [zero_add] at hh
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hh.eventually_lt_const (Real.exp_pos b))
  have h := prime_half_envelope 0
  rw [sub_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1/2)] at h
  obtain ⟨C,hC,hz⟩ := h
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (16*(Real.log C + 1/2*U - b))] with t ht ht'
  apply sub_le_iff_le_add.mpr
  unfold airy
  apply ciSup_le
  intro x
  have hp : 0 < primeMass 0 x := zero_lt_one.trans_le (hz x).1
  change Real.log (primeMass 0 x) + -(x^2/t) ≤ b + t/16
  rcases le_total U |x| with hx|hx
  · have hl := hU |x| hx
    change 1 / Real.exp (1/2*|x|) + primeSignal |x| / Real.exp (1/2*|x|) <
      Real.exp b at hl
    rw [← add_div,div_lt_iff₀ (Real.exp_pos _),← Real.exp_add] at hl
    have hm : primeMass 0 x < Real.exp (b+1/2*|x|) := by
      simpa only [primeMass,tilt,zero_mul,neg_zero,Real.exp_zero,one_mul] using hl
    have hlog := Real.log_le_log hp hm.le
    rw [Real.log_exp] at hlog
    linarith only [hlog,square_loss x (1/2) t ht,
      div_nonneg (sq_nonneg (|x|-(1/2)*t/2)) ht.le]
  · have hlog := Real.log_le_log hp (hz x).2
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
    linarith only [hlog,ht',hx,div_nonneg (sq_nonneg x) ht.le]

#print axioms prime_parabolic_deficit

/-- Bounded-remainder explicit formula only. No assertion about a zero-free
half-plane is included in this input. -/
theorem prime_comparison (hf : IntegratedPsiFormula) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ u : ℝ, 0 ≤ u →
      trace 0 u ≤ primeSignal u + E ∧ primeSignal u ≤ |trace 0 u| + E := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB,hb⟩ := prime_bound
  let S := ∑' ρ : ActualZero, coeffRe ρ
  have hs : 0 ≤ S := tsum_nonneg fun ρ => (coeffRe_pos ρ).le
  let D := maximalDisplacement
  let E := max (|A|+2) (S*(2*Real.exp (D*Real.log 2)) + B*Real.exp (1/2*Real.log 2))
  have hE : |A|+2 ≤ E := le_max_left _ _
  refine ⟨E,by linarith [abs_nonneg A],fun u hu => ?_⟩
  rcases le_total (Real.log 2) u with h|h
  · have hx : 2 ≤ Real.exp u := by
      simpa [Real.exp_log (by norm_num : (0:ℝ)<2)] using Real.exp_le_exp.mpr h
    have hz := hA _ hx
    rw [Real.log_exp] at hz
    have h1 : |psiReward (Real.exp u) - 2 * Real.exp (-(3/2)*u) - trace 0 u| ≤ E := by
      have h2 : Real.exp (-(3/2)*u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      apply abs_le.mpr
      constructor <;> linarith [(abs_le.mp hz).1,(abs_le.mp hz).2,le_abs_self A,
        Real.exp_pos (-(3/2)*u)]
    unfold primeSignal
    have hr := abs_le.mp h1
    constructor
    · linarith only [hr.1, le_abs_self (psiReward (Real.exp u)-2*Real.exp (-(3/2)*u))]
    · exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans h1)
  · have ht := trace_zero_abs_le_displacement hu
    have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h maximalDisplacement_nonneg)
    have ht' : |trace 0 u| ≤ S*(2*Real.exp (D*Real.log 2)) :=
      ht.trans (mul_le_mul_of_nonneg_left (by unfold D; linarith) hs)
    have hp := (hb u hu).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show 1/2*u ≤ 1/2*Real.log 2 by linarith)) hB)
    have hs' : S*(2*Real.exp (D*Real.log 2)) + B*Real.exp (1/2*Real.log 2) ≤ E :=
      le_max_right _ _
    have hn : 0 ≤ primeSignal u := abs_nonneg _
    constructor <;> linarith only [ht',hp,hs',hn,abs_nonneg (trace 0 u),le_abs_self (trace 0 u)]


theorem prime_speeds (hf : IntegratedPsiFormula) (hK : Shape K)
    (hk : ∀ t, Measurable (K t)) {c : ℝ} (hc : 0 ≤ c) :
    Speed (airy (primeMass c) K) ((strip c) ^ 2 / 4) ∧
    Speed (kpz (primeMass c) K) ((strip c) ^ 2 / 4) := by
  obtain ⟨E,hE,he⟩ := prime_comparison hf
  have hp : Peaks (primeMass c) (strip c) :=
    tilt_peaks hc hE (fun u hu => (he u hu).1)
  let S := ∑' ρ : ActualZero, coeffRe ρ
  have hs : 0 ≤ S := tsum_nonneg fun ρ => (coeffRe_pos ρ).le
  have hen : Envelope (primeMass c) (strip c) := by
    apply tilt_envelope (B := 2*S+E) (by positivity)
    intro u hu
    have hz := trace_zero_abs_le_displacement hu
    have hm := Real.one_le_exp_iff.mpr (mul_nonneg maximalDisplacement_nonneg hu)
    refine ⟨abs_nonneg _, (he u hu).2.trans ?_⟩
    change |trace 0 u| ≤ S * (2 * Real.exp (maximalDisplacement * u)) at hz
    linarith only [hz,mul_le_mul_of_nonneg_left hm hE]
  exact ⟨airy_speed (le_max_right _ _) hen hp hK,
    kpz_speed (le_max_right _ _) hen hp hK (prime_measurable _) hk⟩

theorem prime_zero_iff_RH (hf : IntegratedPsiFormula) (hK : Shape K)
    (hk : ∀ t, Measurable (K t)) :
    (Speed (airy (primeMass 0) K) 0 ↔ RiemannHypothesis) ∧
    (Speed (kpz (primeMass 0) K) 0 ↔ RiemannHypothesis) := by
  obtain ⟨ha,hp⟩ := prime_speeds hf hK hk (le_refl 0)
  rw [zero_speed_iff _ ha,zero_speed_iff _ hp, ← maximalDisplacement_eq_zero_iff_RH,
    and_self]
  exact ⟨fun h => le_antisymm h maximalDisplacement_nonneg, fun h => h.le⟩

#print axioms airy_zero_iff_RH
#print axioms kpz_zero_iff_RH
#print axioms deterministic_iff_RH
#print axioms speeds_iff_prime_runs
#print axioms prime_zero_iff_RH
#print axioms prime_outer_zero


/-- A little-o estimate at the outer exponent can coexist with strictly
positive undamped speed. These are comparison data, not the prime signal. -/
theorem endpoint_counterexample (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hK : Shape K) (hk : ∀ t, Measurable (K t)) :
    let Z := fun x : ℝ => Real.exp (r*|x|)
    Tendsto (fun u : ℝ => Z u / Real.exp (1/2*u)) atTop (𝓝 0) ∧
    Speed (airy Z K) (r^2/4) ∧ Speed (kpz Z K) (r^2/4) := by
  intro Z
  have he : Envelope Z r := by
    refine ⟨1,zero_lt_one,fun x => ⟨Real.one_le_exp_iff.mpr (by positivity),?_⟩⟩
    rw [one_mul]
  have hp : Peaks Z r := by
    intro p hp h
    filter_upwards [eventually_ge_atTop (r/(r-p)),eventually_ge_atTop (0:ℝ)] with U hu hu0
    have hw := Real.exp_le_one_iff.mpr
      (show -(4*(r-p))*U ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by linarith) hu0)
    have hc := (div_le_iff₀ (sub_pos.mpr h)).mp hu
    refine ⟨U,hu0,le_rfl,fun v hv => ?_⟩
    have hU : 1 ≤ U := by
      have h1 : 1 ≤ r/(r-p) := (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)
      exact h1.trans hu
    have h0 : U-1 ≤ v := by linarith [hv.1]
    have hv0 : 0 ≤ v := by linarith
    refine ⟨hv0,?_⟩
    unfold Z
    rw [abs_of_nonneg hv0]
    exact Real.exp_le_exp.mpr (by linarith only [hc,mul_le_mul_of_nonneg_left h0 hr.le])
  refine ⟨?_,airy_speed hr.le he hp hK,kpz_speed hr.le he hp hK (by unfold Z; fun_prop) hk⟩
  have ht : Tendsto (fun u : ℝ => (1/2-r)*u) atTop atTop :=
    tendsto_id.const_mul_atTop (sub_pos.mpr hr')
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  change Real.exp (-((1/2-r)*u)) = Real.exp (r*|u|)/Real.exp (1/2*u)
  rw [abs_of_nonneg hu, ← Real.exp_sub]; congr 1; ring


/-- Return to the physical SHE time t rather than the matched time 2t. -/
def centered (K : ℝ → ℝ → ℝ) (t x : ℝ) := K (t/2) x + t/48

theorem physical_kpz_speed (hs : Shape (centered K)) (hm : ∀ t, Measurable (K t))
    {c : ℝ} (hc : 0 ≤ c) :
    Speed (fun s => kpz (zeroMass c) K s + s/24) ((strip c)^2/2) := by
  have hk : ∀ t, Measurable (centered K t) := fun t => (hm (t/2)).add measurable_const
  have hh := zero_kpz_speed hs hk hc
  have ht : Tendsto (fun s : ℝ => 2*s) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  unfold Speed at hh
  have hlim := (hh.comp ht).const_mul (2:ℝ)
  rw [show 2*((strip c) ^ 2 / 4) = (strip c)^2/2 by ring] at hlim
  obtain ⟨_,_,hi⟩ := integral_bound (zero_envelope c) hs (measurable_zeroMass c) hk
    (show (strip c) ^ 2 / 4 < (strip c) ^ 2 / 4 + 1 by linarith)
  refine hlim.congr' ?_
  filter_upwards [ht.eventually hi,eventually_gt_atTop (0:ℝ)] with s hi hs'
  let f (x : ℝ) := zeroMass c x * Real.exp (centered K (2*s) x)
  have hfi : Integrable f := hi.1
  have hpos : 0 < ∫ x, f x := by
    have hnn : 0 ≤ f := fun x =>
      (mul_pos (pos_mass (zero_envelope c) x) (Real.exp_pos _)).le
    apply (integral_pos_iff_support_of_nonneg hnn hfi).2
    · have he : Function.support f = univ :=
        Set.eq_univ_of_forall fun x => (mul_pos (pos_mass (zero_envelope c) x)
          (Real.exp_pos _)).ne'
      rw [he]; simp
  have heq : (∫ x, f x) = (∫ x, zeroMass c x * Real.exp (K s x))*Real.exp (s/24) := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    unfold f centered
    rw [show 2*s/2 = s by ring, show 2*s/48 = s/24 by ring, Real.exp_add, mul_assoc]
  have hne : (∫ x, zeroMass c x * Real.exp (K s x)) ≠ 0 := by
    intro hz
    rw [heq,hz,zero_mul] at hpos
    exact lt_irrefl _ hpos
  change 2 * (Real.log (∫ x, f x) / (2*s)) = (kpz (zeroMass c) K s + s/24)/s
  rw [heq, Real.log_mul hne (Real.exp_pos _).ne',Real.log_exp]
  unfold kpz
  field_simp

/-- Random inputs are allowed on any common probability space. The only
stochastic providers are the two almost-sure kernel bounds and measurability. -/
theorem ae_speeds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → ℝ → ℝ → ℝ}
    (hA : ∀ᵐ ω ∂μ, Shape (A ω))
    (hB : ∀ᵐ ω ∂μ, Shape (centered (B ω)) ∧ ∀ s, Measurable (B ω s)) :
    ∀ᵐ ω ∂μ, ∀ c : ℝ, 0 ≤ c →
      Speed (airy (zeroMass c) (A ω)) ((strip c) ^ 2 / 4) ∧
      Speed (fun s => kpz (zeroMass c) (B ω) s + s/24) ((strip c)^2/2) := by
  filter_upwards [hA,hB] with ω ha hb
  exact fun _ hc => ⟨zero_airy_speed ha hc,physical_kpz_speed hb.1 hb.2 hc⟩

theorem single_sheet_iff_RH {S : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v, |S v 0 + v ^ 2| ≤ C * (1 + |v|)) :
    Speed (airy (zeroMass 0) (sheetKernel S)) 0 ↔ RiemannHypothesis :=
  airy_zero_iff_RH (sheet_shape hC h)

#print axioms endpoint_counterexample
#print axioms single_sheet_iff_RH
#print axioms ae_speeds

/-! ## A second arithmetic start made from finite prime runs

Charge a block of L successful tests, starting at a, the entry cost a + L
and slope 1 / (L+1). The empty block costs u, so indices beyond u have no
effect at position u. There is no explicit-formula provider in this route. -/

open PrimeRuns

def goodBlock (a L : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n < a + L → sampled runPrimeSum n ≤ sampled runMain n

def costs (u : ℝ) : Set ℝ :=
  {y | ∃ a L : ℕ, goodBlock a L ∧ y = (a:ℝ) + L + u / ((L:ℝ)+1)}

def cost (u : ℝ) := sInf (costs u)

def blockMass (x : ℝ) := Real.exp (cost |x|)

theorem empty_cost (u : ℝ) : u ∈ costs u := by
  exact ⟨0,0,fun _ h h' => by omega,by simp⟩

theorem cost_bound {u : ℝ} (hu : 0 ≤ u) : 0 ∈ lowerBounds (costs u) := by
  rintro y ⟨a,L,_,rfl⟩
  positivity

theorem cost_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ cost u :=
  le_csInf ⟨u, empty_cost u⟩ (cost_bound hu)

theorem cost_le {u : ℝ} (hu : 0 ≤ u) {a L : ℕ} (hg : goodBlock a L) :
    cost u ≤ (a:ℝ) + L + u / ((L:ℝ)+1) :=
  csInf_le (s := costs u) ⟨0,cost_bound hu⟩ ⟨a,L,hg,rfl⟩

theorem block_measurable : Measurable blockMass := by
  have h : Monotone (fun u : ℝ => cost (max u 0)) := by
    intro u v huv
    unfold cost
    apply le_csInf ⟨_,empty_cost _⟩
    rintro y ⟨a,L,hg,rfl⟩
    exact (cost_le (le_max_right u 0) hg).trans
      (add_le_add (le_refl _) (div_le_div_of_nonneg_right
        (max_le_max huv le_rfl) (by positivity)))
  have hm := h.measurable.comp (show Measurable (fun x : ℝ => |x|) by fun_prop)
  have hmax (x : ℝ) : max |x| 0 = |x| := max_eq_left (abs_nonneg x)
  simp only [Function.comp_def,hmax] at hm
  exact hm.exp

theorem block_envelope {a L : ℕ} (hg : goodBlock a L) :
    Envelope blockMass (1/((L:ℝ)+1)) := by
  refine ⟨Real.exp ((a:ℝ)+L),Real.exp_pos _,fun x => ?_⟩
  refine ⟨Real.one_le_exp_iff.mpr (cost_nonneg (abs_nonneg x)),?_⟩
  unfold blockMass
  rw [← Real.exp_add,one_div,inv_mul_eq_div]
  exact Real.exp_le_exp.mpr (cost_le (abs_nonneg x) hg)

/-- Infimum of the slopes of all successful blocks. -/
def blockSlope : ℝ :=
  sInf {r : ℝ | ∃ a L : ℕ, goodBlock a L ∧ r = 1/((L:ℝ)+1)}

theorem blockSlope_le {a L : ℕ} (h : goodBlock a L) :
    blockSlope ≤ 1/((L:ℝ)+1) := by
  unfold blockSlope
  refine csInf_le ?_ ⟨a,L,h,rfl⟩
  refine ⟨0,?_⟩
  rintro y ⟨a,L,_,rfl⟩
  positivity

theorem empty_good : goodBlock 0 0 := fun _ _ _ => by omega

theorem blockSlope_lower {d : ℝ}
    (h : ∀ a L : ℕ, goodBlock a L → d ≤ 1/((L:ℝ)+1)) : d ≤ blockSlope := by
  unfold blockSlope
  refine le_csInf ?_ ?_
  · exact ⟨_,0,0,empty_good,rfl⟩
  rintro y ⟨a,L,hg,rfl⟩
  exact h a L hg

theorem blockSlope_nonneg : 0 ≤ blockSlope := blockSlope_lower fun _ _ _ => by positivity

theorem blockSlope_zero_iff_RH : blockSlope = 0 ↔ RiemannHypothesis := by
  rw [← prime_runs_iff_RH]
  constructor
  · intro hz L
    by_contra hn
    have h : 1/((L:ℝ)+1) ≤ blockSlope := by
      apply blockSlope_lower
      intro a k hg
      have hk : k < L := by
        by_contra! h
        exact hn ⟨a,fun n ha hn => hg n ha (by omega)⟩
      exact one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.mpr hk.le) le_rfl)
    rw [hz] at h
    exact (by positivity : (0:ℝ) < 1/((L:ℝ)+1)).not_ge h
  · intro hr
    refine le_antisymm ?_ blockSlope_nonneg
    by_contra! h
    obtain ⟨L,hL⟩ := exists_nat_gt (1/blockSlope)
    obtain ⟨a,ha⟩ := hr L
    have hu := blockSlope_le (a := a) (L := L) ha
    have hi := (div_lt_iff₀ h).mp hL
    have hj := (le_div_iff₀ (by positivity : 0 < (L:ℝ)+1)).mp hu
    nlinarith

theorem block_peaks : Peaks blockMass blockSlope := by
  intro p hp h
  filter_upwards [eventually_ge_atTop (blockSlope/(blockSlope-p)),
    eventually_ge_atTop (0:ℝ)] with U hu hu0
  have hw := Real.exp_le_one_iff.mpr
    (show -(4*(blockSlope-p))*U ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by linarith) hu0)
  have hc := (div_le_iff₀ (sub_pos.mpr h)).mp hu
  refine ⟨U,hu0,le_rfl,fun v hv => ?_⟩
  have hU : 1 ≤ U := by
    have h1 : 1 ≤ blockSlope/(blockSlope-p) :=
      (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)
    exact h1.trans hu
  have h0 : U-1 ≤ v := by linarith [hv.1]
  have hv0 : 0 ≤ v := by linarith
  refine ⟨hv0,?_⟩
  unfold blockMass
  rw [abs_of_nonneg hv0]
  apply Real.exp_le_exp.mpr
  unfold cost
  apply le_csInf ⟨v,empty_cost v⟩
  rintro y ⟨a,L,hg,rfl⟩
  have hb := mul_le_mul_of_nonneg_right (blockSlope_le hg) hv0
  rw [one_div,inv_mul_eq_div] at hb
  linarith only [hc,hb,mul_le_mul_of_nonneg_left h0 blockSlope_nonneg,
    Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) L]

theorem block_upper_slope {b : ℝ} (hb : blockSlope ^ 2 / 4 < b) :
    ∃ d : ℝ, Envelope blockMass d ∧ d^2/4 < b := by
  have hc : Continuous (fun x : ℝ => x^2/4) := by fun_prop
  have hs : ∀ᶠ x : ℝ in 𝓝[>] blockSlope, x^2/4 < b :=
    (hc.continuousWithinAt : ContinuousWithinAt (fun x : ℝ => x^2/4)
      (Ioi blockSlope) blockSlope).eventually (gt_mem_nhds hb)
  have hp : ∀ᶠ x : ℝ in 𝓝[>] blockSlope, blockSlope < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hb'⟩ := (hp.and hs).exists
  change blockSlope < x at hx
  have hl : ¬ ∀ a L : ℕ, goodBlock a L → x ≤ 1/((L:ℝ)+1) :=
    fun h => hx.not_ge (blockSlope_lower h)
  push Not at hl
  obtain ⟨a,L,hg,hL⟩ := hl
  refine ⟨_,block_envelope hg,lt_of_le_of_lt ?_ hb'⟩
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hL.le 2) (by norm_num)

theorem block_speeds (hK : Shape K) (hk : ∀ t, Measurable (K t)) :
    Speed (airy blockMass K) (blockSlope ^ 2 / 4) ∧
    Speed (kpz blockMass K) (blockSlope ^ 2 / 4) := by
  have he := block_envelope empty_good
  constructor
  · apply tendsto_order.2
    refine ⟨fun _ hb => airy_lower blockSlope_nonneg he block_peaks hK hb,?_⟩
    intro b hb
    obtain ⟨_,h,h'⟩ := block_upper_slope hb
    exact airy_upper h hK h'
  · apply tendsto_order.2
    refine ⟨fun _ hb => kpz_lower blockSlope_nonneg he block_peaks hK block_measurable hk hb,?_⟩
    intro b hb
    obtain ⟨_,h,h'⟩ := block_upper_slope hb
    exact kpz_upper h hK block_measurable hk h'

/-- A prime-only initial condition with no integrated explicit formula premise. -/
theorem block_zero_iff_RH (hK : Shape K) (hk : ∀ t, Measurable (K t)) :
    (Speed (airy blockMass K) 0 ↔ RiemannHypothesis) ∧
    (Speed (kpz blockMass K) 0 ↔ RiemannHypothesis) := by
  have hz : ∀ H : ℝ → ℝ, Speed H (blockSlope ^ 2 / 4) →
      (Speed H 0 ↔ RiemannHypothesis) := by
    intro H h
    rw [← blockSlope_zero_iff_RH]
    constructor
    · intro h0
      have := tendsto_nhds_unique h h0
      nlinarith
    · intro he
      simpa [he] using h
  obtain ⟨ha,hb⟩ := block_speeds hK hk
  exact ⟨hz _ ha,hz _ hb⟩

#print axioms block_zero_iff_RH

end RiemannResearch.Analysis.ArithmeticKPZ
