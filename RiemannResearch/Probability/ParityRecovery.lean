import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.MeasureTheory.Function.Floor

/-!
# Recovery from the parity of scaled integer parts

Source: the parity recovery question in Integer Parts and Zeta (December 2026).
We use a compact average of a difference of two scales. Its Mellin transform
is holomorphic across the imaginary axis. Only the averaging kernel needs
decay, so neither the original variable nor its logarithm needs a moment.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace RiemannResearch.ParityRecovery

/-- Indicator that the integer part is odd. -/
def bit (x : ℝ) : ℝ := ((⌊x⌋ % 2 : ℤ) : ℝ)

@[fun_prop] theorem measurable_bit : Measurable bit :=
  (measurable_of_countable (fun z : ℤ => ((z % 2 : ℤ) : ℝ))).comp Int.measurable_floor

theorem bit_bounds (x : ℝ) : 0 ≤ bit x ∧ bit x ≤ 1 := by
  unfold bit
  exact_mod_cast (show 0 ≤ ⌊x⌋ % 2 ∧ ⌊x⌋ % 2 ≤ 1 by omega)

private def wave (x : ℝ) := bit x - bit (x / 2)

private theorem wave_bound (x : ℝ) : ‖wave x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  unfold wave
  constructor <;> linarith [bit_bounds x, bit_bounds (x/2)]

private theorem wave_period (x : ℝ) : wave (x+4) = wave x := by
  have b (t : ℝ) : bit (t+2) = bit t := by
    unfold bit
    rw [show t + 2 = t + 1 + 1 by ring, Int.floor_add_one, Int.floor_add_one]
    congr 1
    omega
  unfold wave
  rw [show (x+4)/2 = x/2+2 by ring, b, show x+4=x+2+2 by ring, b, b]

private theorem wave_int (a b : ℝ) : IntervalIntegrable wave volume a b := by
  apply intervalIntegrable_iff.mpr
  exact (integrableOn_const (C := (1:ℝ)) (by simp [uIoc])).mono'
    (by unfold wave; fun_prop) (ae_of_all _ wave_bound)

/-- A periodic triangular pulse obtained by integrating two parity scales. -/
private def tent (x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, wave u

private theorem tent_step {a b c : ℝ} (h : a ≤ b) (hc : ∀ u ∈ Ico a b, wave u = c) :
    tent b = tent a + (b-a)*c := by
  unfold tent
  rw [← intervalIntegral.integral_add_adjacent_intervals (wave_int 0 a) (wave_int a b)]
  congr 1
  rw [intervalIntegral.integral_of_le h, ← integral_Ico_eq_integral_Ioc]
  calc
    _ = ∫ _ in Ico a b, c := setIntegral_congr_fun measurableSet_Ico hc
    _ = _ := by simp [Real.volume_real_Ico_of_le h]

private theorem tent0 {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : tent x = 0 := by
  rw [tent_step (c := 0) hx]
  · simp [tent]
  rintro y ⟨hy,hy'⟩
  have hy0 : ⌊y⌋ = 0 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have hy1 : ⌊y/2⌋ = 0 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  simp [wave, bit, hy0, hy1]

private theorem tent1 {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ 2) : tent x = x-1 := by
  rw [tent_step (c := 1) hx, tent0 (by norm_num) le_rfl, zero_add, mul_one]
  rintro y ⟨hy,hy'⟩
  have hy0 : ⌊y⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have hy1 : ⌊y/2⌋ = 0 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  norm_num [wave, bit, hy0, hy1]

private theorem tent2 {x : ℝ} (hx : 2 ≤ x) (hu : x ≤ 3) : tent x = 3-x := by
  rw [tent_step (c := -1) hx, tent1 (by norm_num) le_rfl]
  · ring
  rintro y ⟨hy,hy'⟩
  have hy0 : ⌊y⌋ = 2 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have hy1 : ⌊y/2⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  norm_num [wave, bit, hy0, hy1]

private theorem tent3 {x : ℝ} (hx : 3 ≤ x) (hu : x ≤ 4) : tent x = 0 := by
  rw [tent_step (c := 0) hx, tent2 (by norm_num) le_rfl]
  · ring
  rintro y ⟨hy,hy'⟩
  have hy0 : ⌊y⌋ = 3 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have hy1 : ⌊y/2⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  norm_num [wave, bit, hy0, hy1]

private theorem tent_period (x : ℝ) : tent (x+4) = tent x := by
  have h := tent3 (x := 4) (by norm_num) le_rfl
  unfold tent at *
  rw [← intervalIntegral.integral_add_adjacent_intervals (wave_int 0 4) (wave_int 4 (x+4)),
    h, zero_add]
  simpa only [wave_period, zero_add] using
    (intervalIntegral.integral_comp_add_right (a := 0) (b := x) wave 4).symm

private theorem tent_bound (x : ℝ) (hx : 0 ≤ x) : 0 ≤ tent x ∧ tent x ≤ 1 := by
  obtain ⟨n,hn⟩ := exists_nat_ge x
  induction n generalizing x with
  | zero =>
    rw [tent0 hx (by push_cast at hn; linarith)]
    norm_num
  | succ n ih =>
    push_cast at hn
    by_cases h : x ≤ 1
    · rw [tent0 hx h]; norm_num
    by_cases h' : x ≤ 2
    · rw [tent1 (by linarith) h']; constructor <;> linarith
    by_cases h'' : x ≤ 3
    · rw [tent2 (by linarith) h'']; constructor <;> linarith
    by_cases hu : x ≤ 4
    · rw [tent3 (by linarith) hu]; norm_num
    simpa only [sub_add_cancel] using
      (show 0 ≤ tent (x-4+4) ∧ tent (x-4+4) ≤ 1 from by
        rw [tent_period]; exact ih (x-4) (by linarith) (by linarith))

private def pulse (x : ℝ) : ℂ := ((tent x / x : ℝ) : ℂ)

private theorem tent_cont : Continuous tent :=
  intervalIntegral.continuous_primitive wave_int 0

@[fun_prop] private theorem pulse_meas : Measurable pulse := by
  unfold pulse
  exact Complex.continuous_ofReal.measurable.comp (tent_cont.measurable.div measurable_id)

private theorem pulse_local : LocallyIntegrableOn pulse (Ioi 0) := by
  refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
  exact Complex.continuous_ofReal.comp_continuousOn
    (tent_cont.continuousOn.div continuousOn_id (fun _ hx => ne_of_gt hx))

private theorem pulse_top :
    pulse =O[atTop] (fun x : ℝ => x ^ (-(1:ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hb := tent_bound x hx.le
  rw [pulse, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb.1 hx.le),
    Real.rpow_neg hx.le, Real.rpow_one, Real.norm_eq_abs, abs_of_pos (by positivity),
    one_mul, ← one_div]
  exact div_le_div_of_nonneg_right hb.2 hx.le

private theorem pulse_bot (b : ℝ) :
    pulse =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x ^ (-b)) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hu
  simp [pulse, tent0 (show 0 < x from hx).le (show x < 1 from hu).le]

private theorem pulse_conv {s : ℂ} (hs : s.re < 1) : MellinConvergent pulse s :=
  mellinConvergent_of_isBigO_rpow pulse_local pulse_top hs (pulse_bot (s.re-1))
    (by linarith)

private theorem pulse_analytic :
    AnalyticOnNhd ℂ (mellin pulse) {z | z.re < 1} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt Complex.continuous_re continuous_const)
  intro z hz
  exact (mellin_differentiableAt_of_isBigO_rpow pulse_local pulse_top hz
    (pulse_bot (z.re-1)) (by linarith)).differentiableWithinAt

private theorem pulse_nonzero : mellin pulse 0 ≠ 0 := by
  let g (t : ℝ) := (t : ℂ) ^ ((0 : ℂ) - 1) • pulse t
  have hi : IntegrableOn g (Ioi 0) := pulse_conv (by simp)
  have hp : 0 < ∫ t in Ioi (0:ℝ), ‖g t‖ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => norm_nonneg _) hi.norm]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (1:ℝ) 2) ?_)
    · rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (show Ioo (1:ℝ) 2 ⊆ Ioi 0 from fun t h => lt_trans zero_lt_one h.1)]
      simp
    · rintro t ⟨h1,h2⟩
      have ht : 0 < t := by linarith
      have he : tent t ≠ 0 := by rw [tent1 h1.le h2.le]; linarith
      simpa [Function.mem_support, g, pulse, smul_eq_mul] using
        (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'))
          (Complex.ofReal_ne_zero.mpr (div_ne_zero he ht.ne')))
  have he : mellin pulse 0 = ((∫ t in Ioi (0:ℝ), ‖g t‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    change (∫ t in Ioi (0:ℝ), g t) = _
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    have hg : g t = ((t⁻¹ * (tent t / t) : ℝ) : ℂ) := by
      simp [g, pulse, smul_eq_mul, Complex.cpow_neg]
    change g t = (↑‖g t‖ : ℂ)
    rw [hg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (by positivity) (div_nonneg (tent_bound t ht'.le).1 ht'.le)
  rw [he]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

private def freq (r : ℝ) : ℂ := -(r : ℂ) * Complex.I

private theorem freq_re (r : ℝ) : (freq r).re = 0 := by simp [freq]

/-- Isolated zeros do not obstruct cancellation between continuous transforms. -/
private theorem cancel {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ r, f r * mellin pulse (freq r) = g r * mellin pulse (freq r)) : f = g := by
  funext r
  by_contra hn
  have hne : ∀ᶠ t in 𝓝[≠] r, f t ≠ g t :=
    (((hf.sub hg).continuousAt.eventually_ne (sub_ne_zero.mpr hn)).mono
      (fun _ h' => sub_ne_zero.mp h')).filter_mono nhdsWithin_le_nhds
  have hz : ∀ᶠ t in 𝓝[≠] r, mellin pulse (freq t) = 0 := by
    filter_upwards [hne] with t ht
    exact (mul_eq_zero.mp (by rw [sub_mul, h t, sub_self] :
      (f t - g t) * mellin pulse (freq t) = 0)).resolve_left (sub_ne_zero.mpr ht)
  have hfreq : Tendsto freq (𝓝[≠] r) (𝓝[≠] (freq r)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show Continuous freq by unfold freq; fun_prop).continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change freq t ≠ freq r
    simpa [freq, Complex.I_ne_zero] using (show t ≠ r from ht)
  have eq := pulse_analytic.eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => 0) analyticOnNhd_const
    (convex_halfSpace_lt Complex.reLm.isLinear 1).isPreconnected
    (show freq r ∈ {z : ℂ | z.re < 1} by simp [freq_re])
    (hfreq.frequently hz.frequently)
  exact pulse_nonzero (eq (show (0 : ℂ) ∈ {z : ℂ | z.re < 1} by simp))

private def traceAt (μ : Measure ℝ) (t : ℝ) := ∫ x, pulse (x*t) ∂μ

private theorem trace_mellin (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (r : ℝ) :
    mellin (traceAt μ) (freq r) =
    charFun (μ.map Real.log) r * mellin pulse (freq r) := by
  let s := freq r
  let H (x t : ℝ) := (t : ℂ) ^ (s - 1) • pulse (x*t)
  have hm : AEStronglyMeasurable (Function.uncurry H)
      (μ.prod (volume.restrict (Ioi (0:ℝ)))) := by
    unfold H Function.uncurry
    fun_prop
  have hconv : MellinConvergent pulse s := pulse_conv (by simp [s, freq_re])
  have hi : Integrable (Function.uncurry H) (μ.prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply (integrable_prod_iff hm).mpr
    constructor
    · filter_upwards [hμ] with x hx
      exact (MellinConvergent.comp_mul_left hx).mpr hconv
    · let G (t : ℝ) := ‖(t : ℂ) ^ (s-1) • pulse t‖
      refine (integrable_const (μ := μ) (∫ t in Ioi (0:ℝ), G t)).congr ?_
      filter_upwards [hμ] with x hx
      change _ = ∫ t in Ioi (0:ℝ), ‖H x t‖
      symm
      calc
        _ = ∫ t in Ioi (0:ℝ), x * G (x*t) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          have ht' : 0 < t := ht
          dsimp [H,G]
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht',
            Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hx ht')]
          simp only [s, Complex.sub_re, freq_re, Complex.one_re, zero_sub,
            Real.rpow_neg ht'.le, Real.rpow_neg (mul_pos hx ht').le, Real.rpow_one]
          field_simp
        _ = _ := by
          rw [integral_const_mul, integral_comp_mul_left_Ioi G 0 hx, mul_zero, smul_eq_mul,
            mul_inv_cancel_left₀ hx.ne']
  have he : mellin (traceAt μ) s = ∫ x, mellin (fun t => pulse (x*t)) s ∂μ := by
    change _ = ∫ x, ∫ t in Ioi (0:ℝ), H x t ∂volume ∂μ
    rw [integral_integral_swap hi]
    unfold mellin traceAt
    simp only [H, smul_eq_mul, integral_const_mul]
  rw [he, charFun_apply_real, integral_map Real.measurable_log.aemeasurable (by fun_prop),
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hμ] with x hx
  rw [mellin_comp_mul_left pulse s hx, smul_eq_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le]
  dsimp [s,freq]
  congr 2
  ring

private theorem positive_measure_ext (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (he : ∀ t : ℝ, 0 < t → traceAt μ t = traceAt ν t) : μ = ν := by
  have hc : μ.map Real.log = ν.map Real.log := by
    apply Measure.ext_of_charFun
    apply cancel continuous_charFun continuous_charFun
    intro r
    rw [← trace_mellin μ hμ, ← trace_mellin ν hν]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [he t ht]
  have back (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 < x) :
      (ρ.map Real.log).map Real.exp = ρ := by
    rw [Measure.map_map Real.measurable_exp Real.measurable_log]
    refine (Measure.map_congr (g := id) ?_).trans (Measure.map_id)
    filter_upwards [hρ] with x hx
    exact Real.exp_log hx
  exact (back μ hμ).symm.trans ((congrArg (Measure.map Real.exp) hc).trans (back ν hν))

/-- Odd-bin mass at multiplier `t`. -/
def response (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ x, bit (x*t) ∂μ

theorem response_eq (μ : Measure ℝ) (t : ℝ) :
    response μ t = μ.real {x : ℝ | ⌊x*t⌋ % 2 = 1} := by
  let s := {x : ℝ | ⌊x*t⌋ % 2 = 1}
  have hm : MeasurableSet s := by
    exact (Int.measurable_floor.comp (measurable_id.mul_const t))
      (Set.to_countable {z : ℤ | z % 2 = 1}).measurableSet
  have he : (fun x : ℝ => bit (x*t)) = s.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, bit, show ⌊x*t⌋ % 2 = 1 from hx]
      norm_num
    · rw [indicator_of_notMem hx, bit]
      change ¬ ⌊x*t⌋ % 2 = 1 at hx
      rw [show ⌊x*t⌋ % 2 = 0 by omega, Int.cast_zero]
  rw [response, he, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]

private theorem bit_bound (x : ℝ) : ‖bit x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (bit_bounds x).1]
  exact (bit_bounds x).2

private def avg (x t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, bit (x*u)

private theorem avg_int (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => avg x t) μ ∧
    (∫ x, avg x t ∂μ) = ∫ u in Ioc 0 t, response μ u := by
  have hi : Integrable (Function.uncurry (fun x u : ℝ => bit (x*u)))
      (μ.prod (volume.restrict (Ioc 0 t))) := by
    exact (integrable_const (1:ℝ)).mono' (measurable_bit.comp (measurable_fst.mul measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun _ => bit_bound _)
  simp only [avg, intervalIntegral.integral_of_le ht.le, response]
  exact ⟨hi.integral_prod_left, integral_integral_swap hi⟩

private theorem pulse_avg {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    pulse (x*t) = ((t⁻¹ * (avg x t - 2 * avg x (t/2)) : ℝ) : ℂ) := by
  have hin (f : ℝ → ℝ) (hm : Measurable f) :
      IntervalIntegrable (fun u => bit (f u)) volume 0 t := by
    apply intervalIntegrable_iff.mpr
    exact (integrableOn_const (C := (1:ℝ)) (by simp [uIoc])).mono'
      (measurable_bit.comp hm).aestronglyMeasurable (ae_of_all _ fun _ => bit_bound _)
  have hw : (∫ u in (0:ℝ)..t, wave (x*u)) = avg x t - 2 * avg x (t/2) := by
    simp only [wave, mul_div_assoc]
    rw [intervalIntegral.integral_sub (hin (fun u => x*u) (by fun_prop))
      (hin (fun u => x*(u/2)) (by fun_prop))]
    have hd := intervalIntegral.integral_comp_div (a := (0:ℝ)) (b := t)
      (fun u => bit (x*u)) (show (2:ℝ) ≠ 0 by norm_num)
    rw [hd, zero_div, smul_eq_mul]
    rfl
  rw [← hw, intervalIntegral.integral_comp_mul_left wave hx.ne', mul_zero, smul_eq_mul]
  unfold pulse tent
  congr 1
  field_simp

private theorem avg_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : response μ =ᵐ[volume.restrict (Ioi 0)] response ν)
    {t : ℝ} (ht : 0 < t) : (∫ x, avg x t ∂μ) = ∫ x, avg x t ∂ν := by
  rw [(avg_int μ ht).2, (avg_int ν ht).2]
  apply integral_congr_ae
  exact he.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))

/-- Finite positive measures supported on the open half-line are determined
even when the odd-bin masses agree only almost everywhere in scale.
In particular, there is no requirement that their total masses agree. -/
theorem eq_of_response_ae_pos {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (he : response μ =ᵐ[volume.restrict (Ioi 0)] response ν) : μ = ν := by
  apply positive_measure_ext μ ν hμ hν
  intro t ht
  have ht' : 0 < t/2 := by positivity
  have step (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ x ∂ρ, 0 < x) :
      traceAt ρ t = ((t⁻¹ * ((∫ x, avg x t ∂ρ) - 2 * ∫ x, avg x (t/2) ∂ρ) : ℝ) : ℂ) := by
    rw [← integral_const_mul (2:ℝ), ← integral_sub (avg_int ρ ht).1
      ((avg_int ρ ht').1.const_mul 2), ← integral_const_mul, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hρ] with x hx
    exact pulse_avg hx ht
  rw [step μ hμ, step ν hν, avg_eq he ht, avg_eq he ht']

private theorem restrict_response (μ : Measure ℝ) (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    response (μ.restrict (Ioi 0)) = response μ := by
  funext t
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hμ] with x hx
  intro hx'
  have hz : x = 0 := le_antisymm (not_lt.mp hx') hx
  simp [hz, bit]

/-- Moment-free parity recovery. The atom at zero is recovered by normalization. -/
theorem eq_of_response_ae {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (he : response μ =ᵐ[volume.restrict (Ioi 0)] response ν) : μ = ν := by
  have hp : μ.restrict (Ioi 0) = ν.restrict (Ioi 0) := by
    refine eq_of_response_ae_pos (μ := μ.restrict (Ioi 0)) (ν := ν.restrict (Ioi 0))
      (ae_restrict_mem measurableSet_Ioi) (ae_restrict_mem measurableSet_Ioi) ?_
    rwa [restrict_response μ hμ, restrict_response ν hν]
  apply Measure.ext_of_Iic
  intro a
  rcases lt_or_ge a 0 with ha | ha
  · have hz (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) : ρ (Iic a) = 0 := by
      rw [← Measure.restrict_eq_self_of_ae_mem (s := Ici (0:ℝ)) hρ,
        Measure.restrict_apply measurableSet_Iic,
        show Iic a ∩ Ici 0 = ∅ from Set.eq_empty_of_forall_notMem
          fun _ h => ha.not_ge (le_trans h.2 h.1), measure_empty]
    rw [hz μ hμ, hz ν hν]
  · have htail := congrArg (fun ρ : Measure ℝ => ρ (Ioi a)) hp
    simp only [Measure.restrict_apply measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi ha)] at htail
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      prob_compl_eq_one_sub measurableSet_Ioi, htail]

/-- Formulation with the probabilities of odd integer parts as the sole data. -/
theorem parity_recovery {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      μ {x : ℝ | ⌊t*x⌋ % 2 = 1} = ν {x : ℝ | ⌊t*x⌋ % 2 = 1}) : μ = ν := by
  apply eq_of_response_ae hμ hν
  filter_upwards [h] with t ht
  simp only [response_eq, measureReal_def, mul_comm _ t, ht]

end RiemannResearch.ParityRecovery
