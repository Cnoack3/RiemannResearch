import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A fixed cumulative radial charge contributes on the square-root count scale.
Riemann–von Mangoldt shows that every fixed multiple of this scale disappears
after multiplication by the reciprocal of the logarithmic transport rate. -/
noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.RH.Pareto.ReflectedTransport
open RiemannResearch.Analysis ActualZeroOrdinate

/-- Even the logarithmically rescaled empirical distance of one fixed charge
vanishes, although its square-root-count rescaling stays constant. -/
theorem fixed_charge_log_scaled_tendsto_zero (c : ℝ) :
    Tendsto (fun T : ℝ => (Real.log T)^2 * (c / Real.sqrt (Ncount 0 T : ℝ)))
      atTop (𝓝 0) := by
  have hlead : Tendsto (fun T : ℝ => (Real.log T)^2 / Real.sqrt T) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have hmain := tendsto_count_div_mainTerm.eventually_const_lt (by norm_num : (1/2 : ℝ)<1)
  have hzero : Tendsto (fun T : ℝ => (Real.log T)^2 / Real.sqrt (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlead
    · filter_upwards with T using div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_gt_atTop (1:ℝ),
        Real.tendsto_log_atTop.eventually_ge_atTop (4*Real.pi), hmain] with T ht hl hn
      have ht0 : 0<T := zero_lt_one.trans ht
      have hm : 0<T*Real.log T/(2*Real.pi) := div_pos (mul_pos ht0 (Real.log_pos ht)) (by positivity)
      change 1/2 < (Ncount 0 T : ℝ) / (T*Real.log T/(2*Real.pi)) at hn
      have hTN : T ≤ (Ncount 0 T : ℝ) := calc
        T = T*(4*Real.pi)/(4*Real.pi) := by field_simp [Real.pi_ne_zero]
        _ ≤ T*Real.log T/(4*Real.pi) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl ht0.le) (by positivity)
        _ = (1/2)*(T*Real.log T/(2*Real.pi)) := by field_simp [Real.pi_ne_zero] <;> ring
        _ ≤ _ := ((lt_div_iff₀ hm).mp hn).le
      exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.2 ht0) (Real.sqrt_le_sqrt hTN)
  have h := hzero.const_mul c
  rw [mul_zero] at h
  apply h.congr
  intro T
  ring

/-- info: 'RiemannResearch.RH.Pareto.ReflectedTransport.fixed_charge_log_scaled_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_charge_log_scaled_tendsto_zero

end RiemannResearch.RH.Pareto.ReflectedTransport
