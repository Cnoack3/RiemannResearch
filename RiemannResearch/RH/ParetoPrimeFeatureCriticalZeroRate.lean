import RiemannResearch.RH.ParetoPrimeFeatureLeadingDensity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # First-derivative density coefficient at an exact critical zero

The feature is the actual physically normalized prime-period Mellin feature.
The quotient derivative and a local linear bound are proved from the actual
zeta derivative. No remainder or rate hypothesis is assumed. The coefficient
may be zero at a multiple zero; no simplicity statement is asserted.
-/
noncomputable section

namespace RiemannResearch.RH.Pareto
open Filter MeasureTheory Set
open scoped Topology
open MellinFrequency (criticalPoint criticalPoint_ne_zero criticalPoint_ne_one)

private theorem criticalPoint_shift (c h : ℝ) :
    criticalPoint (c+h) = criticalPoint c + (h : ℂ) * Complex.I := by
  simp only [MellinFrequency.criticalPoint, Complex.ofReal_add]
  ring

private theorem criticalPoint_shift_norm (c h : ℝ) :
    ‖criticalPoint (c+h) - criticalPoint c‖ = |h| := by
  rw [criticalPoint_shift, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_I, mul_one]

private theorem critical_zero_quotient_hasDerivAt {c : ℝ}
    (hz : riemannZeta (criticalPoint c) = 0) :
    HasDerivAt (fun s : ℂ => riemannZeta s / s)
      (deriv riemannZeta (criticalPoint c) / criticalPoint c) (criticalPoint c) := by
  have h := (differentiableAt_riemannZeta (criticalPoint_ne_one c)).hasDerivAt.div
    (hasDerivAt_id (criticalPoint c)) (criticalPoint_ne_zero c)
  refine h.congr_deriv ?_
  change (deriv riemannZeta (criticalPoint c) * criticalPoint c -
      riemannZeta (criticalPoint c) * 1) / criticalPoint c ^ 2 =
    deriv riemannZeta (criticalPoint c) / criticalPoint c
  rw [hz]
  field_simp [criticalPoint_ne_zero c]
  <;> simp only [sub_zero]

private theorem physicalNormalizationConstant_pos :
    0 < Real.log (2*Real.pi) - Real.eulerMascheroniConstant := by
  have h := (actualPrimeGenerator_scaled_norm_bounds 1 (by decide)).1
  norm_num only [Nat.cast_one, div_one, one_mul] at h
  linarith only [h, sq_nonneg ‖actualPrimeGenerator 1‖]

/-- The actual zeta-over-s Mellin envelope has its derivative scaling at an
exact zero. This statement also includes the unfolded origin x = 0. -/
theorem critical_zero_mellin_envelope_scaled_tendsto (P : ℕ → ℕ)
    (hP : Tendsto P atTop atTop) (hp : ∀ j, (P j).Prime) (c : ℝ)
    (hz : riemannZeta (criticalPoint c) = 0) (x : ℝ) :
    Tendsto (fun j => (Real.log (P j : ℝ) : ℂ) *
      (riemannZeta (criticalPoint (c + 2*Real.pi*x / Real.log (P j : ℝ))) /
        criticalPoint (c + 2*Real.pi*x / Real.log (P j : ℝ)))) atTop
      (𝓝 (((2*Real.pi*x : ℝ) : ℂ) * Complex.I *
        (deriv riemannZeta (criticalPoint c) / criticalPoint c))) := by
  by_cases hx : x = 0
  · subst x
    simpa only [mul_zero, zero_div, add_zero, hz, Complex.ofReal_zero, zero_mul] using
      (tendsto_const_nhds (x := (0 : ℂ)) : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  let L (j : ℕ) := Real.log (P j : ℝ)
  let α : ℂ := ((2*Real.pi*x : ℝ) : ℂ) * Complex.I
  let w (j : ℕ) : ℂ := ((2*Real.pi*x / L j : ℝ) : ℂ) * Complex.I
  have hL (j : ℕ) : 0 < L j := Real.log_pos (by exact_mod_cast (hp j).one_lt)
  have hnum : 2*Real.pi*x ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) Real.pi_ne_zero) hx
  have hα : α ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hnum) Complex.I_ne_zero
  have hlog : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hP)
  have hr : Tendsto (fun j => 2*Real.pi*x / L j) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hlog
  have hrC : Tendsto (fun j => ((2*Real.pi*x / L j : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hr
  have hw : Tendsto w atTop (𝓝 (0 : ℂ)) := by
    simpa only [w, zero_mul] using hrC.mul (tendsto_const_nhds (x := Complex.I))
  have hwnz (j : ℕ) : w j ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hnum (hL j).ne')) Complex.I_ne_zero
  have hpun : Tendsto w atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw, Eventually.of_forall fun j => by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hwnz j⟩
  have hslope := (critical_zero_quotient_hasDerivAt hz).tendsto_slope_zero.comp hpun
  have h := (tendsto_const_nhds (x := α)).mul hslope
  change Tendsto _ _ (𝓝 (α * (deriv riemannZeta (criticalPoint c) / criticalPoint c)))
  apply h.congr' (Eventually.of_forall fun j => ?_)
  change α * ((w j)⁻¹ *
      (riemannZeta (criticalPoint c + w j) / (criticalPoint c + w j) -
        riemannZeta (criticalPoint c) / criticalPoint c)) =
    (L j : ℂ) * (riemannZeta (criticalPoint (c + 2*Real.pi*x / L j)) /
      criticalPoint (c + 2*Real.pi*x / L j))
  rw [hz, zero_div, sub_zero]
  have hshift : criticalPoint c + w j = criticalPoint (c + 2*Real.pi*x / L j) :=
    (criticalPoint_shift c (2*Real.pi*x / L j)).symm
  simp only [hshift]
  have he : w j = α / (L j : ℂ) := by
    dsimp only [w, α]
    push_cast
    ring
  rw [he, inv_div, ← mul_assoc, mul_comm α ((L j : ℂ) / α), div_mul_cancel₀ _ hα]

/-- The log-cubed actual normalized density at an exact critical zero. The
coefficient contains the actual derivative and is allowed to vanish. -/
theorem actualPrimeUnfoldedFeature_log_cube_density_tendsto (P : ℕ → ℕ)
    (hP : Tendsto P atTop atTop) (hp : ∀ j, (P j).Prime) (c : ℝ)
    (hz : riemannZeta (criticalPoint c) = 0) (x : ℝ) :
    Tendsto (fun j => Real.log (P j : ℝ)^3 * ‖actualPrimeUnfoldedFeature (P j) c x‖^2)
      atTop (𝓝 ((4*Real.pi^2 * ‖deriv riemannZeta (criticalPoint c) / criticalPoint c‖^2 /
        (Real.log (2*Real.pi) - Real.eulerMascheroniConstant)) * x^2)) := by
  let C := Real.log (2*Real.pi) - Real.eulerMascheroniConstant
  let t (j : ℕ) := c + 2*Real.pi*x / Real.log (P j : ℝ)
  let s (j : ℕ) := criticalPoint (t j)
  let D := deriv riemannZeta (criticalPoint c) / criticalPoint c
  have hC : 0 < C := physicalNormalizationConstant_pos
  have hE : Tendsto (fun j => Real.log (P j : ℝ)^2 * ‖riemannZeta (s j) / s j‖^2)
      atTop (𝓝 ((2*Real.pi*x)^2 * ‖D‖^2)) := by
    have h := (critical_zero_mellin_envelope_scaled_tendsto P hP hp c hz x).norm.pow 2
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Complex.norm_I, one_pow, mul_one, D, s, t] using h
  have hn : Tendsto (fun j => (P j : ℝ) * ‖actualPrimeGenerator (P j)‖^2) atTop (𝓝 C) :=
    actualPrimeGenerator_scaled_norm_tendsto.comp hP
  have hsym := prime_scaled_mellin_symbol_tendsto P hP (fun j => (hp j).pos) t
  change Tendsto _ _ (𝓝 ((4*Real.pi^2 * ‖D‖^2 / C) * x^2))
  rw [show (4*Real.pi^2 * ‖D‖^2 / C) * x^2 = (1/C) * ((2*Real.pi*x)^2 * ‖D‖^2) by ring]
  apply ((hsym.div hn hC.ne').mul hE).congr' (Eventually.of_forall fun j => ?_)
  change (((P j : ℝ) * ‖1/(P j : ℂ) - (P j : ℂ)^(-s j)‖^2) /
      ((P j : ℝ) * ‖actualPrimeGenerator (P j)‖^2)) *
      (Real.log (P j : ℝ)^2 * ‖riemannZeta (s j) / s j‖^2) = _
  rw [actualPrimeUnfoldedFeature_norm_sq_eq (hp j) c x]
  change _ = Real.log (P j : ℝ)^3 *
    ((‖1/(P j : ℂ) - (P j : ℂ)^(-s j)‖^2 / ‖actualPrimeGenerator (P j)‖^2) *
      ‖riemannZeta (s j) / s j‖^2 / Real.log (P j : ℝ))
  have hpR : (P j : ℝ) ≠ 0 := by exact_mod_cast (hp j).pos.ne'
  have hL : 0 < Real.log (P j : ℝ) := Real.log_pos (by exact_mod_cast (hp j).one_lt)
  have hG : ‖actualPrimeGenerator (P j)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (actualPrimeGenerator_ne_zero (hp j))
  rw [mul_div_mul_left _ _ hpR]
  field_simp [hL.ne', hG]
  <;> ring

/-- The same log-cubed coefficient controls the trace on every fixed bounded
measurable window. Domination is derived from differentiability at the zero. -/
theorem actualPrimeUnfoldedFeature_log_cube_set_trace_tendsto (P : ℕ → ℕ)
    (hP : Tendsto P atTop atTop) (hp : ∀ j, (P j).Prime) (c : ℝ)
    (hz : riemannZeta (criticalPoint c) = 0) {W : Set ℝ} (hW : MeasurableSet W)
    {a b : ℝ} (hsub : W ⊆ Icc a b) :
    Tendsto (fun j => Real.log (P j : ℝ)^3 * ∫ x in W, ‖actualPrimeUnfoldedFeature (P j) c x‖^2)
      atTop (𝓝 ((4*Real.pi^2 * ‖deriv riemannZeta (criticalPoint c) / criticalPoint c‖^2 /
        (Real.log (2*Real.pi) - Real.eulerMascheroniConstant)) * ∫ x in W, x^2)) := by
  let A := 4*Real.pi^2 * ‖deriv riemannZeta (criticalPoint c) / criticalPoint c‖^2 /
    (Real.log (2*Real.pi) - Real.eulerMascheroniConstant)
  let L (j : ℕ) := Real.log (P j : ℝ)
  let R := |a| + |b| + 1
  have hL (j : ℕ) : 0 < L j := Real.log_pos (by exact_mod_cast (hp j).one_lt)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hxR {x : ℝ} (hx : x ∈ W) : |x| ≤ R := by
    obtain ⟨hxa, hxb⟩ := hsub hx
    apply abs_le.mpr
    constructor
    · dsimp only [R]
      linarith only [hxa, neg_abs_le a, abs_nonneg b]
    · dsimp only [R]
      linarith only [hxb, le_abs_self b, abs_nonneg a]
  obtain ⟨K, hK, hBig⟩ := (critical_zero_quotient_hasDerivAt hz).isBigO_sub.exists_pos
  have hlocal : ∀ᶠ z in 𝓝 (criticalPoint c),
      ‖riemannZeta z / z‖ ≤ K * ‖z - criticalPoint c‖ := by
    simpa only [hz, zero_div, sub_zero] using hBig.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  have hlog : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hP)
  have hshift : Tendsto (fun j => 2*Real.pi*R / L j) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hlog
  have hsmall : ∀ᶠ j in atTop, 2*Real.pi*R / L j < δ :=
    hshift.eventually (Iio_mem_nhds hδ)
  let M := 16 * (K * (2*Real.pi*R))^2
  have hdom : ∀ᶠ j in atTop, ∀ x ∈ W,
      L j^3 * ‖actualPrimeUnfoldedFeature (P j) c x‖^2 ≤ M := by
    filter_upwards [hsmall] with j hj
    intro x hx
    let s := criticalPoint (c + 2*Real.pi*x / L j)
    have hd : ‖s - criticalPoint c‖ ≤ 2*Real.pi*R / L j := by
      change ‖criticalPoint (c + 2*Real.pi*x / L j) - criticalPoint c‖ ≤ _
      rw [criticalPoint_shift_norm, abs_div, abs_mul,
        abs_of_pos (show 0 < 2*Real.pi by positivity), abs_of_pos (hL j)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hxR hx) (by positivity)) (hL j).le
    have he : ‖riemannZeta s / s‖ ≤ K * (2*Real.pi*R / L j) := by
      have hmem : s ∈ Metric.ball (criticalPoint c) δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hd.trans_lt hj
      exact (hball hmem).trans (mul_le_mul_of_nonneg_left hd hK.le)
    have hscaled : L j * ‖riemannZeta s / s‖ ≤ K * (2*Real.pi*R) := by
      calc
        _ ≤ L j * (K * (2*Real.pi*R / L j)) := mul_le_mul_of_nonneg_left he (hL j).le
        _ = _ := by field_simp [(hL j).ne']
    have hsq : (L j * ‖riemannZeta s / s‖)^2 ≤ (K * (2*Real.pi*R))^2 :=
      pow_le_pow_left₀ (mul_nonneg (hL j).le (norm_nonneg _)) hscaled 2
    have hf := actualPrimeUnfoldedFeature_norm_sq_le_mellin (hp j) c x
    change ‖actualPrimeUnfoldedFeature (P j) c x‖^2 ≤ 16 * ‖riemannZeta s / s‖^2 / L j at hf
    calc
      _ ≤ L j^3 * (16 * ‖riemannZeta s / s‖^2 / L j) :=
        mul_le_mul_of_nonneg_left hf (pow_nonneg (hL j).le 3)
      _ = 16 * (L j * ‖riemannZeta s / s‖)^2 := by field_simp [(hL j).ne']
      _ ≤ M := mul_le_mul_of_nonneg_left hsq (by norm_num)
  have hfin : volume W ≠ ⊤ := (lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top).ne
  have h : Tendsto (fun j => ∫ x in W, L j^3 * ‖actualPrimeUnfoldedFeature (P j) c x‖^2)
      atTop (𝓝 (∫ x in W, A*x^2)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => M)
    · exact Eventually.of_forall fun j =>
        ((actualPrimeUnfoldedFeature_integrable (hp j) c).integrableOn.const_mul (L j^3)).aestronglyMeasurable
    · filter_upwards [hdom] with j hj
      filter_upwards [ae_restrict_mem hW] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hL j).le 3) (sq_nonneg _))]
      exact hj x hx
    · exact integrableOn_const hfin
    · exact ae_of_all _ fun x => actualPrimeUnfoldedFeature_log_cube_density_tendsto P hP hp c hz x
  simpa only [integral_const_mul, A, L] using h

end RiemannResearch.RH.Pareto
