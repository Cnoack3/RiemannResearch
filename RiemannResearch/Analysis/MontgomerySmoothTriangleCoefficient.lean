import RiemannResearch.Analysis.MontgomerySharpMesoscopicGap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The smooth square in the GLSS short-window triangle

Goldston–Lee–Schettler–Suriajaya, arXiv:2503.15449, (3.2) and (5.2)–(5.6).
The elementary logarithmic integration retains the second and constant terms
in the mean square. The external estimate compares the actual triangle to
the squared smooth increment and the published argument variance.
-/
noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.MontgomeryPositiveGap

def smoothTrianglePolynomial (t : ℝ) : ℝ :=
  (Real.log (t / (2 * Real.pi))) ^ 2 - 2 * Real.log (t / (2 * Real.pi)) + 2

def smoothTriangleCoefficient (T : ℝ) : ℝ :=
  smoothTrianglePolynomial T / (Real.log T) ^ 2

theorem smoothTriangle_log_square_integral {T : ℝ} (hT : 2 ≤ T) :
    (∫ t in (2 : ℝ)..T, (Real.log (t / (2 * Real.pi))) ^ 2) =
      T * smoothTrianglePolynomial T - 2 * smoothTrianglePolynomial 2 := by
  let g := fun t : ℝ => Real.log (t / (2 * Real.pi))
  have hp (x : ℝ) (hx : x ∈ uIcc 2 T) : 0 < x := by
    rw [uIcc_of_le hT] at hx; linarith [hx.1]
  have hg (x : ℝ) (hx : x ∈ uIcc 2 T) : HasDerivAt g x⁻¹ x := by
    have hd := ((hasDerivAt_id x).div_const (2 * Real.pi)).log
      (div_ne_zero (hp x hx).ne' (by positivity))
    convert hd using 1 <;> first | rfl | (dsimp; field_simp [(hp x hx).ne', Real.pi_ne_zero])
  have hd (x : ℝ) (hx : x ∈ uIcc 2 T) :
      HasDerivAt (fun t => t * smoothTrianglePolynomial t) (g x ^ 2) x := by
    have h := hg x hx
    apply ((hasDerivAt_id x).mul (((h.pow 2).sub (h.const_mul 2)).add_const 2)).congr_deriv
    dsimp [smoothTrianglePolynomial, g]
    field_simp [(hp x hx).ne'] <;> ring
  have hc : ContinuousOn g (uIcc 2 T) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.pow 2).intervalIntegrable

/-- Exact finite-height correction to the unit quadratic coefficient. -/
theorem smoothTriangleCoefficient_expansion {T : ℝ} (hT : 1 < T) :
    smoothTriangleCoefficient T = 1 - 2 * (1 + Real.log (2 * Real.pi)) / Real.log T +
      ((1 + Real.log (2 * Real.pi)) ^ 2 + 1) / (Real.log T) ^ 2 := by
  unfold smoothTriangleCoefficient smoothTrianglePolynomial
  rw [Real.log_div (zero_lt_one.trans hT).ne' (by positivity)]
  field_simp [(Real.log_pos hT).ne'] <;> ring

/-- The physical smooth increment, in the normalization of GLSS (3.2). -/
def smoothTriangleIncrement (U t : ℝ) : ℝ :=
  (∫ x in t..(t + U), Real.log (x / (2 * Real.pi))) / (2 * Real.pi)

/-- Linearization of the physical increment, uniformly down to t=2. -/
theorem smoothTriangleIncrement_remainder {t U : ℝ} (ht : 2 ≤ t) (hU : 0 ≤ U) :
    let B := U * Real.log (t / (2 * Real.pi)) / (2 * Real.pi)
    0 ≤ smoothTriangleIncrement U t - B ∧
      smoothTriangleIncrement U t - B ≤ U ^ 2 / (2 * Real.pi * t) := by
  let k := 2 * Real.pi
  let g := fun x : ℝ => Real.log (x / k)
  have hk : 0 < k := by dsimp [k]; positivity
  have tp : 0 < t := by linarith
  have tu : t ≤ t + U := by linarith
  have hi : IntervalIntegrable g volume t (t + U) := by
    apply ContinuousOn.intervalIntegrable_of_Icc tu
    exact (continuous_id.div_const k).continuousOn.log
      (fun x hx => (div_pos (tp.trans_le hx.1) hk).ne')
  have hlo := intervalIntegral.integral_mono_on (μ := volume) tu
    (f := fun _ : ℝ => g t) intervalIntegrable_const hi
    (fun x hx => Real.log_le_log (div_pos tp hk) (div_le_div_of_nonneg_right hx.1 hk.le))
  have hhi := intervalIntegral.integral_mono_on (μ := volume) tu
    (g := fun _ : ℝ => g t + U / t) hi intervalIntegrable_const (fun x hx => by
      have xp := tp.trans_le hx.1
      have h := Real.log_le_sub_one_of_pos (div_pos xp tp)
      rw [Real.log_div xp.ne' tp.ne'] at h
      dsimp only [g]
      rw [Real.log_div xp.ne' hk.ne', Real.log_div tp.ne' hk.ne']
      have hxt := (div_le_div_of_nonneg_right hx.2 tp.le)
      rw [add_div, div_self tp.ne'] at hxt
      linarith)
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hlo hhi
  change 0 ≤ (∫ x in t..t + U, g x) / k - U * g t / k ∧
    (∫ x in t..t + U, g x) / k - U * g t / k ≤ U ^ 2 / (k * t)
  rw [← sub_div]
  exact ⟨div_nonneg (sub_nonneg.mpr hlo) hk.le, (div_le_iff₀ hk).2 (by
    calc _ ≤ U * (g t + U / t) - U * g t := sub_le_sub_right hhi _
         _ = _ := by field_simp [tp.ne', hk.ne']; ring)⟩

private theorem smooth_square_error {T U t : ℝ} (ht : 2 ≤ t) (htT : t ≤ T)
    (hu : 0 ≤ U) (hu' : U ≤ 1) :
    |(smoothTriangleIncrement U t) ^ 2 - (U * Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) ^ 2| ≤
      (2 * (Real.log T + Real.log (2 * Real.pi)) + 1) * (1 / t) := by
  let k := 2 * Real.pi
  let B := U * Real.log (t / k) / k
  let A := smoothTriangleIncrement U t
  let W := Real.log T + Real.log k
  have tp : 0 < t := by linarith
  have hk1 : 1 ≤ k := by dsimp [k]; linarith only [Real.pi_gt_three]
  have hk := zero_lt_one.trans_le hk1
  have hw : 0 ≤ W := add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg hk1)
  have hlog : |Real.log (t / k)| ≤ W := by
    rw [Real.log_div tp.ne' hk.ne']
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ t)), abs_of_nonneg (Real.log_nonneg hk1)]
      exact add_le_add (Real.log_le_log tp htT) le_rfl)
  have hB : |B| ≤ W := by
    change |U * Real.log (t / k) / k| ≤ W
    rw [abs_div, abs_mul, abs_of_nonneg hu, abs_of_pos hk]
    exact (div_le_self (mul_nonneg hu (abs_nonneg _)) hk1).trans
      ((mul_le_of_le_one_left (abs_nonneg _) hu').trans hlog)
  obtain ⟨hl, hh⟩ := smoothTriangleIncrement_remainder ht hu
  change 0 ≤ A - B at hl
  change A - B ≤ U ^ 2 / (k * t) at hh
  have h1 : A - B ≤ 1 / t := hh.trans ((div_le_div_iff₀ (mul_pos hk tp) tp).2 (by
    have h := mul_le_mul hu' hu' hu zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right (show U ^ 2 ≤ k by nlinarith) tp.le]))
  have h2 : A - B ≤ 1 := h1.trans ((div_le_iff₀ tp).2 (by linarith))
  have hsum : |A + B| ≤ 2 * W + 1 := abs_le.mpr ⟨by linarith [(abs_le.mp hB).1],
    by linarith [(abs_le.mp hB).2]⟩
  change |A ^ 2 - B ^ 2| ≤ _
  rw [sq_sub_sq, abs_mul, abs_of_nonneg hl]
  exact mul_le_mul hsum h1 hl (by positivity)

/-- The two endpoint terms are exact. The remaining error is uniform for
physical increments between zero and one. -/
theorem smoothTriangle_square_integral_error {T U : ℝ} (hT : 2 ≤ T)
    (hu : 0 ≤ U) (hu' : U ≤ 1) :
    |(∫ t in (2 : ℝ)..T, (smoothTriangleIncrement U t) ^ 2) -
      (U / (2 * Real.pi)) ^ 2 * (T * smoothTrianglePolynomial T - 2 * smoothTrianglePolynomial 2)| ≤
      (2 * (Real.log T + Real.log (2 * Real.pi)) + 1) * Real.log (T / 2) := by
  let k := 2 * Real.pi
  let g := fun x : ℝ => Real.log (x / k)
  have hk : 0 < k := by dsimp [k]; positivity
  have htop : 2 ≤ T + U := by linarith
  have hcg : ContinuousOn g (uIcc 2 (T + U)) := by
    rw [uIcc_of_le htop]
    exact (continuous_id.div_const k).continuousOn.log (fun x hx =>
      (div_pos (by change 0 < x; linarith [hx.1]) hk).ne')
  let primitive := fun x : ℝ => ∫ y in (2 : ℝ)..x, g y
  have hprim : ContinuousOn primitive (uIcc 2 (T + U)) :=
    intervalIntegral.continuousOn_primitive_interval' hcg.intervalIntegrable left_mem_uIcc
  have hxmem {x : ℝ} (hx : x ∈ uIcc 2 T) : x ∈ uIcc 2 (T + U) ∧ x + U ∈ uIcc 2 (T + U) := by
    rw [uIcc_of_le hT] at hx
    rw [uIcc_of_le htop]
    exact ⟨⟨hx.1, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hA : ContinuousOn (smoothTriangleIncrement U) (uIcc 2 T) := by
    have hc := ((hprim.comp (continuous_id.add continuous_const).continuousOn
      (fun _ hx => (hxmem hx).2)).sub (hprim.mono (fun _ hx => (hxmem hx).1))).div_const k
    apply hc.congr
    intro x hx
    have hi : IntervalIntegrable g volume 2 (T + U) := hcg.intervalIntegrable
    have h1 := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (hxmem hx).1)
    have h2 := hi.mono_set (uIcc_subset_uIcc (hxmem hx).1 (hxmem hx).2)
    change (∫ y in x..x + U, g y) / k = (primitive (x + U) - primitive x) / k
    rw [show primitive (x + U) = primitive x + ∫ y in x..x + U, g y from
      (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm]
    ring
  have hg' := hcg.mono (fun _ hx => (hxmem hx).1)
  have hB : ContinuousOn (fun x : ℝ => (U * g x / k) ^ 2) (uIcc 2 T) :=
    ((continuousOn_const.mul hg').div_const k).pow 2
  let W := 2 * (Real.log T + Real.log k) + 1
  have hInv : IntervalIntegrable (fun t : ℝ => 1 / t) volume 2 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    exact continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (by linarith [hx.1]))
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun t => (smoothTriangleIncrement U t) ^ 2 - (U * g t / k) ^ 2)
    (g := fun t : ℝ => W * (1 / t)) hT
    (Filter.Eventually.of_forall (fun t ht => smooth_square_error ht.1.le ht.2 hu hu'))
    (hInv.const_mul W)
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub (f := fun t => (smoothTriangleIncrement U t) ^ 2)
    (g := fun t => (U * g t / k) ^ 2) (hA.pow 2).intervalIntegrable hB.intervalIntegrable,
    intervalIntegral.integral_const_mul, integral_one_div_of_pos (by norm_num) (by linarith)] at h
  have hid (t : ℝ) : (U * g t / k) ^ 2 = (U / k) ^ 2 * (g t) ^ 2 := by ring
  simp_rw [hid] at h
  rw [intervalIntegral.integral_const_mul, show (∫ t in (2 : ℝ)..T, g t ^ 2) = _ from
    smoothTriangle_log_square_integral hT] at h
  exact h

/-- A finite specialization of the GLSS moment decomposition. The parameter R
bounds the normalized remainder from the argument, cross term and endpoints. -/
theorem refined_triangle_from_GLSS_components {T v R : ℝ} (hT : 2 ≤ T)
    (hv : 0 ≤ v) (hw : v ≤ Real.log T / (2 * Real.pi))
    (hGLSS : |unfoldedWindowEnergy T v -
      (∫ t in (2 : ℝ)..T, (smoothTriangleIncrement (v / (Real.log T / (2 * Real.pi))) t) ^ 2) / T -
      Real.log (2 + v) / Real.pi ^ 2| ≤ R) :
    |unfoldedWindowEnergy T v - smoothTriangleCoefficient T * v ^ 2 - Real.log (2 + v) / Real.pi ^ 2| ≤
      R + ((2 * (Real.log T + Real.log (2 * Real.pi)) + 1) * Real.log (T / 2) +
        (v / Real.log T) ^ 2 * |2 * smoothTrianglePolynomial 2|) / T := by
  let U := v / (Real.log T / (2 * Real.pi))
  have tp : 0 < T := by linarith
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have hL : 0 < Real.log T / (2 * Real.pi) := by positivity
  have h₁ : U ≤ 1 := (div_le_iff₀ hL).mpr (by simpa using hw)
  have hs := smoothTriangle_square_integral_error hT (div_nonneg hv hL.le) h₁
  have he : U / (2 * Real.pi) = v / Real.log T := by dsimp [U]; field_simp [hl.ne', Real.pi_ne_zero]
  change |(∫ t in (2 : ℝ)..T, (smoothTriangleIncrement U t) ^ 2) - (U / (2 * Real.pi)) ^ 2 * _| ≤ _ at hs
  rw [he] at hs
  let I := ∫ t in (2 : ℝ)..T, (smoothTriangleIncrement U t) ^ 2
  change |unfoldedWindowEnergy T v - I / T - Real.log (2 + v) / Real.pi ^ 2| ≤ R at hGLSS
  let e := I - (v / Real.log T) ^ 2 * (T * smoothTrianglePolynomial T - 2 * smoothTrianglePolynomial 2)
  have hid : unfoldedWindowEnergy T v - smoothTriangleCoefficient T * v ^ 2 - Real.log (2 + v) / Real.pi ^ 2 =
      (unfoldedWindowEnergy T v - I / T - Real.log (2 + v) / Real.pi ^ 2) +
      (e - (v / Real.log T) ^ 2 * (2 * smoothTrianglePolynomial 2)) / T := by
    dsimp only [e, smoothTriangleCoefficient]
    field_simp [tp.ne', hl.ne'] <;> ring
  rw [hid]
  apply (abs_add_le _ _).trans (add_le_add hGLSS ?_)
  rw [abs_div, abs_of_pos tp]
  apply div_le_div_of_nonneg_right _ tp.le
  exact (abs_sub _ _).trans (add_le_add hs (by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]))

/-- Sharp count throughout the upper half-unit range, retaining the GLSS
cross-term and endpoint budget E. In the published bounds E is O(log² T/T). -/
theorem sharp_count_from_GLSS_components {T q A E : ℝ} (hT : 2 ≤ T) (hq : 8 ≤ q)
    (hwidth : 2 * q ≤ Real.log T / (2 * Real.pi)) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hG : ∀ v : ℝ, q / 2 ≤ v → v ≤ 2 * q →
      |unfoldedWindowEnergy T v -
        (∫ t in (2 : ℝ)..T, (smoothTriangleIncrement (v / (Real.log T / (2 * Real.pi))) t) ^ 2) / T -
        Real.log (2 + v) / Real.pi ^ 2| ≤ A * Real.sqrt (Real.log (2 + v)) + E) :
    let k := 2 * Real.pi
    let B := ((2 * (Real.log T + Real.log k) + 1) * Real.log (T / 2) +
      |2 * smoothTrianglePolynomial 2|) / T
    |(ActualZeroCollisionCertificate.actualCollision T : ℝ) / (T * Real.log T / k) +
      2 * positiveGapMass T q - 2 * smoothTriangleCoefficient T * q| ≤
      (smoothTriangleCoefficient T + 2 + 2 * (A + E + B)) *
        Real.sqrt (Real.sqrt (1 + Real.log (2 + q))) := by
  let k := 2 * Real.pi
  let B := ((2 * (Real.log T + Real.log k) + 1) * Real.log (T / 2) +
    |2 * smoothTrianglePolynomial 2|) / T
  have tp : 0 < T := by linarith
  have ht : 1 < T := by linarith
  have hk : 1 ≤ k := by dsimp [k]; linarith only [Real.pi_gt_three]
  have htlog := Real.log_pos ht
  have hlogk := Real.log_nonneg hk
  have hlogt := Real.log_nonneg (by linarith : 1 ≤ T / 2)
  have hb : 0 ≤ B := by dsimp only [B]; positivity
  apply positiveGap_scaled_GLSS_mesoscopic_bound (A := A + E + B) ht hq (by positivity)
  intro v hv hv'
  have vv : 0 ≤ v := by linarith
  have hw := hv'.trans hwidth
  have h := refined_triangle_from_GLSS_components hT vv hw (hG v hv hv')
  have hvl : v / Real.log T ≤ 1 := (div_le_one htlog).2
    (hw.trans (div_le_self htlog.le hk))
  have hvs : (v / Real.log T) ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ (div_nonneg vv htlog.le) zero_le_one).mpr hvl
  have hh := mul_le_mul_of_nonneg_right hvs (abs_nonneg (2 * smoothTrianglePolynomial 2))
  rw [one_mul] at hh
  have hlog : 1 ≤ Real.log (2 + v) := (Real.le_log_iff_exp_le (by linarith)).2
    (Real.exp_one_lt_three.le.trans (by linarith))
  have hs : 1 ≤ Real.sqrt (Real.log (2 + v)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlog
  apply h.trans
  calc
    _ ≤ A * Real.sqrt (Real.log (2 + v)) + E + B :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl hh) tp.le)
    _ ≤ _ := by nlinarith only [mul_nonneg (add_nonneg hE hb) (sub_nonneg.mpr hs)]

end RiemannResearch.Analysis.MontgomeryPositiveGap
