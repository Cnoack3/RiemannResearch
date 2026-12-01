import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Sharp positive-gap counts on growing unfolded windows

The finite secant bound uses every occurrence of a zeta zero up to height
`T`. The application treats equation (6.1) of Goldston, Lee, Schettler and
Suriajaya as its external analytic input.

Goldston, Lee, Schettler and Suriajaya, “Pair correlation conjecture for the
zeros of the Riemann zeta-function I. Simple and critical zeros.”
https://doi.org/10.1112/mtk.70127

For a width `q` tending to infinity with `4*q^2 ≤ log T/(2π)`, the
published estimate applies throughout `[q/2, 2*q]` with an absolute
constant. At width one it bounds the normalized equal-ordinate collision
mass, which is a nonnegative part of the triangle there. Dividing the
second theorem by `2*q` therefore gives a sharp positive-gap count
asymptotic to `q`.
Convergence at each fixed positive width to the integrated sine pair
density remains open.
-/

noncomputable section
open Zeta23

namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualZeroWindowVariance

/-- Recover the sharp positive-gap count at the central width from the
variation of the physical triangle after subtracting its quadratic main term. -/
theorem positiveGap_scaled_quadratic_secant_bound {T q h a : ℝ}
    (hT : 1 < T) (hh : 0 < h) (hq : h ≤ q) :
    let C := (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi))
    let e := fun v : ℝ => unfoldedWindowEnergy T v - a * v ^ 2
    |C + 2 * positiveGapMass T q - 2 * a * q| ≤
      a * h + max |e (q + h) - e q| |e q - e (q - h)| / h := by
  let C := (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi))
  let e := fun v : ℝ => unfoldedWindowEnergy T v - a * v ^ 2
  let B := max |e (q + h) - e q| |e q - e (q - h)|
  change |C + 2 * positiveGapMass T q - 2 * a * q| ≤ a * h + B / h
  have left := (unfoldedWindowEnergy_secant_bounds hT (sub_nonneg.mpr hq)
    (show q - h < q by linarith)).2
  have right := (unfoldedWindowEnergy_secant_bounds hT (hh.le.trans hq)
    (show q < q + h by linarith)).1
  rw [show q - (q - h) = h by ring] at left
  rw [show q + h - q = h by ring] at right
  have lower : unfoldedWindowEnergy T q - unfoldedWindowEnergy T (q - h) ≤
      (C + 2 * positiveGapMass T q) * h := (div_le_iff₀ hh).mp left
  have upper : (C + 2 * positiveGapMass T q) * h ≤
      unfoldedWindowEnergy T (q + h) - unfoldedWindowEnergy T q := (le_div_iff₀ hh).mp right
  have residualLeft : -B ≤ e q - e (q - h) := (abs_le.mp (le_max_right _ _)).1
  have residualRight : e (q + h) - e q ≤ B := (abs_le.mp (le_max_left _ _)).2
  dsimp only [e] at residualLeft residualRight
  rw [show a * h + B / h = (a * h ^ 2 + B) / h by field_simp [hh.ne'] <;> ring]
  apply abs_le.2
  constructor
  · rw [← neg_div]
    apply (div_le_iff₀ hh).2
    nlinarith only [lower, residualLeft]
  · apply (le_div_iff₀ hh).2
    nlinarith only [upper, residualRight]

/-- The unit-coefficient case of the quadratic secant estimate. -/
theorem positiveGap_quadratic_secant_bound {T q h : ℝ}
    (hT : 1 < T) (hh : 0 < h) (hq : h ≤ q) :
    let C := (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi))
    let e := fun v : ℝ => unfoldedWindowEnergy T v - v ^ 2
    |C + 2 * positiveGapMass T q - 2 * q| ≤
      h + max |e (q + h) - e q| |e q - e (q - h)| / h := by
  simpa only [one_mul, mul_one] using positiveGap_scaled_quadratic_secant_bound (a := 1) hT hh hq

#print axioms positiveGap_quadratic_secant_bound

/-- Goldston, Lee, Schettler and Suriajaya, equation (6.1), supplies the
triangle estimate in `hG` with an absolute constant for sufficiently large
heights when the square of every width in the hypothesis is at most
`Real.log T / (2 * Real.pi)`. The conclusion is for the unweighted sharp
count of strictly positive gaps, over all chronological ranks. -/
theorem positiveGap_scaled_GLSS_mesoscopic_bound {T q A a : ℝ}
    (hT : 1 < T) (hq : 8 ≤ q) (hA : 0 ≤ A)
    (hG : ∀ v : ℝ, q / 2 ≤ v → v ≤ 2 * q →
      |unfoldedWindowEnergy T v - a * v ^ 2 - Real.log (2 + v) / Real.pi ^ 2| ≤
        A * Real.sqrt (Real.log (2 + v))) :
    |(actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi)) +
      2 * positiveGapMass T q - 2 * a * q| ≤
      (a + 2 + 2 * A) * Real.sqrt (Real.sqrt (1 + Real.log (2 + q))) := by
  let l := 1 + Real.log (2 + q)
  let s := Real.sqrt l
  let h := Real.sqrt s
  let e := fun v : ℝ => unfoldedWindowEnergy T v - a * v ^ 2
  have hl : 1 ≤ l := by
    dsimp only [l]
    linarith only [Real.log_nonneg (show 1 ≤ 2 + q by linarith)]
  have hs : 1 ≤ s := by simpa only [s, Real.sqrt_one] using Real.sqrt_le_sqrt hl
  have hone : 1 ≤ h := by simpa only [h, Real.sqrt_one] using Real.sqrt_le_sqrt hs
  have hh : 0 < h := by linarith only [hone]
  have hsquare : h ^ 2 = s := Real.sq_sqrt (by linarith only [hs])
  have hle : h ≤ s := by
    nlinarith only [hsquare, mul_nonneg hh.le (sub_nonneg.mpr hone)]
  have qhalf : 0 ≤ q / 2 := by linarith
  have small : h ≤ q / 2 := by
    apply hle.trans
    have hlq : l ≤ (q / 2) ^ 2 := by
      dsimp only [l]
      nlinarith only [Real.log_le_sub_one_of_pos (show 0 < 2 + q by linarith),
        sq_nonneg (q - 4), hq]
    simpa only [s, Real.sqrt_sq qhalf] using Real.sqrt_le_sqrt hlq
  have logtwo : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have piSquare : 1 ≤ Real.pi ^ 2 := by
    nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  have logBound (v : ℝ) (lo : q / 2 ≤ v) (hi : v ≤ 2 * q) :
      |Real.log (2 + v) - Real.log (2 + q)| ≤ 1 := by
    have vp : 0 < 2 + v := by linarith
    have qp : 0 < 2 + q := by linarith
    have a := Real.log_le_log vp (show 2 + v ≤ 2 * (2 + q) by linarith)
    have b := Real.log_le_log qp (show 2 + q ≤ 2 * (2 + v) by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) qp.ne'] at a
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) vp.ne'] at b
    exact abs_le.2 ⟨by linarith only [b, logtwo], by linarith only [a, logtwo]⟩
  have centered (v : ℝ) (lo : q / 2 ≤ v) (hi : v ≤ 2 * q) :
      |e v - Real.log (2 + q) / Real.pi ^ 2| ≤ (A + 1) * s := by
    have hv := logBound v lo hi
    have hsqrt : Real.sqrt (Real.log (2 + v)) ≤ s := by
      apply Real.sqrt_le_sqrt
      dsimp only [l]
      linarith only [(abs_le.mp hv).2]
    have src := (hG v lo hi).trans (mul_le_mul_of_nonneg_left hsqrt hA)
    have ppos : 0 < Real.pi ^ 2 := by linarith only [piSquare]
    have base : |(Real.log (2 + v) - Real.log (2 + q)) / Real.pi ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos ppos]
      exact (div_le_iff₀ ppos).2 (by linarith only [hv, piSquare])
    have split : e v - Real.log (2 + q) / Real.pi ^ 2 =
        (unfoldedWindowEnergy T v - a * v ^ 2 - Real.log (2 + v) / Real.pi ^ 2) +
        (Real.log (2 + v) - Real.log (2 + q)) / Real.pi ^ 2 := by
      dsimp only [e]
      ring
    rw [split]
    exact (abs_add_le _ _).trans ((add_le_add src base).trans (by linarith only [hs]))
  have variation (x y : ℝ) (xl : q / 2 ≤ x) (xu : x ≤ 2 * q)
      (yl : q / 2 ≤ y) (yu : y ≤ 2 * q) : |e x - e y| ≤ 2 * (A + 1) * s := by
    rcases abs_le.mp (centered x xl xu) with ⟨hxlo, hxhi⟩
    rcases abs_le.mp (centered y yl yu) with ⟨hylo, hyhi⟩
    exact abs_le.2 ⟨by linarith only [hxlo, hyhi], by linarith only [hxhi, hylo]⟩
  have right := variation (q + h) q (by linarith) (by linarith) (by linarith) (by linarith)
  have left := variation q (q - h) (by linarith) (by linarith) (by linarith) (by linarith)
  apply (positiveGap_scaled_quadratic_secant_bound (a := a) hT hh (show h ≤ q by linarith)).trans
  change a * h + max |e (q + h) - e q| |e q - e (q - h)| / h ≤ (a + 2 + 2 * A) * h
  calc
    _ ≤ a * h + (2 * (A + 1) * s) / h :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (max_le right left) hh.le)
    _ = (a + 2 + 2 * A) * h := by
      rw [← hsquare]
      field_simp [hh.ne'] <;> ring

/-- The unit-leading-coefficient estimate at the original range of widths. -/
theorem positiveGap_GLSS_mesoscopic_bound {T q A : ℝ}
    (hT : 1 < T) (hq : 8 ≤ q) (hA : 0 ≤ A)
    (hG : ∀ v : ℝ, q / 2 ≤ v → v ≤ 2 * q →
      |unfoldedWindowEnergy T v - v ^ 2 - Real.log (2 + v) / Real.pi ^ 2| ≤
        A * Real.sqrt (Real.log (2 + v))) :
    |(actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi)) +
      2 * positiveGapMass T q - 2 * q| ≤
      (3 + 2 * A) * Real.sqrt (Real.sqrt (1 + Real.log (2 + q))) := by
  simpa only [one_mul, mul_one, show (1 : ℝ) + 2 = 3 by norm_num] using
    positiveGap_scaled_GLSS_mesoscopic_bound (a := 1) hT hq hA (by simpa only [one_mul] using hG)

#print axioms positiveGap_GLSS_mesoscopic_bound

open Filter
open scoped Topology

/-- The uniform triangle estimate immediately preceding GLSS (6.1), on all
physical half-widths up to one. It is an external analytic source premise. -/
def GLSSPhysicalUnitTriangle : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ v : ℝ,
    1 ≤ v → v ≤ Real.log T / (2 * Real.pi) →
    |unfoldedWindowEnergy T v - v^2 - Real.log (2+v)/Real.pi^2| ≤
      A * (v^2/(Real.log T/(2*Real.pi)) + Real.sqrt (Real.log (2+v)))

/-- The unit-width triangle gives a uniform upper bound on the complete
equal-ordinate mass, retaining every projected multiplicity. -/
theorem eventually_collision_bounded_of_GLSS (hG : GLSSPhysicalUnitTriangle) :
    ∃ B : ℝ, ∀ᶠ T : ℝ in atTop,
      (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi)) ≤ B := by
  obtain ⟨A, hA, htri⟩ := hG
  refine ⟨1 + Real.log 3 / Real.pi ^ 2 + A * (1 + Real.sqrt (Real.log 3)), ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop
    (2 * Real.pi), htri] with T hT hL hr
  have hL' : 1 ≤ Real.log T / (2 * Real.pi) :=
    (le_div_iff₀ (by positivity)).2 (by simpa using hL)
  have hbound := (abs_le.mp (hr 1 le_rfl hL')).2
  norm_num only [one_pow, show (2 : ℝ) + 1 = 3 by norm_num] at hbound
  have hs := mul_le_mul_of_nonneg_left
    (add_le_add (div_le_self zero_le_one hL') (le_refl (Real.sqrt (Real.log 3)))) hA
  have hI := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) zero_le_one
    (fun u _ => positiveGapMass_nonneg hT u)
  unfold unfoldedWindowEnergy at hbound
  rw [physicalTriangle_eq_collision_add_positive_gaps hT zero_le_one, one_mul] at hbound
  linarith only [hbound, hs, hI]

private theorem triangle_coarse_on_unit_range {T v A : ℝ} (hT : 1<T) (hA : 0≤A)
    (hv : 1≤v) (hvl : v≤Real.log T/(2*Real.pi))
    (h : |unfoldedWindowEnergy T v - v^2 - Real.log (2+v)/Real.pi^2| ≤
      A * (v^2/(Real.log T/(2*Real.pi)) + Real.sqrt (Real.log (2+v)))) :
    |unfoldedWindowEnergy T v - v^2| ≤ (2+4*A)*v := by
  let L := Real.log T/(2*Real.pi)
  have hL : 0<L := div_pos (Real.log_pos hT) (by positivity)
  have hv0 : 0≤v := by linarith
  have hsq : v^2/L ≤ v := (div_le_iff₀ hL).2 (by
    change v ≤ L at hvl
    nlinarith only [mul_nonneg hv0 (sub_nonneg.mpr hvl)])
  have hlg : 0≤Real.log (2+v) := Real.log_nonneg (by linarith)
  have hlg' : Real.log (2+v) ≤ 2*v := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0<2+v)
    linarith
  have hs := Real.sq_sqrt hlg
  have hroot : Real.sqrt (Real.log (2+v)) ≤ 3*v := by
    nlinarith only [hs, hlg', hv, sq_nonneg (Real.sqrt (Real.log (2+v))-1)]
  have hp : 1≤Real.pi^2 := by nlinarith [Real.pi_gt_three]
  have hd : Real.log (2+v)/Real.pi^2 ≤ 2*v :=
    (div_le_iff₀ (pow_pos Real.pi_pos 2)).2 (by
      nlinarith only [hlg',mul_nonneg hv0 (sub_nonneg.mpr hp)])
  have hl0 : 0≤Real.log (2+v)/Real.pi^2 := by positivity
  have hc : A*(v^2/L + Real.sqrt (Real.log (2+v))) ≤ A*(4*v) :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  change |unfoldedWindowEnergy T v - v^2 - Real.log (2+v)/Real.pi^2| ≤
    A*(v^2/L + Real.sqrt (Real.log (2+v))) at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.trans hc)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A sharp all-rank positive-gap bound on every unfolded width q ≥ 4 for
which the triangle has linear error through the surrounding widths. -/
theorem positiveGapMass_sub_width_of_linear_triangle {T q A : ℝ}
    (hT : 1<T) (hq : 4≤q) (hA : 0≤A)
    (htri : ∀ v : ℝ, 1≤v → v≤2*q → |unfoldedWindowEnergy T v - v^2| ≤ A*v) :
    |positiveGapMass T q - q| ≤ (2+5*A)*Real.sqrt q := by
  let h := Real.sqrt q
  have hq0 : 0≤q := by linarith
  have hh : 0<h := Real.sqrt_pos.mpr (by linarith)
  have hhs : h^2=q := Real.sq_sqrt hq0
  have hh_ge_two : 2≤h := by
    have hr := Real.sqrt_le_sqrt hq
    norm_num at hr
    exact hr
  have hh1 : 1≤h := by linarith only [hh_ge_two]
  have hh2 : h≤q-1 := by nlinarith only [hhs,hh_ge_two,sq_nonneg (h-2)]
  let e := fun v : ℝ => unfoldedWindowEnergy T v - v^2
  have he (v : ℝ) (h₁ : 1≤v) (h₂ : v≤2*q) : |e v|≤2*A*q :=
    (htri v h₁ h₂).trans (by nlinarith only [mul_nonneg hA (sub_nonneg.mpr h₂)])
  have he0 := abs_le.mp (he q (by linarith) (by linarith))
  have hep := abs_le.mp (he (q+h) (by linarith) (by linarith))
  have hem := abs_le.mp (he (q-h) (by linarith) (by linarith))
  have hmax : max |e (q+h)-e q| |e q-e (q-h)| ≤ 4*A*q := by
    exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  let C := (actualCollision T : ℝ)/(T*Real.log T/(2*Real.pi))
  have hw := positiveGap_quadratic_secant_bound hT hh (show h≤q by linarith)
  change |C+2*positiveGapMass T q-2*q| ≤ h+
    max |e (q+h)-e q| |e q-e (q-h)|/h at hw
  have hdiv : max |e (q+h)-e q| |e q-e (q-h)|/h ≤ 4*A*h :=
    (div_le_iff₀ hh).2 (by calc
      _ ≤ 4*A*q := hmax
      _ = (4*A*h)*h := by rw [←hhs]; ring)
  have hw' := abs_le.mp (hw.trans (add_le_add le_rfl hdiv))
  have hzero : unfoldedWindowEnergy T 0 = 0 := by
    unfold unfoldedWindowEnergy
    rw [physicalTriangle_eq_collision_add_positive_gaps hT le_rfl]
    simp
  have hC := (unfoldedWindowEnergy_secant_bounds hT (show (0:ℝ)≤0 by norm_num) zero_lt_one).1
  rw [hzero] at hC
  have hP := positiveGapMass_nonneg hT 0
  have hcUnit := (abs_le.mp (htri 1 le_rfl (by linarith))).2
  change C+2*positiveGapMass T 0 ≤ _ at hC
  have hCmax : C≤1+A := by norm_num at hC hcUnit; linarith
  have hC0 : 0≤C := by
    apply div_nonneg (Nat.cast_nonneg _)
    exact div_nonneg (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le) (by positivity)
  have hAh : A≤A*h := by nlinarith only [mul_nonneg hA (sub_nonneg.mpr hh1)]
  change |positiveGapMass T q - q| ≤ (2+5*A)*h
  exact abs_le.mpr ⟨by nlinarith only [hw'.1,hCmax,hh1,hAh,hA],by nlinarith only [hw'.2,hC0,hh1,hAh,hA]⟩

/-- A diverging unfolded window within half a physical unit has the universal
relative main term for the actual sharp count. This includes q=o(log T). -/
theorem positiveGapMass_div_moving_width_of_GLSS (hGLSS : GLSSPhysicalUnitTriangle)
    {q : ℝ→ℝ} (hq : Tendsto q atTop atTop)
    (hwidth : ∀ᶠ T : ℝ in atTop, 2*q T≤Real.log T/(2*Real.pi)) :
    Tendsto (fun T => positiveGapMass T (q T)/q T) atTop (𝓝 1) := by
  obtain ⟨A,hA,hraw⟩ := hGLSS
  let M := 2+5*(2+4*A)
  have hi : Tendsto (fun T : ℝ => (Real.sqrt (q T))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hq)
  have hl := hi.const_mul M
  rw [mul_zero] at hl
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_gt_atTop (1:ℝ),hq.eventually_ge_atTop 4,
    hraw,hwidth, hl.eventually (gt_mem_nhds he)] with T hT hq4 hrawT hr he'
  have hq0 : 0<q T := by linarith
  have hs : 0<Real.sqrt (q T) := Real.sqrt_pos.mpr hq0
  have hbound := positiveGapMass_sub_width_of_linear_triangle hT hq4
    (show 0≤2+4*A by linarith) (fun v hv hvq =>
      triangle_coarse_on_unit_range hT hA hv (hvq.trans hr) (hrawT v hv (hvq.trans hr)))
  change M*(Real.sqrt (q T))⁻¹<ε at he'
  rw [Real.dist_eq, show positiveGapMass T (q T)/q T - 1 =
      (positiveGapMass T (q T) - q T)/q T by field_simp [hq0.ne'],
    abs_div,abs_of_pos hq0]
  apply lt_of_le_of_lt _ he'
  apply (div_le_iff₀ hq0).2
  calc
    _ ≤ M*Real.sqrt (q T) := hbound
    _ = (M*(Real.sqrt (q T))⁻¹)*(Real.sqrt (q T))^2 := by
      field_simp [hs.ne'] <;> ring
    _ = (M*(Real.sqrt (q T))⁻¹)*(q T) := by rw [Real.sq_sqrt hq0.le]

end RiemannResearch.Analysis.MontgomeryPositiveGap
