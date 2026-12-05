import RiemannResearch.Analysis.ReciprocalMellinSides
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The fixed endpoint of the paired reciprocal Euler series

At base height one the cosine primitive is sinc. Pairing the two tilts
before scaling gives its value and its derivative at each prime frequency.
The bound uniform in the Euler index permits taking the limit through the
entire absolutely convergent series.
-/
noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ReciprocalMellinSides
open ZeroOrdinate

/-- A single signed endpoint, before its von Mangoldt coefficient. -/
def endpoint (t h x : ℝ) : ℝ :=
  ((Real.exp (3 * h / 2) - 1) * cosinePrimitive t (x - h) +
    (Real.exp (3 * (-h) / 2) - 1) * cosinePrimitive t (x + h)) / 2

theorem evenEulerTerm_eq_endpoints (A T u : ℝ) (n : ℕ) :
    evenEulerTerm A T u n = 2 * mangoldtSquareCoeff n *
      (endpoint T u (Real.log n) - endpoint A u (Real.log n)) := by
  unfold evenEulerTerm cosineTerm endpoint
  rw [finitePhaseKernel_re_eq, finitePhaseKernel_re_eq]
  rw [show u - Real.log n = -(Real.log n - u) by ring,
    show -u - Real.log n = -(Real.log n + u) by ring]
  simp only [cosinePrimitive_neg]
  ring

private def evenTilt (h : ℝ) := (Real.cosh (3 * h / 2) - 1) / h ^ 2
private def oddTilt (h : ℝ) := Real.sinh (3 * h / 2) / h

private theorem sinh_slope (d : ℝ) :
    Tendsto (fun h : ℝ => Real.sinh (d * h) / h) (𝓝[≠] 0) (𝓝 d) := by
  have hd : HasDerivAt (fun h : ℝ => Real.sinh (d * h)) d 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (d * 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_mul d)
  simpa [div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero

private theorem tendsto_oddTilt : Tendsto oddTilt (𝓝[≠] 0) (𝓝 (3 / 2)) := by
  change Tendsto (fun h : ℝ => Real.sinh (3 * h / 2) / h) _ _
  simp_rw [show ∀ h : ℝ, 3 * h / 2 = (3 / 2) * h from fun h => by ring]
  exact sinh_slope (3 / 2)

private theorem tendsto_evenTilt : Tendsto evenTilt (𝓝[≠] 0) (𝓝 (9 / 8)) := by
  have h := ((sinh_slope (3 / 4)).pow 2).const_mul 2
  convert h using 1
  · ext x
    unfold evenTilt
    rw [show 3 * x / 2 = 2 * (3 / 4 * x) by ring, Real.cosh_two_mul]
    have ht := Real.cosh_sq_sub_sinh_sq (3 / 4 * x)
    rw [show Real.cosh (3 / 4 * x) ^ 2 + Real.sinh (3 / 4 * x) ^ 2 - 1 = 2 * Real.sinh (3 / 4 * x) ^ 2 by linarith]
    ring
  · norm_num

/-- The fixed coefficient equals 9/8 sinc(x) − 3/2 sinc'(x) for x > 0. -/
def fixedCoefficient (x : ℝ) : ℝ :=
  (9 / 8) * (Real.sin x / x) - (3 / 2) * (Real.cos x / x - Real.sin x / x ^ 2)

theorem fixedCoefficient_eq_sinc_deriv {x : ℝ} (hx : x ≠ 0) :
    fixedCoefficient x = (9 / 8) * Real.sinc x - (3 / 2) * deriv Real.sinc x := by
  have hs : (fun y : ℝ => Real.sinc y) =ᶠ[𝓝 x] (fun y => Real.sin y / y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy using Real.sinc_of_ne_zero hy
  have hd := ((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx).congr_of_eventuallyEq hs
  simp only [id_eq] at hd
  rw [hd.deriv, Real.sinc_of_ne_zero hx]
  unfold fixedCoefficient
  field_simp

/-- Algebraic form with parameters bounded on the whole prime-frequency set. -/
private def fixedForm (e o h a s c : ℝ) :=
  (e * (a * s * Real.cos h - h * a ^ 2 * c * Real.sin h) +
   o * (a ^ 2 * s * Real.cos h - a * c * Real.sinc h)) / (1 - (a * h) ^ 2)

private theorem fixedForm_eq {h x : ℝ} (hh : h ≠ 0) (hx : 0 < x)
    (hm : 0 < x - h) (hp : 0 < x + h) :
    endpoint 1 h x / h ^ 2 =
      fixedForm (evenTilt h) (oddTilt h) h x⁻¹ (Real.sin x) (Real.cos x) := by
  have hd : 1 - (x⁻¹ * h) ^ 2 ≠ 0 := by
    rw [show 1 - (x⁻¹ * h) ^ 2 = (x - h) * (x + h) / x ^ 2 by field_simp <;> ring]
    positivity
  unfold endpoint cosinePrimitive fixedForm evenTilt oddTilt
  apply (eq_div_iff hd).2
  simp only [if_neg hm.ne', if_neg hp.ne', mul_one, Real.sin_sub, Real.sin_add,
    Real.cosh_eq, Real.sinh_eq, Real.sinc_of_ne_zero hh]
  rw [show 3 * -h / 2 = -(3 * h / 2) by ring]
  field_simp [hx.ne', hm.ne', hp.ne', hh, hd] <;> ring

private theorem log_two_le_frequency {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log n := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact (by norm_num at h; exact h : (1 / 2 : ℝ) ≤ Real.log 2).trans
    (Real.log_le_log (by norm_num) hx)

/-- A fixed four-variable compact bound is uniform over all Euler frequencies. -/
private theorem fixedForm_bound {e o h a s c : ℝ} (he : |e| ≤ 2) (ho : |o| ≤ 2)
    (hh : |h| ≤ 1 / 4) (ha : |a| ≤ 2) (hs : |s| ≤ 1) (hc : |c| ≤ 1) :
    |fixedForm e o h a s c| ≤ 40 := by
  have hah : |a * h| ≤ 1 / 2 := calc
    |a * h| = |a| * |h| := abs_mul _ _
    _ ≤ 2 * (1 / 4 : ℝ) := mul_le_mul ha hh (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num
  have habsq := mul_self_le_mul_self (abs_nonneg (a * h)) hah
  have habid := sq_abs (a * h)
  have hsq : (a * h) ^ 2 ≤ 1 / 4 := by nlinarith only [habsq, habid]
  have hden : 3 / 4 ≤ 1 - (a * h) ^ 2 := by linarith
  have ha2 : |a ^ 2| ≤ 4 := by
    rw [abs_pow]; nlinarith [mul_self_le_mul_self (abs_nonneg _) ha]
  have hsc := Real.abs_sin_le_one h
  have hcc := Real.abs_cos_le_one h
  have hsi := Real.abs_sinc_le_one h
  have h1 : |a * s * Real.cos h| ≤ 2 := by
    simp only [abs_mul]
    calc
      |a| * |s| * |Real.cos h| ≤ (2 : ℝ) * 1 * 1 := by gcongr
      _ = 2 := by norm_num
  have h2 : |h * a ^ 2 * c * Real.sin h| ≤ 1 := by
    simp only [abs_mul]; calc
      _ ≤ (1 / 4 : ℝ) * 4 * 1 * 1 := by gcongr
      _ = _ := by norm_num
  have h3 : |a ^ 2 * s * Real.cos h| ≤ 4 := by
    simp only [abs_mul]
    calc
      |a ^ 2| * |s| * |Real.cos h| ≤ (4 : ℝ) * 1 * 1 := by gcongr
      _ = 4 := by norm_num
  have h4 : |a * c * Real.sinc h| ≤ 2 := by
    simp only [abs_mul]
    calc
      |a| * |c| * |Real.sinc h| ≤ (2 : ℝ) * 1 * 1 := by gcongr
      _ = 2 := by norm_num
  unfold fixedForm
  rw [abs_div, abs_of_pos (by linarith : 0 < 1 - (a * h) ^ 2), div_le_iff₀ (by linarith)]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have hab (v z : ℝ) : |v - z| ≤ |v| + |z| := by simpa [sub_eq_add_neg] using abs_add_le v (-z)
  have h5 := (hab _ _).trans (add_le_add h1 h2)
  have h6 := (hab _ _).trans (add_le_add h3 h4)
  nlinarith only [mul_le_mul he h5 (abs_nonneg _) (by norm_num),
    mul_le_mul ho h6 (abs_nonneg _) (by norm_num), hden]

private theorem inverse_frequency_le {x : ℝ} (hx : 1 / 2 ≤ x) : |x⁻¹| ≤ 2 := by
  have hp : 0 < x := by linarith
  rw [abs_of_pos (inv_pos.mpr hp), inv_eq_one_div, div_le_iff₀ hp]
  linarith

private theorem fixed_pointwise {x : ℝ} (hx : 1 / 2 ≤ x) :
    Tendsto (fun T : ℝ => (T ^ 2) * endpoint 1 T⁻¹ x) atTop (𝓝 (fixedCoefficient x)) := by
  have hi : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_gt_atTop (0 : ℝ)).mono fun T hT => (inv_pos.mpr hT).ne'⟩
  have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
      fixedForm p.1 p.2.1 p.2.2 x⁻¹ (Real.sin x) (Real.cos x)) (9 / 8, 3 / 2, 0) := by
    unfold fixedForm
    fun_prop (disch := norm_num)
  have hv := hc.tendsto.comp ((tendsto_evenTilt.comp hi).prodMk_nhds
    ((tendsto_oddTilt.comp hi).prodMk_nhds tendsto_inv_atTop_zero))
  have heq : (fun T : ℝ => fixedForm (evenTilt T⁻¹) (oddTilt T⁻¹) T⁻¹ x⁻¹
      (Real.sin x) (Real.cos x)) =ᶠ[atTop] fun T => T ^ 2 * endpoint 1 T⁻¹ x := by
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with T hT
    have hp : 0 < T := by linarith
    have hq : T⁻¹ ≤ 1 / 4 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) hT
    rw [← fixedForm_eq (inv_pos.mpr hp).ne' (by linarith) (by linarith) (by linarith [inv_nonneg.mpr hp.le])]
    field_simp
  have hid : fixedForm (9 / 8) (3 / 2) 0 x⁻¹ (Real.sin x) (Real.cos x) = fixedCoefficient x := by
    simp [fixedForm, fixedCoefficient, div_eq_mul_inv] <;> ring
  rw [← hid]
  exact hv.congr' heq

/-- Lower endpoint contribution, scaled by T² with the sign induced by the upward right edge. -/
def lowerScore (T : ℝ) : ℝ :=
  (∑' j : ℕ, mangoldtSquareCoeff (j + 2) * (T ^ 2 * endpoint 1 T⁻¹ (Real.log (j + 2 : ℕ)))) /
    (2 * Real.pi)

def rightConstant : ℝ :=
  (∑' j : ℕ, mangoldtSquareCoeff (j + 2) * fixedCoefficient (Real.log (j + 2 : ℕ))) /
    (2 * Real.pi)

private theorem coeff_summable : Summable (fun j : ℕ => mangoldtSquareCoeff (j + 2)) :=
  (summable_nat_add_iff 2).2 summable_mangoldtSquareCoeff

/-- Absolute summability of the fixed Euler constant, independently of its limit formula. -/
theorem fixedCoefficient_summable :
    Summable (fun j : ℕ => mangoldtSquareCoeff (j + 2) * fixedCoefficient (Real.log (j + 2 : ℕ))) := by
  apply (coeff_summable.mul_right 12).of_norm_bounded
  intro j
  let x := Real.log (j + 2 : ℕ)
  have hx : 1 / 2 ≤ x := log_two_le_frequency (n := j + 2) (by omega)
  have hi := inverse_frequency_le hx
  have hsin : |Real.sin x / x| ≤ 2 := by
    rw [div_eq_mul_inv, abs_mul]
    simpa using mul_le_mul (Real.abs_sin_le_one x) hi (abs_nonneg _) (by norm_num)
  have hcos : |Real.cos x / x| ≤ 2 := by
    rw [div_eq_mul_inv, abs_mul]
    simpa using mul_le_mul (Real.abs_cos_le_one x) hi (abs_nonneg _) (by norm_num)
  have hsin2 : |Real.sin x / x ^ 2| ≤ 4 := by
    rw [show Real.sin x / x ^ 2 = (Real.sin x / x) * x⁻¹ by ring, abs_mul]
    simpa using (mul_le_mul hsin hi (abs_nonneg _) (by norm_num)).trans_eq (by norm_num : (2 : ℝ) * 2 = 4)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (mangoldtSquareCoeff_nonneg _)
  change |fixedCoefficient x| ≤ 12
  unfold fixedCoefficient
  have hab (a b : ℝ) : |a - b| ≤ |a| + |b| := by simpa [sub_eq_add_neg] using abs_add_le a (-b)
  have h0 := (hab (Real.cos x / x) (Real.sin x / x ^ 2)).trans (add_le_add hcos hsin2)
  apply (hab _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  linarith only [hsin, h0]

theorem lowerScore_tendsto : Tendsto lowerScore atTop (𝓝 rightConstant) := by
  have hi : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_gt_atTop (0 : ℝ)).mono fun T hT => (inv_pos.mpr hT).ne'⟩
  have he := ((continuous_abs.tendsto _).comp (tendsto_evenTilt.comp hi)).eventually
    (gt_mem_nhds (by norm_num : |(9 / 8 : ℝ)| < 2))
  have ho := ((continuous_abs.tendsto _).comp (tendsto_oddTilt.comp hi)).eventually
    (gt_mem_nhds (by norm_num : |(3 / 2 : ℝ)| < 2))
  apply Tendsto.div_const
  apply tendsto_tsum_of_dominated_convergence (coeff_summable.mul_right 40)
  · intro n
    exact (fixed_pointwise (log_two_le_frequency (n := n + 2) (by omega))).const_mul _
  · filter_upwards [eventually_ge_atTop (4 : ℝ), he, ho] with T hT he ho n
    have hp : 0 < T := by linarith
    have hq : T⁻¹ ≤ 1 / 4 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) hT
    have hnp := log_two_le_frequency (n := n + 2) (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (mangoldtSquareCoeff_nonneg _)
    rw [show T ^ 2 * endpoint 1 T⁻¹ (Real.log (n + 2 : ℕ)) =
        endpoint 1 T⁻¹ (Real.log (n + 2 : ℕ)) / (T⁻¹) ^ 2 by field_simp]
    rw [fixedForm_eq (inv_pos.mpr hp).ne' (by linarith) (by linarith)
      (by linarith [inv_nonneg.mpr hp.le])]
    exact fixedForm_bound he.le ho.le (by rwa [abs_of_pos (inv_pos.mpr hp)])
      (inverse_frequency_le hnp) (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)

#print axioms lowerScore_tendsto
end RiemannResearch.Analysis.ReciprocalMellinSides
