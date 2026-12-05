import RiemannResearch.Analysis.ReciprocalMellinFixedEndpoint
import RiemannResearch.Analysis.DyadicEulerEndpoint
import RiemannResearch.Analysis.DyadicReciprocalMellin
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dyadic limit of the actual paired right Landau edge
The inclusive Euler series is interchanged with the finite dyadic integral.
The upper endpoints vanish uniformly at the prime frequencies and the lower
endpoint tends to its absolutely convergent value at base height one.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ReciprocalMellinSides
open ZeroOrdinate DyadicEulerEndpoint DyadicReciprocalMellin

private abbrev coeff (j : ℕ) := mangoldtSquareCoeff (j + 2)
private abbrev freq (j : ℕ) := Real.log (j + 2 : ℕ)
private theorem sum_coeff : Summable coeff := (summable_nat_add_iff 2).2 summable_mangoldtSquareCoeff
private theorem freq_lower (j : ℕ) : 1 / 2 ≤ freq j := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
  have hx : (2 : ℝ) ≤ (j + 2 : ℕ) := by exact_mod_cast (show 2 ≤ j + 2 by omega)
  exact (by norm_num at h; exact h : 1 / 2 ≤ Real.log 2).trans (Real.log_le_log (by norm_num) hx)

theorem cosinePrimitive_eq_sinc (t x : ℝ) : cosinePrimitive t x = t * Real.sinc (x * t) := by
  by_cases ht : t = 0
  · simp [ht, cosinePrimitive]
  by_cases hx : x = 0
  · simp [hx, cosinePrimitive]
  rw [cosinePrimitive, if_neg hx, Real.sinc_of_ne_zero (mul_ne_zero hx ht)]
  field_simp

private def size (t h : ℝ) := (|Real.exp (3 * h / 2) - 1| + |Real.exp (3 * (-h) / 2) - 1|)*|t| / 2

private theorem endpoint_abs (t h x : ℝ) : |endpoint t h x| ≤ size t h := by
  have hp (v : ℝ) : |cosinePrimitive t v| ≤ |t| := by
    rw [cosinePrimitive_eq_sinc, abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one (v * t)) (abs_nonneg t)
  unfold endpoint size
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_add_le _ _).trans
  simp only [abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hp (x - h)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hp (x + h)) (abs_nonneg _))

private theorem endpoint_summable (t T : ℝ) :
    Summable (fun j => coeff j * (T ^ 2 * endpoint t T⁻¹ (freq j))) := by
  apply (sum_coeff.mul_right (T ^ 2 * size t T⁻¹)).of_norm_bounded
  intro j
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mangoldtSquareCoeff_nonneg _),
    abs_of_nonneg (sq_nonneg T)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (endpoint_abs t T⁻¹ (freq j)) (sq_nonneg T))
    (mangoldtSquareCoeff_nonneg _)

def upperScore (T : ℝ) : ℝ :=
  (∑' j, coeff j * (T ^ 2 * endpoint T T⁻¹ (freq j))) / (2 * Real.pi)

theorem scaled_rightDefect_eq (T : ℝ) :
    T ^ 2 * rightDefect 1 T T⁻¹ = lowerScore T - upperScore T := by
  have hskip := (evenEulerTerm_summable 1 T T⁻¹).sum_add_tsum_nat_add 2
  have htwo : ∑ i ∈ Finset.range 2, evenEulerTerm 1 T T⁻¹ i = 0 := by
    norm_num [Finset.sum_range_succ, evenEulerTerm, cosineTerm, mangoldtSquareCoeff]
  rw [htwo, zero_add] at hskip
  have he : T ^ 2 * (∑' n, evenEulerTerm 1 T T⁻¹ n) =
      2 * ((∑' j, coeff j * (T ^ 2 * endpoint T T⁻¹ (freq j))) -
        ∑' j, coeff j * (T ^ 2 * endpoint 1 T⁻¹ (freq j))) := by
    rw [← hskip, ← tsum_mul_left, ← (endpoint_summable T T).tsum_sub (endpoint_summable 1 T),
      ← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [evenEulerTerm_eq_endpoints]
    ring
  rw [rightDefect_eq_euler, lowerScore, upperScore]
  calc
    _ = -(T ^ 2*∑' n, evenEulerTerm 1 T T⁻¹ n) / (4 * Real.pi) := by ring
    _ = _ := by
      rw [he]
      have alg (l u : ℝ) : -(2 * (u - l)) / (4 * Real.pi) =
          l / (2 * Real.pi) - u / (2 * Real.pi) := by field_simp <;> ring
      exact alg _ _

private def windowTerm (w b : ℝ → ℝ) (Y : ℝ) (j : ℕ) (s : ℝ) :=
  w s * (Y * s) ^ 2 * endpoint (b (Y * s)) (Y * s)⁻¹ (freq j)

private theorem windowData {w b : ℝ → ℝ} (hw : Continuous w) (hb : Continuous b)
    {Y : ℝ} (hY : 0 < Y) :
    (∀ j, ContinuousOn (windowTerm w b Y j) (uIcc (1 : ℝ) 2)) ∧
    ∃ C : ℝ, ∀ j s, s ∈ (uIcc (1 : ℝ) 2) → |windowTerm w b Y j s| ≤ C := by
  have hneq (s : ℝ) (hs : s ∈ (uIcc (1 : ℝ) 2)) : Y * s ≠ 0 := by
    have hh : s ∈ Icc (1 : ℝ) 2 := by simpa [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hs
    exact mul_ne_zero hY.ne' (by linarith [hh.1])
  constructor
  · intro j
    unfold windowTerm endpoint
    simp_rw [cosinePrimitive_eq_sinc]
    fun_prop (disch := exact hneq)
  · let g := fun s : ℝ => |w s| * (Y * s) ^ 2 * size (b (Y * s)) (Y * s)⁻¹
    have hc : ContinuousOn g (uIcc (1 : ℝ) 2) := by
      unfold g size
      fun_prop (disch := exact hneq)
    obtain ⟨s₀, _, hmax⟩ := (show IsCompact (uIcc (1 : ℝ) 2) from isCompact_uIcc).exists_isMaxOn nonempty_uIcc hc
    refine ⟨g s₀, fun j s hs => le_trans ?_ (hmax hs)⟩
    unfold g windowTerm
    simp only [abs_mul, abs_of_nonneg (sq_nonneg (Y * s))]
    exact mul_le_mul_of_nonneg_left (endpoint_abs _ _ _)
      (mul_nonneg (abs_nonneg _) (sq_nonneg _))

private def endpointScore (b : ℝ → ℝ) (T : ℝ) :=
  (∑' j, coeff j * (T ^ 2 * endpoint (b T) T⁻¹ (freq j))) / (2 * Real.pi)

private theorem window_sum (w b : ℝ → ℝ) (Y s : ℝ) :
    w s * endpointScore b (Y * s) = (∑' j, coeff j * windowTerm w b Y j s) / (2 * Real.pi) := by
  unfold endpointScore windowTerm
  rw [← mul_div_assoc,← tsum_mul_left]
  congr 1
  exact tsum_congr fun j => by ring

private theorem window_integrable {w b : ℝ → ℝ} (hw : Continuous w) (hb : Continuous b)
    {Y : ℝ} (hY : 0 < Y) :
    IntervalIntegrable (fun s => w s * endpointScore b (Y * s)) volume 1 2 := by
  obtain ⟨hc, C, hC⟩ := windowData hw hb hY
  simp_rw [window_sum]
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div_const
  apply continuousOn_tsum (fun j => (hc j).const_mul _) (sum_coeff.mul_right C)
  intro j s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hC _ _ hs) (mangoldtSquareCoeff_nonneg _)

private theorem window_average {w b : ℝ → ℝ} (hw : Continuous w) (hb : Continuous b)
    {Y : ℝ} (hY : 0 < Y) :
    average w (endpointScore b) Y =
      (∑' j, coeff j * (∫ s in (1 : ℝ)..2, windowTerm w b Y j s)) / (2 * Real.pi) := by
  obtain ⟨hc, C, hC⟩ := windowData hw hb hY
  have hmem (s : ℝ) (hs : s ∈ (uIoc (1 : ℝ) 2)) : s ∈ (uIcc (1 : ℝ) 2) := uIoc_subset_uIcc hs
  have hbnd (j : ℕ) (s : ℝ) (hs : s ∈ (uIcc (1 : ℝ) 2)) :
      ‖coeff j * windowTerm w b Y j s‖ ≤ coeff j * C := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hC _ s hs) (mangoldtSquareCoeff_nonneg _)
  have hsu := sum_coeff.mul_right C
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (1 : ℝ)) (b := 2) (μ := volume)
    (F := fun j s => coeff j * windowTerm w b Y j s)
    (f := fun s => ∑' j, coeff j * windowTerm w b Y j s) (fun j _ => coeff j * C)
    (fun j => ((hc j).const_mul (coeff j)).intervalIntegrable.aestronglyMeasurable_restrict_uIoc)
    (fun j => ae_of_all _ fun s hs => hbnd j s (hmem s hs))
    (ae_of_all _ fun _ _ => hsu) intervalIntegrable_const
    (ae_of_all _ fun s hs => (hsu.of_norm_bounded (fun j => hbnd j s (hmem s hs))).hasSum)
  unfold DyadicReciprocalMellin.average
  simp_rw [window_sum, intervalIntegral.integral_div]
  rw [← h.tsum_eq]
  simp_rw [intervalIntegral.integral_const_mul]

private theorem mode_eq {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 4 ≤ Y) (j : ℕ) :
    (∫ s in (1 : ℝ)..2, windowTerm w id Y j s) =
      (movingMode w (3 / 2) 1 Y (freq j) + movingMode w (-(3 / 2)) (-1) Y (freq j)) / 2 := by
  have hy : 0 < Y := by linarith
  have ht (s : ℝ) (hs : s ∈ (uIcc (1 : ℝ) 2)) : 4 ≤ Y * s := by
    have hh : s ∈ Icc (1 : ℝ) 2 := by simpa [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hs
    nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hh.1)]
  have hn (s : ℝ) (hs : s ∈ (uIcc (1 : ℝ) 2)) : Y * s ≠ 0 := by linarith [ht s hs]
  have hd {e : ℝ} (he : |e| ≤ 1) (s : ℝ) (hs : s ∈ (uIcc (1 : ℝ) 2)) : freq j - e / (Y * s) ≠ 0 := by
    have hp : 0 < Y * s := by linarith [ht s hs]
    have hq : e / (Y * s) ≤ 1 / 4 := (div_le_iff₀ hp).mpr (by linarith [le_abs_self e, ht s hs])
    linarith [freq_lower j]
  have hcont (d e : ℝ) (he : |e| ≤ 1) : ContinuousOn (fun s =>
      w s * (Y * s) ^ 2 * (Real.exp (d / (Y * s)) - 1) * (Real.sin (freq j * (Y * s) - e) / (freq j - e / (Y * s)))) (uIcc (1 : ℝ) 2) := by
    fun_prop (disch := first | exact hn | exact hd he)
  unfold movingMode
  rw [← intervalIntegral.integral_add (hcont _ _ (by norm_num)).intervalIntegrable
    (hcont _ _ (by norm_num)).intervalIntegrable,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro s hs
  have hm : freq j - (Y * s)⁻¹ ≠ 0 := by simpa [one_div] using hd (e := 1) (by norm_num) s hs
  have hp : freq j + (Y * s)⁻¹ ≠ 0 := by simpa [div_eq_mul_inv] using hd (e := -1) (by norm_num) s hs
  unfold windowTerm endpoint cosinePrimitive
  simp only [id_eq, if_neg hm, if_neg hp]
  rw [show (freq j - (Y * s)⁻¹) * (Y * s) = freq j * (Y * s) - 1 by rw [sub_mul, inv_mul_cancel₀ (hn s hs)],
    show (freq j + (Y * s)⁻¹) * (Y * s) = freq j * (Y * s) - (-1) by rw [add_mul, inv_mul_cancel₀ (hn s hs), sub_neg_eq_add],
    show 3 * (Y * s)⁻¹ / 2 = (3 / 2) / (Y * s) by ring,
    show 3 * (-(Y * s)⁻¹) / 2 = (-(3 / 2)) / (Y * s) by ring]
  simp [div_eq_mul_inv] <;> ring

theorem average_upperScore_tendsto {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) : Tendsto (average w upperScore) atTop (𝓝 0) := by
  let m := fun Y j => movingMode w (3 / 2) 1 Y (freq j) + movingMode w (-(3 / 2)) (-1) Y (freq j)
  have hsmall {ε : ℝ} (hε : 0 < ε) : ∀ᶠ Y : ℝ in atTop, ∀ j, |m Y j| ≤ ε := by
    filter_upwards [movingMode_uniform hw hl hr (3 / 2) 1 (by norm_num) (half_pos hε),
      movingMode_uniform hw hl hr (-(3 / 2)) (-1) (by norm_num) (half_pos hε)] with Y hp hm j
    exact (abs_add_le _ _).trans (by linarith [hp _ (freq_lower j), hm _ (freq_lower j)])
  have hlim (j : ℕ) : Tendsto (fun Y => m Y j) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hsmall (half_pos hε)] with Y h
    simpa [Real.dist_eq] using (h j).trans_lt (half_lt_self hε)
  have ht := tendsto_tsum_of_dominated_convergence sum_coeff
    (f := fun Y j => coeff j * m Y j) (g := fun _ => (0 : ℝ))
    (fun j => by simpa using (hlim j).const_mul (coeff j)) (by
      filter_upwards [hsmall (ε := 1) (by norm_num)] with Y h j
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
      simpa using mul_le_mul_of_nonneg_left (h j) (mangoldtSquareCoeff_nonneg _))
  have hfinal := (ht.div_const 2).div_const (2 * Real.pi)
  simp only [tsum_zero, zero_div] at hfinal
  apply hfinal.congr'
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with Y hY
  change _ = average w (endpointScore id) Y
  rw [window_average hw.continuous continuous_id (by linarith)]
  have hj (j : ℕ) : coeff j * (∫ s in (1 : ℝ)..2, windowTerm w id Y j s) =
      (coeff j * m Y j) / 2 := by
    rw [mode_eq hw.continuous hY j]
    dsimp [m]
    ring
  simp only [hj, tsum_div_const]

theorem average_lowerScore_tendsto {w : ℝ → ℝ} (hw : Continuous w)
    (hu : (∫ s in (1 : ℝ)..2, w s) = 1) : Tendsto (average w lowerScore) atTop (𝓝 rightConstant) :=
  average_tendsto_of_tendsto hw hu (fun _ hy => window_integrable hw (continuous_const (y := 1)) hy)
    lowerScore_tendsto

def rightScore (T : ℝ) := T ^ 2 * rightDefect 1 T T⁻¹

theorem rightScore_integrable {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hy : 0 < Y) :
    IntervalIntegrable (fun s => w s * rightScore (Y * s)) volume 1 2 := by
  simp_rw [rightScore, scaled_rightDefect_eq, mul_sub]
  exact (window_integrable hw (continuous_const (y := 1)) hy).sub (window_integrable hw continuous_id hy)

/-- Actual paired right-edge limit for every normalized C² dyadic window with zero endpoints. -/
theorem average_rightScore_tendsto {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) (hu : (∫ s in (1 : ℝ)..2, w s) = 1) :
    Tendsto (average w rightScore) atTop (𝓝 rightConstant) := by
  have ht := (average_lowerScore_tendsto hw.continuous hu).sub (average_upperScore_tendsto hw hl hr)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  unfold DyadicReciprocalMellin.average rightScore
  simp_rw [scaled_rightDefect_eq, mul_sub]
  have hlow : IntervalIntegrable (fun s => w s * lowerScore (Y * s)) volume 1 2 :=
    window_integrable hw.continuous (continuous_const (y := 1)) hY
  have hupp : IntervalIntegrable (fun s => w s * upperScore (Y * s)) volume 1 2 :=
    window_integrable hw.continuous continuous_id hY
  exact (intervalIntegral.integral_sub hlow hupp).symm

#print axioms average_rightScore_tendsto
end RiemannResearch.Analysis.ReciprocalMellinSides
