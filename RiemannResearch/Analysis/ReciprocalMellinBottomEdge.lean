import RiemannResearch.Analysis.DyadicReciprocalBoundary
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The fixed bottom horizontal in the reciprocal Mellin rectangle
The bottom starts at height one. After its zero-frequency count is weighted
by cos(u), its scaled contribution has a fixed second derivative expressed
as an ordinary integral of the logarithmic derivative on the zero-free
segment. The two remaining oriented sides are the left line and moving top.
-/
noncomputable section
open Filter MeasureTheory Set Complex Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicReciprocalMellin
open ZeroOrdinate ActualZeroOrdinate ReciprocalMellinSides LowFrequencyMellinPrimeDetector

private def sinhc (z : ℂ) := dslope Complex.sinh 0 z

private theorem sinhc_cont : Continuous sinhc := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact continuousAt_dslope_same.mpr (Complex.differentiable_sinh _)
  · exact (continuousAt_dslope_of_ne hz).mpr Complex.continuous_sinh.continuousAt

private theorem mul_sinhc (z : ℂ) : z * sinhc z = Complex.sinh z := by
  simpa [sinhc, smul_eq_mul] using sub_smul_dslope Complex.sinh (0 : ℂ) z

private theorem sinhc_zero : sinhc 0 = 1 := by
  simp [sinhc, (Complex.hasDerivAt_sinh 0).deriv]

private def germ (h : ℝ) (z : ℂ) :=
  z ^ 2 / 2 * sinhc ((h : ℂ) * z / 2) ^ 2

private theorem cosh_germ (h : ℝ) (z : ℂ) :
    Complex.cosh ((h : ℂ) * z) - 1 = (h : ℂ) ^ 2 * germ h z := by
  let y := (h : ℂ) * z / 2
  have hc : Complex.cosh (2 * y) - 1 = 2 * (Complex.sinh y) ^ 2 := by
    rw [Complex.cosh_two_mul]
    linear_combination Complex.cosh_sq_sub_sinh_sq y
  rw [show (h : ℂ) * z = 2 * y by dsimp [y];ring, hc, ← mul_sinhc]
  dsimp [germ, y]
  ring

private def bottomZ (σ : ℝ) : ℂ := (σ : ℂ) + Complex.I - 1 / 2
private def bottomLog (σ : ℝ) : ℂ := logDeriv riemannZeta ((σ : ℂ) + Complex.I)
private def horScale : ℂ := 1 / (2 * (Real.pi : ℂ) * Complex.I)

def horizontalReading (a u : ℝ) : ℂ := horScale * ∫ σ in (-1 : ℝ)..2,
  Complex.exp ((u : ℂ) * ((σ : ℂ) + (a : ℂ) * Complex.I - 1 / 2)) * logDeriv riemannZeta ((σ : ℂ) + (a : ℂ) * Complex.I)

theorem horizontalLandauCorrection_eq_readings (a T u : ℝ) :
    horizontalLandauCorrection a T u = horizontalReading a u - horizontalReading T u := by
  unfold horizontalLandauCorrection horizontalReading horScale
  ring

private theorem bottomLog_cont : Continuous bottomLog := by
  rw [continuous_iff_continuousAt]
  intro σ
  let z : ℂ := (σ : ℂ) + Complex.I
  have hi : z.im = 1 := by simp [z]
  have ha := XiPrime.Hardy.analyticAt_riemannZeta (show z ≠ 1 by intro he; simp [he] at hi)
  have hz : riemannZeta z ≠ 0 := by
    intro he
    have hp : 0 < z.im := by rw [hi];norm_num
    exact (lt_irrefl (1 : ℝ)) (by simpa [hi] using one_lt_im_of_positive_zero (positive_zero_in_strip he hp) hp)
  exact (XiPrime.ZeroCount.continuousAt_logDeriv_of_analyticAt ha hz).comp
    (f := fun t : ℝ => (t : ℂ) + Complex.I) (x := σ) (by fun_prop)

private def normalizedBottom (h : ℝ) : ℝ := (horScale * ∫ σ in (-1 : ℝ)..2,
  (germ h (bottomZ σ) - germ h Complex.I) * bottomLog σ).re

private theorem normalizedBottom_cont : Continuous normalizedBottom := by
  have hs := sinhc_cont
  have hb := bottomLog_cont
  unfold normalizedBottom
  apply Complex.continuous_re.comp
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  dsimp [Function.uncurry, germ, bottomZ]
  fun_prop (disch := first | exact sinhc_cont | exact bottomLog_cont)

/-- The lower horizontal carries its own zero-frequency endpoint atom. -/
def bottomDefect (h : ℝ) : ℝ :=
  ((horizontalReading 1 h + horizontalReading 1 (-h)) / 2 -
    (Real.cos h : ℂ) * horizontalReading 1 0).re

private theorem bottomDefect_eq (h : ℝ) : bottomDefect h = h ^ 2 * normalizedBottom h := by
  let F := fun v σ : ℝ => Complex.exp ((v : ℂ) * bottomZ σ) * bottomLog σ
  have hf (v : ℝ) : Continuous (F v) := by
    have hb := bottomLog_cont
    unfold F bottomZ
    fun_prop (disch := exact bottomLog_cont)
  have he (σ : ℝ) : (F h σ + F (-h) σ) / 2 - (Real.cos h : ℂ) * F 0 σ =
      (h : ℂ) ^ 2 * ((germ h (bottomZ σ) - germ h Complex.I) * bottomLog σ) := by
    have hc := cosh_germ h (bottomZ σ)
    have hi := cosh_germ h Complex.I
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos] at hi
    dsimp [F]
    simp only [Complex.ofReal_neg, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, neg_mul]
    rw [show (Complex.exp ((h : ℂ) * bottomZ σ) * bottomLog σ+
        Complex.exp (-((h : ℂ) * bottomZ σ)) * bottomLog σ) / 2 =
        Complex.cosh ((h : ℂ) * bottomZ σ) * bottomLog σ by
          rw [Complex.cosh]; ring]
    linear_combination bottomLog σ * hc - bottomLog σ * hi
  have hiz : ((∫ σ in (-1 : ℝ)..2, F h σ) + (∫ σ in (-1 : ℝ)..2, F (-h) σ)) / 2 -
      (Real.cos h : ℂ) * (∫ σ in (-1 : ℝ)..2, F 0 σ) =
      (h : ℂ) ^ 2 * (∫ σ in (-1 : ℝ)..2, (germ h (bottomZ σ) - germ h Complex.I) * bottomLog σ) := by
    have hi1 : IntervalIntegrable (fun σ => (F h σ + F (-h) σ) / 2) volume (-1) 2 :=
      (((hf h).add (hf (-h))).div_const _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun σ => (Real.cos h : ℂ) * F 0 σ) volume (-1) 2 :=
      ((hf 0).const_mul _).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add ((hf h).intervalIntegrable _ _) ((hf (-h)).intervalIntegrable _ _),
      ← intervalIntegral.integral_div,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun σ _ => he σ)
  have hx : (horizontalReading 1 h + horizontalReading 1 (-h)) / 2 -
      (Real.cos h : ℂ) * horizontalReading 1 0 =
      ((h ^ 2 : ℝ) : ℂ) * (horScale * (∫ σ in (-1 : ℝ)..2,
        (germ h (bottomZ σ) - germ h Complex.I) * bottomLog σ)) := by
    have hr (v : ℝ) : horizontalReading 1 v = horScale * (∫ σ in (-1 : ℝ)..2, F v σ) := by
      simp only [horizontalReading, F, bottomZ, bottomLog, Complex.ofReal_one, one_mul]
    simp_rw [hr]
    simp only [Complex.ofReal_pow]
    linear_combination horScale * hiz
  unfold bottomDefect normalizedBottom
  rw [hx]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Ordinary fixed-segment integral with its signed logarithmic derivative. -/
def bottomConstant : ℝ :=
  (horScale * (∫ σ in (-1 : ℝ)..2, ((bottomZ σ) ^ 2 + 1) / 2 * bottomLog σ)).re

def bottomScore (T : ℝ) := T ^ 2 * bottomDefect T⁻¹

private theorem bottomScore_eq {T : ℝ} (h : T ≠ 0) : bottomScore T = normalizedBottom T⁻¹ := by
  rw [bottomScore, bottomDefect_eq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h, one_pow, one_mul]

theorem bottomScore_tendsto : Tendsto bottomScore atTop (𝓝 bottomConstant) := by
  have hz : normalizedBottom 0 = bottomConstant := by
    have he (σ : ℝ) : (germ 0 (bottomZ σ) - germ 0 Complex.I) * bottomLog σ =
        ((bottomZ σ)^2 + 1) / 2 * bottomLog σ := by
      simp only [germ, Complex.ofReal_zero, zero_mul, zero_div, sinhc_zero, one_pow, mul_one, Complex.I_sq]
      ring
    unfold normalizedBottom bottomConstant
    simp_rw [he]
  rw [← hz]
  apply (normalizedBottom_cont.continuousAt.tendsto.comp tendsto_inv_atTop_zero).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (bottomScore_eq hT.ne').symm

private theorem bottomScore_integrable {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 0 < Y) :
    IntervalIntegrable (fun s => w s * bottomScore (Y * s)) volume 1 2 := by
  have hne (s : ℝ) (hs : s ∈ (uIcc (1 : ℝ) 2)) : Y * s ≠ 0 := by
    have hi : s ∈ Icc (1 : ℝ) 2 := by simpa [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hs
    exact mul_ne_zero hY.ne' (by linarith [hi.1])
  have hc : ContinuousOn (fun s : ℝ => w s * normalizedBottom (Y * s)⁻¹) (uIcc (1 : ℝ) 2) := by
    apply hw.continuousOn.mul
    apply normalizedBottom_cont.comp_continuousOn
    exact (continuous_const.mul continuous_id).continuousOn.inv₀ hne
  apply (ContinuousOn.congr hc ?_).intervalIntegrable
  intro s hs
  dsimp
  rw [bottomScore_eq (hne s hs)]

theorem average_bottomScore_tendsto {w : ℝ → ℝ} (hw : Continuous w)
    (hu : (∫ s in (1 : ℝ)..2, w s) = 1) : Tendsto (average w bottomScore) atTop (𝓝 bottomConstant) :=
  average_tendsto_of_tendsto hw hu (fun _ hy => bottomScore_integrable hw hy) bottomScore_tendsto

/-- The left vertical, the moving top, and their complementary unmarked count. -/
def leftTopScore (T : ℝ) : ℝ := boundaryScore T - bottomScore T

theorem leftTopScore_eq_readings (T : ℝ) :
    leftTopScore T = T ^ 2 * (
      -((horizontalReading T T⁻¹ + leftLandauLine 1 T T⁻¹).re+
        (horizontalReading T (-T⁻¹) + leftLandauLine 1 T (-T⁻¹)).re) / 2 -
      (countCosine 1 T T⁻¹ - rightCountCosine 1 T T⁻¹ -
        Real.cos T⁻¹ * (horizontalReading 1 0).re)) := by
  unfold leftTopScore boundaryScore boundaryDefect bottomScore bottomDefect threeSides
  simp only [horizontalLandauCorrection_eq_readings, Complex.sub_re, Complex.add_re,
    Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem average_leftTop_eq {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 1 ≤ Y) :
    average w leftTopScore Y = average w boundaryScore Y - average w bottomScore Y := by
  have hy : 0 < Y := by linarith
  unfold average leftTopScore
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (boundaryScore_integrable hw hY) (bottomScore_integrable hw hy)]

theorem average_leftTop_tendsto_of_isLUB {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s)
    (hu : (∫ s in (1 : ℝ)..2, w s) = 1) {L : ℝ} (hL : IsLUB (Set.range horizontalEnergy) L) :
    Tendsto (average w leftTopScore) atTop (𝓝 (L / 2 - rightConstant - bottomConstant)) := by
  apply ((average_boundary_tendsto_of_isLUB hw hl hr hn hu hL).sub
    (average_bottomScore_tendsto hw.continuous hu)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  exact (average_leftTop_eq hw.continuous hY).symm

theorem average_leftTop_tendsto_of_unbounded {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s)
    (hu : (∫ s in (1 : ℝ)..2, w s) = 1) (hU : ¬ BddAbove (Set.range horizontalEnergy)) :
    Tendsto (average w leftTopScore) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hb := (average_boundary_tendsto_of_unbounded hw hl hr hn hu hU).eventually
    (eventually_ge_atTop (b + bottomConstant + 1))
  have hd := (average_bottomScore_tendsto hw.continuous hu).eventually
    (gt_mem_nhds (show bottomConstant < bottomConstant + 1 by linarith))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hb, hd] with Y hY hbound hbottom
  rw [average_leftTop_eq hw.continuous hY]
  linarith only [hbound, hbottom]

/-- After evaluating both fixed endpoints, only the downward left vertical,
the moving upper horizontal and their share of the Abel count remain. -/
theorem cofinal_leftTop_iff_RH {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s)
    (hu : (∫ s in (1 : ℝ)..2, w s) = 1) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ Y : ℝ, B ≤ Y ∧ 1 ≤ Y ∧
      average w leftTopScore Y < -rightConstant - bottomConstant + ε) ↔ RiemannHypothesis := by
  rw [← cofinal_boundary_iff_RH hw hl hr hn hu]
  have hlim := average_bottomScore_tendsto hw.continuous hu
  constructor
  · intro h ε hε B
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hlim.eventually
      (gt_mem_nhds (by linarith : bottomConstant < bottomConstant + ε / 2)))
    obtain ⟨Y, hY, hY1, hbound⟩ := h (ε / 2) (half_pos hε) (max B b)
    refine ⟨Y, (le_max_left _ _).trans hY, hY1,?_⟩
    rw [average_leftTop_eq hw.continuous hY1] at hbound
    linarith only [hb Y ((le_max_right _ _).trans hY), hbound]
  · intro h ε hε B
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hlim.eventually
      (lt_mem_nhds (by linarith : bottomConstant - ε / 2 < bottomConstant)))
    obtain ⟨Y, hY, hY1, hbound⟩ := h (ε / 2) (half_pos hε) (max B b)
    refine ⟨Y, (le_max_left _ _).trans hY, hY1,?_⟩
    rw [average_leftTop_eq hw.continuous hY1]
    linarith only [hb Y ((le_max_right _ _).trans hY), hbound]

#print axioms average_leftTop_tendsto_of_isLUB
#print axioms average_leftTop_tendsto_of_unbounded
#print axioms cofinal_leftTop_iff_RH
#print axioms bottomScore_tendsto
end RiemannResearch.Analysis.DyadicReciprocalMellin
