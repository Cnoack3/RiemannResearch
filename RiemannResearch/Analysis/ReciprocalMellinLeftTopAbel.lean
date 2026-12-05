import RiemannResearch.Analysis.ReciprocalMellinBottomEdge

/-!
# The complementary Abel count from the downward left and the moving top

At regular heights the zero-frequency rectangle supplies the count. Splitting
its Abel integral retains the fixed bottom atom and leaves a formula involving
only the left vertical and the moving upper horizontal on the full prefix.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicReciprocalMellin
open ZeroOrdinate ActualZeroOrdinate ReciprocalMellinSides PrimeCountingWindow

def leftTopReading (T u : ℝ) : ℝ := -(leftLandauLine 1 T u + horizontalReading T u).re

private theorem prefix_split {T : ℝ} (hT : 1 ≤ T)
    (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    primePrefix 1 T = (rightLandauLine 1 T 0).re + (horizontalReading 1 0).re +
      leftTopReading T 0 := by
  have h := primeRectangleAmplitude_eq_raw (by norm_num : (0 : ℝ) < 1) hT
    ActualZeroReciprocalConstant.cutoff_one_empty hr 0
  rw [landauSum_zero, primeRectangleAmplitude, ← rightLandauLine_eq_kernel_tsum,
    horizontalLandauCorrection_eq_readings] at h
  have hh := congrArg Complex.re h
  simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re] at hh
  rw [primePrefix_eq_count (by norm_num) ActualZeroReciprocalConstant.cutoff_one_empty]
  unfold leftTopReading
  rw [Complex.add_re]
  linarith only [hh]

private def kernel (u t : ℝ) := u * Real.sin (u * t)

private theorem kernel_cont (u : ℝ) : Continuous (kernel u) := by unfold kernel; fun_prop

private theorem kernel_integral (a b u : ℝ) :
    (∫ t in a..b, kernel u t) = Real.cos (u * a) - Real.cos (u * b) := by
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => Real.cos (u * t)) (-kernel u s) s := by
    simpa [kernel, Function.comp_def, mul_comm, neg_mul, mul_neg] using
      (Real.hasDerivAt_cos (u * s)).comp s ((hasDerivAt_id s).const_mul u)
  have hi : IntervalIntegrable (fun t => -kernel u t) volume a b := by
    apply Continuous.intervalIntegrable
    unfold kernel
    fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t _ => hd t) hi
  change (∫ t in a..b, -kernel u t) = Real.cos (u * b) - Real.cos (u * a) at hh
  rw [intervalIntegral.integral_neg] at hh
  linarith only [hh]

private theorem prefix_mono : Monotone (primePrefix 1) := by
  intro a b hab
  rw [primePrefix_eq_count (by norm_num) ActualZeroReciprocalConstant.cutoff_one_empty,
    primePrefix_eq_count (by norm_num) ActualZeroReciprocalConstant.cutoff_one_empty]
  exact_mod_cast (Ncount_mono (a := 0) (c := 0) le_rfl hab)

private theorem prefix_integrable (a b u : ℝ) :
    IntervalIntegrable (fun t => primePrefix 1 t * kernel u t) volume a b :=
  prefix_mono.intervalIntegrable.mul_continuousOn (kernel_cont u).continuousOn

private theorem count_abel (T u : ℝ) :
    countCosine 1 T u = primePrefix 1 T * Real.cos (u * T) +
      ∫ t in (1 : ℝ)..T, primePrefix 1 t * kernel u t := by
  have low : (∫ t in (0 : ℝ)..1, primePrefix 1 t * kernel u t) = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro t ht
        simp only [primePrefix, if_pos ht.2, zero_mul]
      _ = 0 := by simp
  have split := intervalIntegral.integral_add_adjacent_intervals
    (prefix_integrable 0 1 u) (prefix_integrable 1 T u)
  rw [low, zero_add] at split
  have hc : IntervalIntegrable (fun t => primePrefix 1 T * kernel u t) volume 0 T :=
    ((kernel_cont u).const_mul _).intervalIntegrable _ _
  unfold countCosine
  simp_rw [show ∀ t : ℝ, (primePrefix 1 T - primePrefix 1 t) * (-u * Real.sin (u * t)) =
      primePrefix 1 t * kernel u t - primePrefix 1 T * kernel u t from
    fun t => by unfold kernel; ring]
  rw [intervalIntegral.integral_sub (prefix_integrable 0 T u) hc,
    intervalIntegral.integral_const_mul, kernel_integral, ← split, mul_zero, Real.cos_zero]
  ring

theorem rightLandau_zero_continuous : Continuous (fun t : ℝ => (rightLandauLine 1 t 0).re) := by
  have hc : Continuous rightDensity :=
    (Complex.continuous_re.comp rightLogDerivative_contDiff.continuous).div_const _
  have hread : (fun t : ℝ => (rightLandauLine 1 t 0).re) =
      (fun t : ℝ => ∫ v in (1 : ℝ)..t, rightDensity v) := by
    funext t
    have h0 : (rightLandauLine 1 t 0).re = rightCountCosine 1 t 0 := by
      rw [rightLandauLine_re_eq, rightCountCosine]
      simp only [neg_zero, mul_zero, zero_div, Real.exp_zero]
      ring
    rw [h0, rightCountCosine_eq_density]
    simp only [zero_mul, Real.cos_zero, one_mul]
  rw [hread, continuous_iff_continuousAt]
  intro t
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

/-- Integrability of the oriented zero-frequency reading across zero ordinates.
The finite set of exceptional heights does not affect the integral. -/
theorem leftTop_zero_intervalIntegrable {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    IntervalIntegrable (fun t => leftTopReading t 0 * (u * Real.sin (u*t))) volume 1 T := by
  classical
  let b := (horizontalReading 1 0).re
  have hi := (rightLandau_zero_continuous.mul (kernel_cont u)).intervalIntegrable (μ := volume) (1 : ℝ) T
  have hb := ((kernel_cont u).const_mul b).intervalIntegrable (μ := volume) (1 : ℝ) T
  apply (((prefix_integrable 1 T u).sub hi).sub hb).congr_ae
  change ∀ᵐ t ∂volume.restrict (uIoc (1 : ℝ) T),
    primePrefix 1 t * kernel u t - (rightLandauLine 1 t 0).re * kernel u t -
      b * kernel u t = leftTopReading t 0 * kernel u t
  rw [ae_restrict_iff' measurableSet_uIoc]
  let bad := (cutoff T).image (fun ρ : ℂ => ρ.im)
  filter_upwards [bad.finite_toSet.countable.ae_notMem volume] with t htbad ht
  have ht' : t ∈ Ioc (1 : ℝ) T := by simpa [uIoc_of_le hT] using ht
  have hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t := by
    intro ρ hρ eq
    apply htbad
    exact Finset.mem_image.mpr ⟨ρ, mem_cutoff.mpr
      ⟨hρ, by rw [eq]; linarith [ht'.1], by rw [eq]; exact ht'.2⟩, eq⟩
  rw [prefix_split ht'.1.le hreg]
  dsimp [b]
  ring

/-- The unmarked count left after the Euler right line and the fixed bottom
atom is the Abel integral of the two remaining zero-frequency sides. -/
theorem leftTop_count_eq_abel {T : ℝ} (hT : 1 ≤ T)
    (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (u : ℝ) :
    countCosine 1 T u - rightCountCosine 1 T u -
      Real.cos u * (horizontalReading 1 0).re =
      leftTopReading T 0 * Real.cos (u * T) +
        ∫ t in (1 : ℝ)..T, leftTopReading t 0 * (u * Real.sin (u * t)) := by
  change _ = _ + ∫ t in (1 : ℝ)..T, leftTopReading t 0 * kernel u t
  classical
  let b := (horizontalReading 1 0).re
  have hi : IntervalIntegrable (fun t => (rightLandauLine 1 t 0).re * kernel u t) volume 1 T :=
    (rightLandau_zero_continuous.mul (kernel_cont u)).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun t => b * kernel u t) volume 1 T :=
    ((kernel_cont u).const_mul _).intervalIntegrable _ _
  have hdiff : IntervalIntegrable (fun t => primePrefix 1 t * kernel u t -
      (rightLandauLine 1 t 0).re * kernel u t) volume 1 T :=
    (prefix_integrable 1 T u).sub hi
  have he : (∫ t in (1 : ℝ)..T, leftTopReading t 0 * kernel u t) =
      (∫ t in (1 : ℝ)..T, primePrefix 1 t * kernel u t) -
      (∫ t in (1 : ℝ)..T, (rightLandauLine 1 t 0).re * kernel u t) -
      b * (Real.cos u - Real.cos (u * T)) := by
    calc
      _ = ∫ t in (1 : ℝ)..T, (primePrefix 1 t * kernel u t -
          (rightLandauLine 1 t 0).re * kernel u t) - b * kernel u t := by
        apply intervalIntegral.integral_congr_ae
        let bad := (cutoff T).image (fun ρ : ℂ => ρ.im)
        filter_upwards [bad.finite_toSet.countable.ae_notMem volume] with t hgood hwin
        have ht : t ∈ Ioc (1 : ℝ) T := by simpa [uIoc_of_le hT] using hwin
        have hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t := by
          intro ρ hρ eq
          apply hgood
          exact Finset.mem_image.mpr ⟨ρ, mem_cutoff.mpr
            ⟨hρ, by rw [eq]; linarith [ht.1], by rw [eq]; exact ht.2⟩, eq⟩
        rw [prefix_split ht.1.le hreg]
        dsimp [b]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub hdiff hb,
          intervalIntegral.integral_sub (prefix_integrable 1 T u) hi,
          intervalIntegral.integral_const_mul, kernel_integral, mul_one]
  rw [count_abel, rightCountCosine_eq_abel, he, prefix_split hT hr]
  dsimp [kernel, b]
  ring

/-- Every term is an actual reading of the left vertical or upper horizontal. -/
theorem leftTopScore_eq_abel {T : ℝ} (hT : 1 ≤ T)
    (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    leftTopScore T = T ^ 2 * (
      (leftTopReading T T⁻¹ + leftTopReading T (-T⁻¹)) / 2 -
      (leftTopReading T 0 * Real.cos (T⁻¹ * T) +
        ∫ t in (1 : ℝ)..T, leftTopReading t 0 * (T⁻¹ * Real.sin (T⁻¹ * t)))) := by
  rw [leftTopScore_eq_readings, leftTop_count_eq_abel hT hr]
  simp only [leftTopReading, Complex.add_re]
  ring

#print axioms leftTop_count_eq_abel
#print axioms leftTopScore_eq_abel
end RiemannResearch.Analysis.DyadicReciprocalMellin
