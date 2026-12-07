import RiemannResearch.RH.MellinFrequencyDyadicGrowth
import RiemannResearch.RH.MellinFrequencyLogUpper
import RiemannResearch.RH.MellinFrequencyWindowEscape

/-!
# Logarithmic legal window traces and polynomial Fredholm hole bounds

The measure is dt / (2π). The exponent uses the mass of the conductor-two
transform on the specified window. The probability and the finite
Fredholm product are identified by the existing legal count law.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace RiemannResearch.RH.Pareto.MellinFrequency
open CoefficientStabilization

private theorem dyadicIntensity_integrable : Integrable dyadicIntensity frequencyMeasure := by
  have hl : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have he (t : ℝ) : paretoMellin (residueAtom 0) (criticalPoint t) =
      (Real.sqrt (Real.log 2) / 2) • modeFeature 0 t := by
    rw [modeFeature, residueMode_zero, paretoMellin_smul, smul_smul]
    field_simp [hl.ne'] <;> simp
  have hc : Continuous dyadicIntensity := by
    change Continuous (fun t => ‖paretoMellin (residueAtom 0) (criticalPoint t)‖ ^ 2 / _)
    simp_rw [he, norm_smul]
    have hc₀ := modeFeature_continuous 0
    fun_prop
  apply (diagonal_integrable 1).mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (dyadicIntensity_nonneg _)]
  simpa using legal_diagonal_dyadic_lower (k := 1) (n := 1) (by decide) t

def dyadicWindowMass (I : Set ℝ) : ℝ := ∫ t in I, dyadicIntensity t ∂frequencyMeasure

theorem dyadicWindowMass_nonneg (I : Set ℝ) : 0 ≤ dyadicWindowMass I :=
  integral_nonneg dyadicIntensity_nonneg

theorem dyadicWindowMass_pos {I : Set ℝ} (hi : frequencyMeasure I ≠ 0) :
    0 < dyadicWindowMass I := by
  by_contra! h
  have hz : (∫ t in I, dyadicIntensity t ∂frequencyMeasure) = 0 :=
    le_antisymm h (dyadicWindowMass_nonneg I)
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall dyadicIntensity_nonneg)
    dyadicIntensity_integrable.integrableOn).mp hz
  have hf : ∀ᵐ t ∂frequencyMeasure.restrict I, False := by
    filter_upwards [hae, ae_restrict_of_ae (s := I) zeta_ne_zero_ae] with t ht hζ
    exact (dyadicIntensity_pos hζ).ne' ht
  simp [ae_iff, hi] at hf

theorem legal_window_trace_dyadic {n k : ℕ} (hkn : 2 ^ k ≤ n + 1) (I : Set ℝ) :
    k * dyadicWindowMass I ≤ ∫ t in I, (kernel n t t).re ∂frequencyMeasure := by
  unfold dyadicWindowMass
  rw [← integral_const_mul]
  exact integral_mono (dyadicIntensity_integrable.integrableOn.const_mul _)
    (diagonal_integrable n).integrableOn (legal_diagonal_dyadic_lower hkn)

theorem legal_window_mean_log_lower (n : ℕ) {I : Set ℝ} (hI : MeasurableSet I) :
    (Nat.log 2 (n + 1) : ℝ) * dyadicWindowMass I ≤
      ∫ x, (mellinWindowCount n I x : ℝ) ∂mellinLaw n := by
  rw [mellinWindowCount_expectation_kernel n hI]
  exact legal_window_trace_dyadic (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)) I

/-- The complementary mean bound for a window of finite frequency measure. -/
theorem legal_window_mean_log_upper (n : ℕ) {I : Set ℝ} (hI : MeasurableSet I)
    (hi : frequencyMeasure I < ⊤) :
    (∫ x, (mellinWindowCount n I x : ℝ) ∂mellinLaw n) ≤
      frequencyMeasure.real I * (16 * Real.log ((n : ℝ) + 1) + 256) := by
  letI : IsFiniteMeasure (frequencyMeasure.restrict I) := ⟨by simpa using hi⟩
  rw [mellinWindowCount_expectation_kernel n hI]
  calc
    _ ≤ ∫ _ in I, (16 * Real.log ((n : ℝ) + 1) + 256) ∂frequencyMeasure :=
      integral_mono (diagonal_integrable n).integrableOn (integrable_const _)
        (legal_diagonal_log_upper n)
    _ = _ := by rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]

theorem legal_window_hole_dyadic {n k : ℕ} (hkn : 2 ^ k ≤ n + 1) {I : Set ℝ}
    (hI : MeasurableSet I) :
    (mellinLaw n).real {x | mellinWindowCount n I x = 0} ≤
      Real.exp (-(k * dyadicWindowMass I)) :=
  (mellinWindowCount_hole_le_exp n hI).trans
    (Real.exp_le_exp.mpr (neg_le_neg (legal_window_trace_dyadic hkn I)))

/-- A bound for every rank, with strictly positive exponent on every
positive-measure window. The factor exp(M) accounts for rounding log base two. -/
theorem legal_window_hole_polynomial (n : ℕ) {I : Set ℝ} (hI : MeasurableSet I) :
    (mellinLaw n).real {x | mellinWindowCount n I x = 0} ≤
      Real.exp (dyadicWindowMass I) * ((n : ℝ) + 1) ^ (-dyadicWindowMass I / Real.log 2) := by
  let k := Nat.log 2 (n + 1)
  have hk : n + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hkr : (n : ℝ) + 1 < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hk
  have hlog := Real.log_lt_log (by positivity) hkr
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  apply (legal_window_hole_dyadic (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)) hI).trans
  rw [Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ) + 1), ← Real.exp_add, Real.exp_le_exp]
  change -((k : ℝ) * dyadicWindowMass I) ≤ _
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := mul_le_mul_of_nonneg_right hlog.le (dyadicWindowMass_nonneg I)
  field_simp [h2]
  nlinarith only [h]

theorem legal_fredholm_void_polynomial (n : ℕ) {I : Set ℝ} (hI : MeasurableSet I) :
    (∏ i, (1 - mellinWindowEigenvalues n I i)) ≤
      Real.exp (dyadicWindowMass I) * ((n : ℝ) + 1) ^ (-dyadicWindowMass I / Real.log 2) := by
  rw [← mellinWindowCount_hole n hI]
  exact legal_window_hole_polynomial n hI

end RiemannResearch.RH.Pareto.MellinFrequency

/--
info: 'RiemannResearch.RH.Pareto.MellinFrequency.dyadicWindowMass_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Pareto.MellinFrequency.dyadicWindowMass_pos

/--
info: 'RiemannResearch.RH.Pareto.MellinFrequency.legal_fredholm_void_polynomial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Pareto.MellinFrequency.legal_fredholm_void_polynomial
