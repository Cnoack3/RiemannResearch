import RiemannResearch.Analysis.TwoPrimeContourProfile
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Vertical sections for the critical-line contour

Source: user-provided slice formula. The real square root vanishes for
nonpositive radicands, so the integral includes no artificial end cap.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace RiemannResearch.Analysis.TwoPrimeContour

/-- The critical-line threshold for the ratio of squared distances. -/
def lineRatio (m : ℕ) (u : ℝ) : ℝ :=
  (4 * (u + 3)^2 / (3 * (u + 2)^2)) ^ (m : ℝ)⁻¹

/-- Radicand for the half width of the vertical section. -/
def lineRadicand (m : ℕ) (u : ℝ) : ℝ :=
  ((u + 3)^2 - lineRatio m u * (u + 2)^2) / (lineRatio m u - 1)

theorem one_lt_lineRatio {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    1 < lineRatio m u := by
  have hm' : 0 < m := hm
  refine Real.one_lt_rpow ?_ (by positivity)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg u]

theorem line_profile_section {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    areaProfile True m ⟨u,v⟩ < 0 ↔ v^2 < lineRadicand m u := by
  have ha : 0 < 3 * (u + 2)^2 := by positivity
  have hc : 1 < lineRatio m u := one_lt_lineRatio hm hu
  have hc' : 0 < lineRatio m u := lt_trans zero_lt_one hc
  have hpow : lineRatio m u ^ m = 4 * (u + 3)^2 / (3 * (u + 2)^2) :=
    Real.rpow_inv_natCast_pow (by positivity) (Nat.ne_of_gt hm)
  have h2 : ‖(⟨u,v⟩ : ℂ) + 2‖^2 = (u+2)^2 + v^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
    ring
  have h3 : ‖(⟨u,v⟩ : ℂ) + 3‖^2 = (u+3)^2 + v^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
    ring
  rw [areaProfile, if_pos trivial, h2, h3, sub_neg]
  change 4 * (u+3)^2 * ((u+2)^2 + v^2)^m < 3 * (u+2)^2 * ((u+3)^2 + v^2)^m ↔ _
  calc
    _ ↔ (lineRatio m u * ((u+2)^2 + v^2))^m < ((u+3)^2 + v^2)^m := by
      rw [mul_pow, hpow, div_mul_eq_mul_div, div_lt_iff₀ ha, mul_comm _ (3 * (u+2)^2)]
    _ ↔ lineRatio m u * ((u+2)^2 + v^2) < (u+3)^2 + v^2 := by
      constructor
      · intro ht
        exact lt_of_not_ge fun hn => ht.not_ge (pow_le_pow_left₀ (by positivity) hn m)
      · intro ht
        exact pow_lt_pow_left₀ ht (by positivity) (Nat.ne_of_gt hm)
    _ ↔ v^2 < lineRadicand m u := by
      rw [lineRadicand, lt_div_iff₀ (sub_pos.mpr hc)]
      constructor <;> intro h <;> linarith

theorem line_profile_volume {m : ℕ} (hm : 1 ≤ m) :
    volume (profileRegion True m) =
      ∫⁻ u in Set.Ici (0 : ℝ), ENNReal.ofReal (2 * Real.sqrt (lineRadicand m u)) := by
  have hs : MeasurableSet (profileRegion True m) := by
    simp only [profileRegion, true_implies]
    exact (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      (measurableSet_lt (continuous_areaProfile True m).measurable measurable_const)
  have he := MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod
  rw [← he.measure_preimage hs.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (he.measurable hs), ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro u
  change volume {v : ℝ | (True → 0 ≤ u) ∧ areaProfile True m ⟨u,v⟩ < 0} = _
  by_cases hu : 0 ≤ u
  · have hsec : {v : ℝ | (True → 0 ≤ u) ∧ areaProfile True m ⟨u,v⟩ < 0} =
        Set.Ioo (-Real.sqrt (lineRadicand m u)) (Real.sqrt (lineRadicand m u)) := by
      ext v
      simp only [Set.mem_ofPred_eq, true_implies, hu, true_and, Set.mem_Ioo,
        line_profile_section hm hu, Real.sq_lt]
    rw [hsec, Real.volume_Ioo, Set.indicator_of_mem (Set.mem_Ici.mpr hu), sub_neg_eq_add,
      two_mul]
  · simp [hu]

theorem line_profile_area {m : ℕ} (hm : 1 ≤ m) :
    profileArea True m = ∫ u in Set.Ici (0 : ℝ), 2 * Real.sqrt (lineRadicand m u) := by
  rw [profileArea, measureReal_def, line_profile_volume hm,
    integral_eq_lintegral_of_nonneg_ae]
  · exact Eventually.of_forall fun u => mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · apply Measurable.aestronglyMeasurable
    refine measurable_const.mul (Measurable.sqrt ?_)
    unfold lineRadicand lineRatio
    fun_prop

run_cmd do
  for decl in [``line_profile_section, ``line_profile_volume, ``line_profile_area] do
    for ax in (← Lean.collectAxioms decl) do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {ax}"

end RiemannResearch.Analysis.TwoPrimeContour
