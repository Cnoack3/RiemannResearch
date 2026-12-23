import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Difference windows for the Mellin boundary

Source: user-provided window argument. The two integration variables range over
a band of width B. The boundary data are used on the difference band [-B,B].
The result is the square integral of the kernel, before division by (2π)².
-/

noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.MellinBoundary

def band (B : ℝ) := Icc (-B/2) (B/2)

def energy (G : ℝ → ℂ) (B : ℝ) := ∫ u in Icc (-B) B, ‖G u‖ ^ 2

variable {B : ℝ}

private theorem overlap {u : ℝ} (hu : u ∈ Icc (-B) B) :
    volume.real (band B ∩ Icc (-B/2-u) (B/2-u)) = B - |u| := by
  rcases hu with ⟨hl, hr⟩
  rw [band, Icc_inter_Icc]
  rcases le_total u 0 with h | h
  · rw [max_eq_right (by linarith : -B/2 ≤ -B/2-u),
      min_eq_left (by linarith : B/2 ≤ B/2-u),
      Real.volume_real_Icc_of_le (by linarith), abs_of_nonpos h]
    ring
  · rw [max_eq_left (by linarith : -B/2-u ≤ -B/2),
      min_eq_right (by linarith : B/2-u ≤ B/2),
      Real.volume_real_Icc_of_le (by linarith), abs_of_nonneg h]
    ring

/-- Fubini on the actual band square, with both endpoints retained. -/
theorem difference_integral (hB : 0 ≤ B) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-B) B)) :
    (∫ y in band B, ∫ x in band B, f (x-y)) =
      ∫ u in Icc (-B) B, (B - |u|) * f u := by
  let I := band B
  let D := Icc (-B) B
  let K : ℝ → ℝ → ℝ := fun y u => I.indicator (fun _ => f u) (y + u)
  have hI : MeasurableSet I := measurableSet_Icc
  have : IsFiniteMeasure (volume.restrict I) := by
    apply isFiniteMeasure_restrict.mpr
    change volume (Icc (-B/2) (B/2)) ≠ ⊤
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top.ne
  have hK : Integrable (Function.uncurry K)
      ((volume.restrict I).prod (volume.restrict D)) := by
    have ha : MeasurableSet {x : ℝ × ℝ | x.1 + x.2 ∈ I} :=
      (measurable_fst.add measurable_snd) hI
    have he : Function.uncurry K =
        {x : ℝ × ℝ | x.1 + x.2 ∈ I}.indicator (fun z => f z.2) := by
      funext x
      by_cases hx : x.1 + x.2 ∈ I <;> simp [Function.uncurry, K, Set.indicator, hx]
    rw [he]
    exact (Integrable.comp_snd hf (volume.restrict I)).indicator ha
  calc
    _ = ∫ y in I, ∫ u in D, K y u := by
      apply setIntegral_congr_fun hI
      intro y hy
      rcases hy with ⟨hl, hr⟩
      have hs : Icc (-B/2-y) (B/2-y) ⊆ D := by
        intro u hu
        rcases hu with ⟨l, r⟩
        constructor <;> linarith
      have he : K y = (Icc (-B/2-y) (B/2-y)).indicator f := by
        funext u
        have hu : y + u ∈ I ↔ u ∈ Icc (-B/2-y) (B/2-y) := by
          simp only [I, band, mem_Icc]
          constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
        by_cases h : y + u ∈ I
        · simp [K, Set.indicator, h, hu.mp h]
        · simp [K, Set.indicator, h, mt hu.mpr h]
      dsimp only
      rw [he, setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hs,
        band, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_comp_sub_right,
        intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
    _ = ∫ u in D, ∫ y in I, K y u := integral_integral_swap hK
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      have he : (fun y => K y u) =
          (Icc (-B/2-u) (B/2-u)).indicator (fun _ => f u) := by
        funext y
        have hy : y + u ∈ I ↔ y ∈ Icc (-B/2-u) (B/2-u) := by
          simp only [I, band, mem_Icc]
          constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
        by_cases h : y + u ∈ I
        · simp [K, Set.indicator, h, hy.mp h]
        · simp [K, Set.indicator, h, mt hy.mpr h]
      dsimp only
      rw [he, setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
      exact congrArg (· * f u) (overlap hu)

/-- The exact absolute first moment lost in bounding the triangular weight by B. -/
theorem square_budget (hB : 0 ≤ B) {G : ℝ → ℂ}
    (hG : IntegrableOn (fun u => ‖G u‖ ^ 2) (Icc (-B) B)) :
    let S := ∫ y in band B, ∫ x in band B, ‖G (x-y)‖ ^ 2
    S + (∫ u in Icc (-B) B, |u| * ‖G u‖ ^ 2) = B * energy G B ∧
    S / (2 * Real.pi)^2 ≤ B * energy G B / (2 * Real.pi)^2 := by
  have h : IntegrableOn (fun u => |u| * ‖G u‖ ^ 2) (Icc (-B) B) := by
    refine (Integrable.const_mul hG B).mono'
      (continuous_id.abs.aestronglyMeasurable.mul hG.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hu) (sq_nonneg _)
  dsimp only
  have he := difference_integral hB hG
  simp only [sub_mul, integral_sub (Integrable.const_mul hG B) h, integral_const_mul] at he
  have hn : 0 ≤ ∫ u in Icc (-B) B, |u| * ‖G u‖ ^ 2 :=
    integral_nonneg fun u => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  unfold energy
  constructor
  · linarith
  · exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Squared error budget on a cubic frequency window. No uniform bound
on the local L² norms as m grows is required. -/
def budget (G : ℝ → ℂ) (m U : ℝ) :=
  1 / m^2 + m^2 / U^2 + m^2 * energy G (m^3) / U

theorem cubic_budget (G : ℝ → ℂ) {m U : ℝ} (hm : 1 ≤ m)
    (hU : m^4 * (1 + energy G (m^3)) ≤ U) :
    budget G m U ≤ 3 / m^2 := by
  have hE : 0 ≤ energy G (m^3) := integral_nonneg fun _ => sq_nonneg _
  have hm0 : 0 < m := by linarith
  have h4 : m^4 ≤ U := by nlinarith [mul_nonneg (pow_nonneg hm0.le 4) hE]
  have h2 : m^2 ≤ U := le_trans (pow_le_pow_right₀ hm (by decide : 2 ≤ 4)) h4
  have hu : 0 < U := lt_of_lt_of_le (by positivity) h2
  have h₁ : m^2 / U^2 ≤ 1 / m^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ m^2) h2]
  have h₂ : m^2 * energy G (m^3) / U ≤ 1 / m^2 := by
    rw [div_le_div_iff₀ hu (by positivity)]
    nlinarith [pow_nonneg hm0.le 4]
  unfold budget
  calc
    _ ≤ 1/m^2 + 1/m^2 + 1/m^2 := add_le_add (add_le_add le_rfl h₁) h₂
    _ = _ := by ring

end RiemannResearch.Analysis.MellinBoundary
