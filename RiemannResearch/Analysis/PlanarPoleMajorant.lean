import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A separable integrable majorant for a planar simple pole
Source: user-provided area argument, RH/SignedHorizontalTransferSlopeTwo.md (5).
The inverse square root product suffices off the two null coordinate lines.
-/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology BigOperators
namespace RiemannResearch.Analysis

private def halfPole : ℝ → ℝ :=
  (Ioc (0:ℝ) 4).indicator (fun x => x ^ (-(1/2):ℝ))

private theorem halfPole_int : Integrable halfPole := by
  rw [halfPole,integrable_indicator_iff measurableSet_Ioc]
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 4)]
  exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)

private theorem halfPole_mass : (∫ x, halfPole x) = 4 := by
  rw [halfPole, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 4),
    integral_rpow (Or.inl (by norm_num))]
  rw [show -(1/2:ℝ)+1 = 1/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  rw [show Real.sqrt 4 = 2 by
    convert Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 2) using 1 <;> norm_num]
  norm_num

def poleRoot (b x : ℝ) : ℝ := halfPole (x-b) + halfPole (b-x)

theorem poleRoot_nonneg (b x : ℝ) : 0 ≤ poleRoot b x := by
  have h (y) : 0 ≤ halfPole y := by
    by_cases hy : y ∈ Ioc (0:ℝ) 4
    · rw [halfPole,indicator_of_mem hy]
      exact Real.rpow_nonneg hy.1.le _
    · rw [halfPole,indicator_of_notMem hy]
  exact add_nonneg (h _) (h _)

local instance : (volume : Measure ℝ).IsNegInvariant :=
  Measure.IsAddHaarMeasure.isNegInvariant_of_regular volume

theorem poleRoot_int (b : ℝ) : Integrable (poleRoot b) :=
  (halfPole_int.comp_sub_right b).add (halfPole_int.comp_sub_left b)

theorem poleRoot_mass (b : ℝ) : (∫ x, poleRoot b x) = 8 := by
  unfold poleRoot
  rw [integral_add (halfPole_int.comp_sub_right b) (halfPole_int.comp_sub_left b),
    integral_sub_right_eq_self,integral_sub_left_eq_self,halfPole_mass]
  norm_num

theorem poleRoot_interval (b : ℝ) {l r : ℝ} (h : l ≤ r) :
    IntervalIntegrable (poleRoot b) volume l r ∧ (∫ x in l..r, poleRoot b x) ≤ 8 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h,intervalIntegral.integral_of_le h]
  exact ⟨(poleRoot_int b).integrableOn,
    (setIntegral_le_integral (poleRoot_int b) (Eventually.of_forall (poleRoot_nonneg b))).trans_eq
      (poleRoot_mass b)⟩

private theorem poleRoot_eq {b x : ℝ} (hn : x ≠ b) (hd : |x - b| < 4) :
    poleRoot b x = (Real.sqrt |x - b|)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg _)]
  rcases lt_or_gt_of_ne hn with h | h
  · rw [abs_of_neg (sub_neg.mpr h),neg_sub] at hd ⊢
    rw [poleRoot,halfPole,indicator_of_notMem (show x-b ∉ Ioc (0:ℝ) 4 from
      fun hx => (sub_neg.mpr h).not_ge hx.1.le),zero_add,
      indicator_of_mem (show b-x ∈ Ioc (0:ℝ) 4 from ⟨sub_pos.mpr h,hd.le⟩)]
  · rw [abs_of_pos (sub_pos.mpr h)] at hd ⊢
    rw [poleRoot,halfPole,indicator_of_mem (show x-b ∈ Ioc (0:ℝ) 4 from ⟨sub_pos.mpr h,hd.le⟩),
      indicator_of_notMem (show b-x ∉ Ioc (0:ℝ) 4 from
        fun hx => (sub_neg.mpr h).not_ge hx.1.le),add_zero]

/-- The product majorant has total mass 64, independently of the pole. -/
theorem simple_pole_majorant {s ρ : ℂ} (hx : s.re ≠ ρ.re) (hy : s.im ≠ ρ.im)
    (hd : |s.re - ρ.re| < 4) (he : |s.im - ρ.im| < 4) :
    1/‖s-ρ‖ ≤ poleRoot ρ.re s.re * poleRoot ρ.im s.im := by
  have ha := Complex.abs_re_le_norm (s-ρ)
  have hb := Complex.abs_im_le_norm (s-ρ)
  rw [Complex.sub_re] at ha
  rw [Complex.sub_im] at hb
  rw [poleRoot_eq hx hd,poleRoot_eq hy he,← mul_inv,one_div]
  apply inv_anti₀ (mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hx)))
    (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hy))))
  rw [← Real.sqrt_mul (abs_nonneg _)]
  exact (Real.sqrt_le_sqrt (mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _))).trans_eq
    (Real.sqrt_mul_self (norm_nonneg _))

theorem simple_pole_mass (ρ : ℂ) :
    (∫ t : ℝ, ∫ σ : ℝ, poleRoot ρ.re σ * poleRoot ρ.im t) = 64 := by
  simp_rw [integral_mul_const, poleRoot_mass, integral_const_mul,poleRoot_mass]
  norm_num


/-- The genuine reciprocal Euclidean distance is integrable over the open
box of coordinate radii four, with a uniform bound even for a central pole. -/
theorem simple_pole_area (ρ : ℂ) :
    let U := {p : ℝ × ℝ | |p.1 - ρ.re| < 4 ∧ |p.2 - ρ.im| < 4}
    let k := fun p : ℝ × ℝ => 1 / ‖(p.1 : ℂ) + p.2*I - ρ‖
    IntegrableOn k U ∧ (∫ p in U, k p) ≤ 64 := by
  intro U k
  have hU : MeasurableSet U := by
    have hx : Measurable (fun p : ℝ × ℝ => |p.1 - ρ.re|) := by fun_prop
    have hy : Measurable (fun p : ℝ × ℝ => |p.2 - ρ.im|) := by fun_prop
    exact (measurableSet_lt hx measurable_const).inter (measurableSet_lt hy measurable_const)
  have hk : Measurable k := by unfold k; fun_prop
  have hi := (poleRoot_int ρ.re).mul_prod (poleRoot_int ρ.im)
  rw [Measure.volume_eq_prod ℝ ℝ,← integrable_indicator_iff hU,← integral_indicator hU]
  have hle : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      ‖U.indicator k p‖ ≤ poleRoot ρ.re p.1 * poleRoot ρ.im p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne ρ.re),
      Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne ρ.im)] with p h₁ h₂
    by_cases h : p ∈ U
    · rw [indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ k p by dsimp [k];positivity)]
      have hs := simple_pole_majorant (s := (p.1:ℂ)+p.2*I) (ρ := ρ)
        (by simpa using h₁) (by simpa using h₂) (by simpa using h.1) (by simpa using h.2)
      simpa [k] using hs
    · rw [indicator_of_notMem h,norm_zero]
      exact mul_nonneg (poleRoot_nonneg _ _) (poleRoot_nonneg _ _)
  have hint := hi.mono' (hk.indicator hU).aestronglyMeasurable hle
  refine ⟨hint, (integral_mono_ae hint hi ?_).trans_eq ?_⟩
  · filter_upwards [hle] with p hp
    exact (le_abs_self _).trans hp
  · rw [integral_prod_mul (poleRoot ρ.re) (poleRoot ρ.im),poleRoot_mass,poleRoot_mass]
    norm_num

end RiemannResearch.Analysis
