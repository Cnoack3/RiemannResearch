import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Null level sets and the off-line contour coefficient

Source: user-provided local rescaling of the two-shift contour.
Each horizontal slice is a polynomial whose value at -5/2 is positive.
The off-line negative region is an Apollonius disk.
-/

noncomputable section
open Filter Metric MeasureTheory
open scoped ENNReal
namespace RiemannResearch.Analysis.TwoPrimeContour

/-- The signed polynomial after removal of positive factors. -/
def areaProfile (line : Prop) [Decidable line] (m : ℕ) (w : ℂ) : ℝ :=
  if line then
    4 * (w.re + 3)^2 * (‖w + 2‖ ^ 2)^m - 3 * (w.re + 2)^2 * (‖w + 3‖ ^ 2)^m
  else 4 * (‖w + 2‖ ^ 2)^m - 3 * (‖w + 3‖ ^ 2)^m

/-- On the critical line the local center stays in the right half-plane. -/
def profileRegion (line : Prop) [Decidable line] (m : ℕ) : Set ℂ :=
  {w | (line → 0 ≤ w.re) ∧ areaProfile line m w < 0}

def profileArea (line : Prop) [Decidable line] (m : ℕ) : ℝ :=
  volume.real (profileRegion line m)

theorem continuous_areaProfile (line : Prop) [Decidable line] (m : ℕ) :
    Continuous (areaProfile line m) := by
  by_cases h : line <;> unfold areaProfile <;> simp only [h, if_true, if_false] <;> fun_prop

private theorem profile_norm_two (w : ℂ) :
    ‖w + 2‖ ^ 2 = (w.re + 2)^2 + w.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  norm_num
  ring

private theorem profile_norm_three (w : ℂ) :
    ‖w + 3‖ ^ 2 = (w.re + 3)^2 + w.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  norm_num
  ring

open Polynomial in
private theorem finite_profile_section (line : Prop) [Decidable line] (m : ℕ) (y : ℝ) :
    Set.Finite {x : ℝ | areaProfile line m ⟨x,y⟩ = 0} := by
  let a : Polynomial ℝ := (X + C 2)^2
  let b : Polynomial ℝ := (X + C 3)^2
  let p : Polynomial ℝ := if line then
      C 4 * b * (a + C (y^2))^m - C 3 * a * (b + C (y^2))^m
    else C 4 * (a + C (y^2))^m - C 3 * (b + C (y^2))^m
  have he (x : ℝ) : p.eval x = areaProfile line m ⟨x,y⟩ := by
    by_cases h : line <;>
      simp only [p, a, b, areaProfile, h, if_true, if_false, eval_sub, eval_add, eval_mul,
        eval_pow, eval_C, eval_X, profile_norm_two, profile_norm_three]
  have hp : p ≠ 0 := by
    have hv : 0 < p.eval (-5/2) := by
      rw [he]
      have ht : 0 < ((1 : ℝ)/4 + y^2)^m := by positivity
      by_cases h : line <;>
        simp only [areaProfile, h, if_true, if_false, profile_norm_two, profile_norm_three] <;>
        norm_num <;> linarith only [ht]
    intro heq
    simp [heq] at hv
  refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
  intro x hx
  change p.eval x = 0
  exact (he x).trans hx

/-- Polynomial ties form a planar null set, even without restricting to the
right half-plane in the line case. -/
theorem areaProfile_ae_ne (line : Prop) [Decidable line] {m : ℕ} (_hm : 1 ≤ m) :
    ∀ᵐ w : ℂ ∂volume, areaProfile line m w ≠ 0 := by
  apply ae_iff.mpr
  simp only [ne_eq, not_not]
  have hs : MeasurableSet {w : ℂ | areaProfile line m w = 0} :=
    (isClosed_eq (continuous_areaProfile line m) continuous_const).measurableSet
  have he := MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod
  rw [← he.measure_preimage hs.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm (he.measurable hs)]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact Eventually.of_forall fun y => (finite_profile_section line m y).measure_zero volume

/-- The scale ratio inherited from the coefficients 4 and 3. -/
def diskRatio (m : ℕ) : ℝ := (4 / 3 : ℝ) ^ (m : ℝ)⁻¹

theorem diskRatio_pow {m : ℕ} (hm : 1 ≤ m) : diskRatio m ^ m = 4 / 3 :=
  Real.rpow_inv_natCast_pow (by norm_num) (Nat.ne_of_gt hm)

theorem one_lt_diskRatio {m : ℕ} (hm : 1 ≤ m) : 1 < diskRatio m := by
  have hm' : 0 < m := hm
  exact Real.one_lt_rpow (by norm_num) (by positivity)

private theorem compare_powers {m : ℕ} (hm : 1 ≤ m) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    4 * X^m - 3 * Y^m < 0 ↔ diskRatio m * X < Y := by
  have hd : 0 < diskRatio m := lt_trans zero_lt_one (one_lt_diskRatio hm)
  have hpow : (diskRatio m * X)^m < Y^m ↔ diskRatio m * X < Y := by
    constructor
    · intro ht
      exact lt_of_not_ge fun hn => ht.not_ge (pow_le_pow_left₀ hY hn m)
    · intro ht
      exact pow_lt_pow_left₀ ht (by positivity) (Nat.ne_of_gt hm)
  rw [← hpow, mul_pow, diskRatio_pow hm]
  constructor <;> intro h <;> linarith

private theorem disk_geometry (w : ℂ) {c : ℝ} (hc : 1 < c) :
    c * ‖w + 2‖^2 < ‖w + 3‖^2 ↔
      w ∈ ball (((-2 + 1 / (c - 1) : ℝ)) : ℂ) (Real.sqrt c / (c - 1)) := by
  have hd : 0 < c - 1 := by linarith
  have hc' : 0 < c := by linarith
  have he : (c - 1)^2 *
      (‖w - (((-2 + 1 / (c - 1) : ℝ)) : ℂ)‖^2 - (Real.sqrt c / (c - 1))^2)
      = (c - 1) * (c * ‖w + 2‖^2 - ‖w + 3‖^2) := by
    rw [div_pow, Real.sq_sqrt hc'.le, profile_norm_two, profile_norm_three,
      Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring
  rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by positivity)]
  constructor
  · intro h
    have h' := mul_neg_of_pos_of_neg hd (sub_neg.mpr h)
    rw [← he] at h'
    exact lt_of_not_ge fun hn => h'.not_ge (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hn))
  · intro h
    have h' := mul_neg_of_pos_of_neg (pow_pos hd 2) (sub_neg.mpr h)
    rw [he] at h'
    exact lt_of_not_ge fun hn => h'.not_ge (mul_nonneg hd.le (sub_nonneg.mpr hn))

/-- Exact disk, with no truncation by the localization radius. -/
theorem off_profile_disk {m : ℕ} (hm : 1 ≤ m) :
    {w : ℂ | areaProfile False m w < 0} =
      ball (((-2 + 1 / (diskRatio m - 1) : ℝ)) : ℂ)
        (Real.sqrt (diskRatio m) / (diskRatio m - 1)) := by
  ext w
  change areaProfile False m w < 0 ↔ _
  rw [areaProfile, if_neg (by simp : ¬False), compare_powers hm (sq_nonneg _) (sq_nonneg _)]
  exact disk_geometry w (one_lt_diskRatio hm)

/-- The universal off-line cost. In particular the first cost is 12π. -/
theorem off_profile_area {m : ℕ} (hm : 1 ≤ m) :
    (volume {w : ℂ | areaProfile False m w < 0}).toReal =
      Real.pi * diskRatio m / (diskRatio m - 1)^2 := by
  have hd : 0 < diskRatio m - 1 := sub_pos.mpr (one_lt_diskRatio hm)
  have hc : 0 < diskRatio m := lt_trans zero_lt_one (one_lt_diskRatio hm)
  rw [off_profile_disk hm, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi,
    div_pow, Real.sq_sqrt hc.le]
  ring

theorem off_profile_eq {m : ℕ} (hm : 1 ≤ m) :
    profileArea False m = Real.pi * diskRatio m / (diskRatio m - 1)^2 := by
  simpa [profileArea, profileRegion, measureReal_def] using off_profile_area hm

theorem profileRegion_subset_disk (line : Prop) [Decidable line] (m : ℕ) :
    profileRegion line m ⊆ {w : ℂ | areaProfile False m w < 0} := by
  intro w hw
  obtain ⟨hu,hw⟩ := hw
  change areaProfile False m w < 0
  by_cases h : line
  · have hu' := hu h
    rw [areaProfile, if_pos h, sub_neg] at hw
    rw [areaProfile, if_neg (by simp : ¬False), sub_neg]
    have ha : 0 < (w.re + 2)^2 := by positivity
    have hab : (w.re + 2)^2 ≤ (w.re + 3)^2 := by linarith
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab
      (by norm_num : (0:ℝ) ≤ 4)) (show 0 ≤ (‖w + 2‖ ^ 2)^m by positivity)
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [hh,hw]
  · simpa [areaProfile, h] using hw

theorem profileRegion_finite (line : Prop) [Decidable line] {m : ℕ} (hm : 1 ≤ m) :
    volume (profileRegion line m) ≠ ∞ := by
  have h := measure_mono (μ := volume) (profileRegion_subset_disk line m)
  rw [off_profile_disk hm] at h
  exact (h.trans_lt (by rw [Complex.volume_ball]; finiteness)).ne

theorem off_profile_strict {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    profileArea False m < profileArea False n := by
  have hn : 1 ≤ n := hm.trans hmn.le
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hnm : diskRatio n < diskRatio m :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (by simpa only [one_div] using
        one_div_lt_one_div_of_lt hm' (show (m : ℝ) < n by exact_mod_cast hmn))
  have hm1 := one_lt_diskRatio hm
  have hn1 := one_lt_diskRatio hn
  have hpos : 0 < diskRatio m * diskRatio n - 1 := by nlinarith
  have hd : 0 < (diskRatio m - diskRatio n) * (diskRatio m * diskRatio n - 1) :=
    mul_pos (sub_pos.mpr hnm) hpos
  rw [off_profile_eq hm, off_profile_eq hn,
    div_lt_div_iff₀ (pow_pos (sub_pos.mpr hm1) 2) (pow_pos (sub_pos.mpr hn1) 2)]
  linarith only [mul_pos Real.pi_pos hd]

theorem off_profile_one : profileArea False 1 = 12 * Real.pi := by
  have h := diskRatio_pow (m := 1) le_rfl
  rw [pow_one] at h
  rw [off_profile_eq le_rfl, h]
  ring

theorem off_profile_lower {m : ℕ} (hm : 1 ≤ m) :
    12 * Real.pi ≤ profileArea False m := by
  rw [← off_profile_one]
  rcases hm.eq_or_lt with he | ht
  · rw [he]
  · exact (off_profile_strict le_rfl ht).le

run_cmd do
  for decl in [``areaProfile_ae_ne, ``off_profile_disk, ``off_profile_area,
      ``profileRegion_finite, ``off_profile_strict, ``off_profile_lower] do
    for ax in (← Lean.collectAxioms decl) do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {ax}"

end RiemannResearch.Analysis.TwoPrimeContour
