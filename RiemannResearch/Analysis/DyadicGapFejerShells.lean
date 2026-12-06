import RiemannResearch.Analysis.DyadicPrimeGapHorizontalLimit
import RiemannResearch.Analysis.TentFourierInversion
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dyadic Fejér differences in the horizontal argument criterion

The difference of dilated squared-sinc kernels has a triangular frequency
weight extending below half the outer radius. The innermost kernel is
retained in finite telescoping. Its integral on a fixed bounded gap
interval is bounded by that interval's length times the last radius.

The dyadic difference is the user's proposed normalization. For the sine-square and
its triangular weight on ordinate sums, see Goldston and Suriajaya, arXiv:2511.20059,
§3, equations (3.1)–(3.3). The Fourier convention here uses cycles per unit. -/

noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicGapFejer
open TentFourierIntegral TentFourierInversion MarkedFourierTail DyadicPrimeGapZeroMode

def radius (j : ℕ) : ℝ := (1 / 2 : ℝ)^j

theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

theorem radius_succ (j : ℕ) : radius (j + 1) = radius j / 2 := by
  simp [radius, pow_succ, div_eq_mul_inv]

def kernel (h x : ℝ) := h * Real.sinc (Real.pi * h * x)^2

def triangle (h α : ℝ) := tent h α / h

def shellKernel (j : ℕ) (x : ℝ) := kernel (radius j) x - kernel (radius (j + 1)) x

def shellMultiplier (j : ℕ) (α : ℝ) := triangle (radius j) α - triangle (radius (j + 1)) α

private theorem kernel_eq {h : ℝ} (hh : 0 < h) (x : ℝ) :
    kernel h x = tentTransform h x / h := by
  by_cases hx : x = 0
  · subst x
    simp [kernel, tentTransform, pow_two, hh.ne']
  · have hp : Real.pi * h * x ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hh.ne') hx
    rw [kernel, tentTransform, if_neg hx, Real.sinc_of_ne_zero hp]
    field_simp [Real.pi_ne_zero, hh.ne', hx]

private def character (x α : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x * α : ℝ) : ℂ) * Complex.I)

private theorem kernel_int {h : ℝ} (hh : 0 < h) (α : ℝ) :
    (∫ x : ℝ, character x α * (kernel h x : ℂ)) = (triangle h α : ℂ) := by
  have hcast (x : ℝ) : (kernel h x : ℂ) = (tentTransform h x : ℂ) * (h : ℂ)⁻¹ := by
    rw [kernel_eq hh, Complex.ofReal_div, div_eq_mul_inv]
  simp_rw [hcast, ← mul_assoc]
  rw [integral_mul_const]
  change (∫ x : ℝ, Complex.exp (((2 * Real.pi * x * α : ℝ) : ℂ) * Complex.I) *
    (tentTransform h x : ℂ)) * (h : ℂ)⁻¹ = _
  rw [integral_tentTransform_phase h hh.le α]
  simp [triangle, div_eq_mul_inv]

private theorem kernel_character_integrable {h : ℝ} (hh : 0 < h) (α : ℝ) :
    Integrable (fun x : ℝ => character x α * (kernel h x : ℂ)) := by
  have hk : Integrable (fun x : ℝ => (kernel h x : ℂ)) := by
    simpa only [kernel_eq hh, Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_mul,
      Complex.ofReal_inv] using
      (tentTransform_integrable_complex h).mul_const ((h : ℂ)⁻¹)
  have hc : Continuous (fun x => character x α) := by unfold character; fun_prop
  have hz : Integrable (fun x : ℝ => (kernel h x : ℂ) * character x α) := by
    apply hk.mul_bdd (c := 1) hc.aestronglyMeasurable
    filter_upwards with x
    simp [character, Complex.norm_exp]
  exact hz.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)

/-- Ordinary Fourier integral of the proposed dyadic difference. The negative
Fourier sign gives the same answer by evenness of both triangular weights. -/
theorem shell_fourier (j : ℕ) (α : ℝ) :
    (∫ x : ℝ, Complex.exp (((2 * Real.pi * x * (-α) : ℝ) : ℂ) * Complex.I) *
      (shellKernel j x : ℂ)) = (shellMultiplier j α : ℂ) := by
  change (∫ x : ℝ, character x (-α) * (shellKernel j x : ℂ)) = _
  simp only [shellKernel, Complex.ofReal_sub, mul_sub]
  rw [integral_sub (kernel_character_integrable (radius_pos j) _) (kernel_character_integrable
    (radius_pos (j + 1)) _), kernel_int (radius_pos j), kernel_int (radius_pos (j + 1))]
  simp [shellMultiplier, triangle, tent]

theorem shell_inner {j : ℕ} {α : ℝ} (ha : |α| ≤ radius (j + 1)) :
    shellMultiplier j α = |α| / radius j := by
  have h := radius_pos j
  rw [radius_succ] at ha
  simp only [shellMultiplier, triangle, tent, radius_succ,
    max_eq_left (show 0 ≤ radius j - |α| by linarith),
    max_eq_left (show 0 ≤ radius j / 2 - |α| by linarith)]
  field_simp [h.ne']
  ring

theorem shell_outer {j : ℕ} {α : ℝ} (hl : radius (j + 1) ≤ |α|) (hu : |α| ≤ radius j) :
    shellMultiplier j α = 1 - |α| / radius j := by
  simp only [shellMultiplier, triangle, tent, max_eq_left (sub_nonneg.mpr hu),
    max_eq_right (sub_nonpos.mpr hl), zero_div, sub_zero]
  rw [sub_div, div_self (radius_pos j).ne']

theorem shell_outside {j : ℕ} {α : ℝ} (h : radius j ≤ |α|) :
    shellMultiplier j α = 0 := by
  have ht := radius_pos j
  simp only [shellMultiplier, triangle, tent, radius_succ, max_eq_right (sub_nonpos.mpr h),
    max_eq_right (show radius j / 2 - |α| ≤ 0 by linarith), zero_div, sub_self]

/-- Every non-increasing dyadic scale here is inside the original unit band. -/
theorem shell_zero_outside_unit (j : ℕ) {α : ℝ} (ha : 1 ≤ |α|) :
    shellMultiplier j α = 0 := by
  apply shell_outside
  have hr : radius j ≤ 1 := by
    exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  exact hr.trans ha

/-- Spectra agreeing on the unit band give identical integrands at every one of
these dyadic scales, regardless of what their tails do. -/
theorem shell_tests_depend_only_on_band {F G : ℝ → ℂ}
    (h : ∀ α, |α| ≤ 1 → F α = G α) (j : ℕ) :
    (fun α => (shellMultiplier j α : ℂ) * F α) =
      (fun α => (shellMultiplier j α : ℂ) * G α) := by
  funext α
  by_cases ha : |α| ≤ 1
  · rw [h α ha]
  · simp [shell_zero_outside_unit j (le_of_lt (lt_of_not_ge ha))]

/-- The complement of the unit tent gives the sine model's centered structure
factor, including its flat part outside the unit band. -/
theorem unit_triangle_complement (α : ℝ) : 1 - triangle 1 α = min |α| 1 := by
  by_cases ha : |α| ≤ 1
  · simp [triangle, tent, max_eq_left (sub_nonneg.mpr ha), min_eq_left ha]
  · have hb : 1 ≤ |α| := (lt_of_not_ge ha).le
    simp [triangle, tent, max_eq_right (sub_nonpos.mpr hb), min_eq_right hb]

/-- A nonzero frequency below the proposed inner edge still has weight one quarter. -/
theorem shell_quarter (j : ℕ) :
    0 < radius j / 4 ∧ radius j / 4 < radius (j + 1) ∧
      shellMultiplier j (radius j / 4) = 1 / 4 := by
  have hp := radius_pos j
  have ha : |radius j / 4| = radius j / 4 := abs_of_pos (by positivity)
  have hb : radius j / 4 < radius (j + 1) := by rw [radius_succ]; linarith
  refine ⟨by positivity, hb, ?_⟩
  rw [shell_inner (ha.trans_le hb.le), ha]
  field_simp [hp.ne']

theorem shell_zero (j : ℕ) : shellMultiplier j 0 = 0 := by
  rw [shell_inner (by simpa using (radius_pos (j + 1)).le : |(0 : ℝ)| ≤ radius (j + 1))]
  simp

theorem finite_multiplier (J : ℕ) (α : ℝ) :
    triangle 1 α = (∑ j ∈ Finset.range J, shellMultiplier j α) + triangle (radius J) α := by
  simp only [shellMultiplier, Finset.sum_range_sub', radius, pow_zero, sub_add_cancel]

private theorem kernel_continuous (h : ℝ) : Continuous (kernel h) :=
  continuous_const.mul ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)

def shellMass (j : ℕ) (l r : ℝ) : ℝ := ∫ x in l..r, shellKernel j x

/-- The entire finite remainder is the last dilated kernel, including at frequency zero. -/
theorem finite_hole (J : ℕ) (l r : ℝ) :
    (∫ x in l..r, Real.sinc (Real.pi * x)^2) =
      (∑ j ∈ Finset.range J, shellMass j l r) + ∫ x in l..r, kernel (radius J) x := by
  have h (j : ℕ) : shellMass j l r =
      (∫ x in l..r, kernel (radius j) x) - ∫ x in l..r, kernel (radius (j + 1)) x := by
    exact intervalIntegral.integral_sub ((kernel_continuous _).intervalIntegrable l r)
      ((kernel_continuous _).intervalIntegrable l r)
  simp only [h, Finset.sum_range_sub', radius, pow_zero, sub_add_cancel, kernel, mul_one, one_mul]

theorem finite_hole_error (J : ℕ) (l r : ℝ) :
    |(∫ x in l..r, Real.sinc (Real.pi * x)^2) - ∑ j ∈ Finset.range J, shellMass j l r| ≤
      radius J * |r - l| := by
  rw [finite_hole J l r, add_sub_cancel_left]
  have hk (x : ℝ) : ‖kernel (radius J) x‖ ≤ radius J := by
    rw [Real.norm_eq_abs, kernel, abs_of_nonneg (mul_nonneg (radius_pos _).le (sq_nonneg _))]
    have hs := pow_le_pow_left₀ (abs_nonneg (Real.sinc (Real.pi * radius J * x)))
      (Real.abs_sinc_le_one _) 2
    rw [sq_abs, one_pow] at hs
    simpa using mul_le_mul_of_nonneg_left hs (radius_pos J).le
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hk x)

theorem shellMass_partial_tendsto (l r : ℝ) :
    Tendsto (fun J => ∑ j ∈ Finset.range J, shellMass j l r) atTop
      (𝓝 (∫ x in l..r, Real.sinc (Real.pi * x)^2)) := by
  have hd : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have he : Tendsto (fun J => (∫ x in l..r, Real.sinc (Real.pi * x)^2) -
      ∑ j ∈ Finset.range J, shellMass j l r) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hd.mul_const |r - l|)
    exact Filter.Eventually.of_forall fun J => finite_hole_error J l r
  simpa only [sub_sub_cancel, sub_zero] using
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ x in l..r, Real.sinc (Real.pi * x)^2)
      atTop (𝓝 _)).sub he)

/-- An arbitrary growing number of dyadic scales recovers the deterministic target.
The comparison with the horizontal argument of the actual zeros is still an estimate. -/
theorem zeroMode_sine_iff_dyadic_horizontal (p q : ℝ → ℕ) {J : ℝ → ℕ}
    (hJ : Tendsto J atTop atTop) {l r : ℝ} (hlr : l ≤ r) :
    Tendsto (fun T => phaseMoment (p T) (q T) 0 0 T l r) atTop
      (𝓝 ((∫ u in l..r, DyadicAnchoredSinePairs.sineDensity u : ℝ) : ℂ)) ↔
    Tendsto (fun T => horizontalMean T l r - selfWeight l r +
      ∑ j ∈ Finset.range (J T), shellMass j l r) atTop (𝓝 0) := by
  rw [zeroMode_sine_iff_horizontal_argument p q hlr]
  let v := ∫ x in l..r, Real.sinc (Real.pi * x)^2
  have hs : Tendsto (fun T => ∑ j ∈ Finset.range (J T), shellMass j l r) atTop (𝓝 v) :=
    (shellMass_partial_tendsto l r).comp hJ
  constructor
  · intro h
    have hh := (h.sub_const (selfWeight l r)).add hs
    change Tendsto _ _ (𝓝 ((selfWeight l r - v - selfWeight l r) + v)) at hh
    simpa only [show selfWeight l r - v - selfWeight l r + v = 0 by ring] using hh
  · intro h
    have hh := (h.sub hs).add_const (selfWeight l r)
    change Tendsto _ _ (𝓝 ((0 - v) + selfWeight l r)) at hh
    change Tendsto _ _ (𝓝 (selfWeight l r - v))
    rw [show selfWeight l r - v = (0 - v) + selfWeight l r by ring]
    refine hh.congr' (Filter.Eventually.of_forall fun T => ?_)
    dsimp
    ring

/-- info: 'RiemannResearch.Analysis.DyadicGapFejer.shell_fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shell_fourier

/-- info: 'RiemannResearch.Analysis.DyadicGapFejer.shell_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shell_quarter

/-- info: 'RiemannResearch.Analysis.DyadicGapFejer.zeroMode_sine_iff_dyadic_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroMode_sine_iff_dyadic_horizontal

end RiemannResearch.Analysis.DyadicGapFejer
