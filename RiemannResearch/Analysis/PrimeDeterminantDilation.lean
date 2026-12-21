import RiemannResearch.Analysis.DyadicPrimeDeterminantError
import RiemannResearch.Analysis.PrimeDeterminantGapModes
import RiemannResearch.Analysis.PrimeGramCurvature
import RiemannResearch.Analysis.PrimeOnlySineKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A prime determinant estimate on the whole dilation axis

Source: the user-provided moving determinant question. Use the decay of
sinc in the mixed term before taking the second moment. The two comparison
profiles have exactly computable integrals against the inverse-square weight.
-/
noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeDeterminantDilation
open PrimeGramCurvature MontgomeryPrimeTrace HarmonicGap DyadicPrimeSineGap

def shape (h : ℝ) := 1 - Real.sinc (Real.pi*h)^2

theorem shape_nonneg (h : ℝ) : 0 ≤ shape h := by
  unfold shape
  rw [← sq_abs]
  exact sub_nonneg.mpr (pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _))

theorem shape_near {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) : h^2 ≤ shape h := by
  rcases hh.eq_or_lt with rfl | hp
  · simp [shape]
  let x := Real.pi*h/2
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x ≤ Real.pi/2 := by
    unfold x
    linarith [mul_le_of_le_one_right Real.pi_pos.le h1]
  have hl : h ≤ Real.sin x := by
    apply le_trans _ (Real.mul_le_sin hx.le hx1)
    unfold x
    field_simp
    <;> norm_num
  have he : Real.sinc (Real.pi*h) = Real.sinc x * Real.cos x := by
    rw [show Real.pi*h = 2*x by unfold x; ring,
      Real.sinc_of_ne_zero (by positivity), Real.sin_two_mul, Real.sinc_of_ne_zero hx.ne']
    field_simp
  have hb : Real.sinc x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
  rw [shape, he, mul_pow]
  linarith only [pow_le_pow_left₀ hh hl 2, Real.sin_sq_add_cos_sq x,
    mul_le_mul_of_nonneg_right hb (sq_nonneg (Real.cos x))]

private theorem decay {h : ℝ} (h1 : 1 ≤ h) :
    |Real.sinc (Real.pi*h)| * h ≤ 1/2 := by
  have hp : 0 < h := by linarith
  rw [Real.sinc_of_ne_zero (by positivity), abs_div, abs_of_pos (by positivity : 0 < Real.pi*h),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < Real.pi*h)]
  nlinarith only [mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (Real.pi*h)) hp.le,
    mul_le_mul_of_nonneg_right Real.two_le_pi hp.le]

theorem shape_far {h : ℝ} (h1 : 1 ≤ h) : 1 ≤ 2 * shape h := by
  have ha := (le_mul_of_one_le_right (abs_nonneg _) h1).trans (decay h1)
  unfold shape
  rw [← sq_abs]
  nlinarith [abs_nonneg (Real.sinc (Real.pi*h))]

/-- Away from a tie the linear kernel error is multiplied by a decaying sinc. -/
private theorem modulus_square {a b d h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (he : |a - b| ≤ d * h) (hs : b * h ≤ 1 / 2) :
    |a^2-b^2| ≤ d + d^2*h^2 := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  calc
    _ ≤ (d*h + 2*b) * (d*h) := by
      apply mul_le_mul _ he (abs_nonneg _) (add_nonneg ((abs_nonneg _).trans he) (by positivity))
      linarith [(abs_le.mp he).2]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hs hd]

/-- The comparison profile in the second term is dilated by 1/log T.
The estimate covers all h ≥ 0, with no upper bound depending on T. -/
theorem two_scale_bound :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ h : ℝ, 0 ≤ h →
      |rawDet T h - shape h| ≤ A / Real.log T * shape h + B * shape (h / Real.log T) := by
  obtain ⟨C,hC,hb⟩ := two_point_error_min
  obtain ⟨D,hD,hz⟩ := determinant_bound
  obtain ⟨E,hE,hk⟩ := exists_primeOnlyKernel_sine_bound
  let A := C + 2*(D+2*E)
  let B := 8*E^2 + 20
  have ha : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A,B,ha,hB,?_⟩
  filter_upwards [hb,hz,prime_uniform,eventually_gt_atTop (1:ℝ)] with T ht hd hp h
  have hl := Real.log_pos h
  intro t ht0
  have hx := mul_nonneg (div_pos ha hl).le (shape_nonneg t)
  have hy := mul_nonneg hB.le (shape_nonneg (t/Real.log T))
  rcases le_total t 1 with h1|h1
  · apply le_add_of_le_of_nonneg _ hy
    apply (ht t).trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hl.le
    exact mul_le_mul (by unfold A; linarith) ((min_le_left _ _).trans (shape_near ht0 h1))
      (le_min (sq_nonneg _) (abs_nonneg _)) ha.le
  rcases le_total (Real.log T) t with hbig|hsmall
  · have hs := shape_far ((le_div_iff₀ hl).mpr (by simpa using hbig) : 1 ≤ t / Real.log T)
    have hr : |rawDet T t - shape t| ≤ 10 := by
      rw [rawDet, diagSq, abs_le]
      have hu : shape t ≤ 1 := sub_le_self _ (sq_nonneg _)
      constructor <;> nlinarith [hp t, hp 0, norm_nonneg (primeOnlyKernel T t),
        norm_nonneg (primeOnlyKernel T 0), shape_nonneg t]
    apply hr.trans
    apply le_add_of_nonneg_of_le hx
    unfold B
    nlinarith only [hs, mul_nonneg (sq_nonneg E) (shape_nonneg (t/Real.log T))]
  have hz0 := hd 0
  simp only [mul_zero, Real.sinc_zero, one_pow, abs_zero, add_zero, mul_one] at hz0
  have he := (abs_norm_sub_norm_le (primeOnlyKernel T t)
    (Real.sinc (Real.pi*t) : ℂ)).trans (hk T h t)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0] at he
  have he' := he.trans (show E * (1+t) / Real.log T ≤ 2*E/Real.log T*t by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hl.le)
  have hm := modulus_square (norm_nonneg _) (abs_nonneg _) (by positivity) he' (decay h1)
  rw [sq_abs] at hm
  unfold shape at ⊢
  rw [two_point_error_identity, determinantMode_eq T t]
  apply (abs_sub _ _).trans
  apply (add_le_add hz0 hm).trans
  change _ ≤ A / Real.log T * shape t + B * shape (t / Real.log T)
  rw [← add_assoc, ← add_div, div_mul_eq_mul_div A]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ hl.le
    unfold A
    nlinarith only [mul_le_mul_of_nonneg_left (shape_far h1) (by positivity : 0 ≤ D+2*E),
      mul_nonneg hC.le (shape_nonneg t)]
  · calc
      _ = 4*E^2 * (t / Real.log T)^2 := by ring
      _ ≤ _ := mul_le_mul (by unfold B; nlinarith)
        (shape_near (div_nonneg ht0 hl.le) ((div_le_one hl).mpr hsmall)) (sq_nonneg _) hB.le

open Lean in
run_cmd do
  for decl in [``shape_near,
               ``shape_far,
               ``two_scale_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.PrimeDeterminantDilation
