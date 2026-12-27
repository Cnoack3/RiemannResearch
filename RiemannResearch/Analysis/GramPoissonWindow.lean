import RiemannResearch.Analysis.PrimePowerGammaGram
import RiemannResearch.Analysis.DyadicSineBonferroni

/-!
# A multiplicative approximation for microscopic coherent zeta probes

Source: user-provided zeta Gram GUE criterion. The moving argument can go to
infinity. Only the physical displacement must tend to zero. The survival
estimate is uniform in the size of a finite cloud, including repeated sites.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.GramPoisson
open ZetaFockScaling MontgomeryPositiveGap

def P (u : ℝ) : ℝ := 1 / (Real.pi * (1 + u^2))

def G (t u : ℝ) : ℝ := ‖entry t u‖ ^ 2 / Real.pi

/-- The second factor in the finite Gram energy is conjugated. -/
theorem gram_conjugate (t u : ℝ) :
    entry t u * star (entry t u) = ((Real.pi * G t u : ℝ) : ℂ) := by
  rw [show Real.pi * G t u = ‖entry t u‖ ^ 2 by unfold G; field_simp]
  rw [← Complex.normSq_eq_norm_sq]
  exact Complex.mul_conj _

/-- The inverse has negative imaginary part for positive u.
Its real part equals its squared modulus. -/
theorem cauchy_parts (u : ℝ) :
    ((z u)⁻¹).im = -u/(1+u^2) ∧
    ((z u)⁻¹).re = 1/(1+u^2) ∧
    ‖(z u)⁻¹‖^2 = 1/(1+u^2) := by
  have hz : ‖z u‖^2 = 1 + u^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [z, sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.inv_im, Complex.normSq_eq_norm_sq, hz]
    simp [z, neg_div]
  · rw [Complex.inv_re, Complex.normSq_eq_norm_sq, hz]
    simp [z]
  · rw [norm_inv, inv_pow, hz, one_div]

theorem P_pos (u : ℝ) : 0 < P u := by unfold P; positivity

theorem G_nonneg (t u : ℝ) : 0 ≤ G t u := by unfold G; positivity

theorem factor (t u : ℝ) : G t u = ‖z u * entry t u‖^2 * P u := by
  have hz : ‖z u‖^2 = 1 + u^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [z, sq]
  rw [G, norm_mul, mul_pow, hz, P]
  field_simp

theorem moving_residue {t u : ℝ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < t T)
    (hu : Tendsto (fun T => t T * u T) atTop (𝓝 0)) :
    Tendsto (fun T => z (u T) * entry (t T) (u T)) atTop (𝓝 1) := by
  have h : Tendsto (fun T => 1 + (t T : ℂ) * z (u T)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hm := ht.ofReal.add (hu.ofReal.mul_const Complex.I)
      have h1 := (tendsto_const_nhds (x := (1 : ℂ))).add hm
      simpa [z, mul_add, mul_assoc] using h1
    · filter_upwards [hp] with T hT
      change 1 + (t T : ℂ) * z (u T) ≠ 1
      simpa using mul_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne') (z_ne (u T))
  have hn : Tendsto (fun T => (t T : ℂ) * z (u T) *
      riemannZeta (1 + (t T : ℂ) * z (u T))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using riemannZeta_residue_one.comp h
  have hd : Tendsto (fun T => (t T : ℂ) * riemannZeta (1 + (t T : ℂ)))
      atTop (𝓝 1) := by
    simpa [z] using residue ht hp (tendsto_const_nhds (x := (0 : ℝ)))
  have hq := hn.div hd one_ne_zero
  rw [div_one] at hq
  apply hq.congr'
  filter_upwards [hp] with T hT
  simp only [Pi.div_apply, entry]
  rw [mul_assoc, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hT.ne'), mul_div_assoc]

def radius (T : ℝ) := Real.sqrt (unfoldingScale T)
def width (T : ℝ) := (unfoldingScale T)⁻¹

theorem scale_up : Tendsto unfoldingScale atTop atTop :=
  Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)

theorem shrink (B : ℝ) :
    Tendsto (fun T => width T * (B + radius T)) atTop (𝓝 0) := by
  have h1 := (tendsto_inv_atTop_zero.comp scale_up)
  have h2 := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp scale_up)
  have h := (h1.mul_const B).add h2
  rw [zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [scale_up.eventually_gt_atTop 0] with T hT
  simp only [width, radius, Function.comp_apply, mul_add]
  have hs := Real.sq_sqrt hT.le
  have hp : 0 < Real.sqrt (unfoldingScale T) := by positivity
  field_simp
  nlinarith

/-- Uniform *relative* accuracy on the growing window with an arbitrary fixed offset. -/
theorem growing (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ u : ℝ, |u| ≤ |B| + radius T →
      |G (width T) u - P u| ≤ ε * P u := by
  classical
  let Bad := fun T u => |u| ≤ |B| + radius T ∧
    ¬ |G (width T) u - P u| ≤ ε * P u
  let f := fun T => if h : ∃ u, Bad T u then Classical.choose h else 0
  have hb (T : ℝ) : |f T| ≤ |B| + radius T := by
    unfold f
    split
    · rename_i h; exact (Classical.choose_spec h).1
    · rw [abs_zero]; unfold radius; positivity
  have hp : ∀ᶠ T in atTop, 0 < width T := by
    filter_upwards [scale_up.eventually_gt_atTop 0] with T hT
    exact inv_pos.mpr hT
  have hu : Tendsto (fun T => width T * f T) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (shrink |B|)
    filter_upwards [hp] with T hT
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left (hb T) hT.le
  have hh := (moving_residue (t := width) (u := f)
    (tendsto_inv_atTop_zero.comp scale_up) hp hu).norm.pow 2
  rw [norm_one, one_pow] at hh
  filter_upwards [Metric.tendsto_nhds.mp hh ε he] with T hT
  rw [Real.dist_eq] at hT
  intro u hu
  by_contra h
  have ex : ∃ u, Bad T u := ⟨u,hu,h⟩
  have hbad : Bad T (f T) := by simpa only [f, dif_pos ex] using Classical.choose_spec ex
  apply hbad.2
  rw [factor, ← sub_one_mul, abs_mul, abs_of_pos (P_pos _)]
  exact mul_le_mul_of_nonneg_right hT.le (P_pos _).le

/-- Relative control of a nonnegative statistic controls its Laplace test without
a cardinality bound or an exponential moment assumption. -/
theorem exp_stability {A Y ε : ℝ} (hY : 0 ≤ Y) (he : 0 ≤ ε) (he' : ε ≤ 1 / 2)
    (h : |A - Y| ≤ ε * Y) : |Real.exp (-A) - Real.exp (-Y)| ≤ 2*ε := by
  have small (x y : ℝ) (hx : Y/2 ≤ x) (hd : y-x ≤ ε*Y) :
      Real.exp (-x) - Real.exp (-y) ≤ 2*ε := by
    have h1 : 1 - Real.exp (x-y) ≤ ε*Y := by linarith [Real.add_one_le_exp (x-y)]
    have h2 : Real.exp (-x) * Y ≤ 2 := by
      rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos x)]
      linarith [Real.add_one_le_exp x]
    calc
      _ = Real.exp (-x) * (1 - Real.exp (x-y)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, show -x + (x-y) = -y by ring]
      _ ≤ Real.exp (-x) * (ε*Y) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ 2*ε := by nlinarith [mul_le_mul_of_nonneg_right h2 he]
  have ha := abs_le.mp h
  exact abs_sub_le_iff.mpr ⟨small A Y (by nlinarith [ha.1]) (by linarith [ha.1]),
    small Y A (by linarith) ha.2⟩

end RiemannResearch.Analysis.GramPoisson
