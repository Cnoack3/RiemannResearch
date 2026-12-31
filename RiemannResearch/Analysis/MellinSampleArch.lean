import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import RiemannResearch.RH.WeilCutoffArchimedeanConvergence
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.GammaRBracket
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.DigammaGrowthWide
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The Gaussian contour to the right of the digamma poles

Source: *Mellin sampling at zeta ordinates*, page 5, with a finite
rectangle. Keeping the left endpoint at R/2 avoids residue terms.
-/
noncomputable section
open Filter MeasureTheory Complex Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleGaussian

def arch (z : ℂ) := (digamma (1/4 + I*z/2) + digamma (1/4 - I*z/2))/2 -
  (Real.log Real.pi : ℂ)

theorem arch_real (t : ℝ) : arch t = (EF.gammaBracket t : ℂ) := by
  have h := WeilEF.gammaR_bracket t
  rw [WeilEF.logDeriv_Gammaℝ (s := 1/2 + (t:ℂ)*I) (by simp),
      WeilEF.logDeriv_Gammaℝ (s := 1/2 - (t:ℂ)*I) (by simp),
      show ((1:ℂ)/2 + (t:ℂ)*I)/2 = 1/4 + I*t/2 by ring,
      show ((1:ℂ)/2 - (t:ℂ)*I)/2 = 1/4 - I*t/2 by ring,
      show (t:ℂ)/2*I = I*t/2 by ring] at h
  unfold EF.gammaBracket arch
  push_cast at h ⊢
  linear_combination h

private theorem digamma_regular {w : ℂ} (h : w.im ≠ 0) : ∀ k : ℕ, w ≠ -k := by
  intro k he
  rw [he] at h
  simp at h

private theorem digamma_diff {w : ℂ} (h : w.im ≠ 0) :
    DifferentiableAt ℂ digamma w := by
  have ha := digamma_regular h
  have hΓ : AnalyticAt ℂ Gamma w := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [(isOpen_ne_fun Complex.continuous_im
      (continuous_const (y := (0:ℝ)))).mem_nhds h] with z hz
    exact differentiableAt_Gamma z (digamma_regular hz)
  rw [show digamma = fun z => deriv Gamma z / Gamma z by
    funext z
    rw [digamma_def, logDeriv_apply]]
  exact (hΓ.deriv.div hΓ (Gamma_ne_zero ha)).differentiableAt

theorem arch_diff {z : ℂ} (h : 0 < z.re) : DifferentiableAt ℂ arch z := by
  have hp : (1/4 + I*z/2).im ≠ 0 := by simp; linarith
  have hn : (1/4 - I*z/2).im ≠ 0 := by simp; linarith
  have h₁ : DifferentiableAt ℂ (fun z : ℂ => 1/4 + I*z/2) z := by fun_prop
  have h₂ : DifferentiableAt ℂ (fun z : ℂ => 1/4 - I*z/2) z := by fun_prop
  exact (((digamma_diff hp).comp z h₁ |>.add ((digamma_diff hn).comp z h₂)).div_const 2).sub_const _


private theorem digamma_step (w : ℂ) (hw : 1 ≤ |w.im|) (n : ℕ) :
    ‖digamma (w+n) - digamma w‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ : 1 ≤ ‖w+n‖ :=
      le_trans (by simpa using hw : 1 ≤ |(w+n).im|) (abs_im_le_norm _)
    have hi : ‖(w+n)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h₀
    have hne : (w+n).im ≠ 0 := by
      simp only [add_im, natCast_im, add_zero, ne_eq]
      intro hh
      simp [hh] at hw
      linarith
    rw [Nat.cast_succ, ← add_assoc, Complex.digamma_apply_add_one _
      (digamma_regular hne), add_sub_right_comm, Nat.cast_succ]
    exact (norm_add_le _ _).trans (add_le_add ih hi)

theorem digamma_box : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 4 ≤ R → ∀ w : ℂ,
    1 ≤ |w.im| → |w.im| ≤ R → |w.re| ≤ R → ‖digamma w‖ ≤ C * R := by
  obtain ⟨C,hC,h⟩ := ThmE.digamma_growth_wide
  refine ⟨2*C + 2, by positivity, ?_⟩
  intro R hR w hl hu hr
  have hb (s : ℂ) (hs : 1/4 ≤ s.re) (hs' : s.re ≤ 2) (hi : s.im = w.im) :
      ‖digamma s‖ ≤ C * (2*R) := by
    apply (h s hs hs').trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [hi]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 2 + |w.im| by positivity)]
  rw [abs_le] at hr
  by_cases hh : w.re < 1/4
  · let n := ⌈1/4 - w.re⌉₊
    have hn : 1/4 - w.re ≤ n := Nat.le_ceil _
    have hn' : (n:ℝ) < 1/4 - w.re + 1 := Nat.ceil_lt_add_one (by linarith)
    have hx := hb (w+n) (by simp; linarith) (by simp; linarith) (by simp)
    have ht := norm_sub_norm_le (digamma w) (digamma (w+n))
    rw [norm_sub_rev] at ht
    linarith [digamma_step w hl n]
  · let n := ⌊w.re - 1/4⌋₊
    have hn : (n:ℝ) ≤ w.re - 1/4 := Nat.floor_le (by linarith)
    have hn' : w.re - 1/4 < (n:ℝ) + 1 := Nat.lt_floor_add_one _
    have hx := hb (w-n) (by simp; linarith) (by simp; linarith) (by simp)
    have ht := norm_sub_norm_le (digamma w) (digamma (w-n))
    have hs := digamma_step (w-n) (by simpa using hl) n
    rw [sub_add_cancel] at hs
    linarith


theorem arch_box : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 4 ≤ R → ∀ z : ℂ,
    R/2 ≤ z.re → z.re ≤ 3*R/2 → 0 ≤ z.im → z.im ≤ R/2 → ‖arch z‖ ≤ C * R := by
  obtain ⟨C,hC,h⟩ := digamma_box
  refine ⟨C + |Real.log Real.pi|, by positivity, ?_⟩
  intro R hR z hl hu hi hj
  have hp := h R hR (1/4 + I*z/2) (by simp; linarith [le_abs_self (z.re/2)])
    (by rw [abs_le]; simp; constructor <;> linarith)
    (by rw [abs_le]; simp; constructor <;> linarith)
  have hn := h R hR (1/4 - I*z/2) (by simp; linarith [le_abs_self (z.re/2)])
    (by rw [abs_le]; simp; constructor <;> linarith)
    (by rw [abs_le]; simp; constructor <;> linarith)
  unfold arch
  apply (norm_sub_le _ _).trans
  rw [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have ht := (norm_add_le _ _).trans (add_le_add hp hn)
  nlinarith [abs_nonneg (Real.log Real.pi)]

def integrand (R x : ℝ) (z : ℂ) :=
  cexp (I*z*x - (z-R)^2 / (2*R)) * arch z

theorem integrand_diff {z : ℂ} (hz : 0 < z.re) (R x : ℝ) :
    DifferentiableAt ℂ (integrand R x) z := by
  exact DifferentiableAt.mul (by fun_prop) (arch_diff hz)

theorem integrand_norm {R x : ℝ} (hR : 4 ≤ R) (hx : 12 ≤ x)
    (z : ℂ) (hi : 0 ≤ z.im) (hj : z.im ≤ R / 2)
    (he : z.re = R / 2 ∨ z.re = 3 * R / 2 ∨ z.im = R / 2) :
    ‖integrand R x z‖ ≤ Real.exp (-R/8) * ‖arch z‖ := by
  have hpos : 0 < R := by linarith
  unfold integrand
  rw [norm_mul,Complex.norm_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  rw [show (2:ℂ)*R = ((2*R:ℝ):ℂ) by push_cast; rfl]
  rw [Complex.sub_re,Complex.div_ofReal_re,pow_two]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    ofReal_re, ofReal_im, I_re, I_im]
  have h1 := mul_le_mul_of_nonneg_right hx hi
  have h2 : z.im ^ 2 ≤ R * z.im / 2 := by nlinarith
  field_simp
  rcases he with h|h|h
  · rw [h]; nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]
  · rw [h]; nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]
  · rw [h]; nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg R),
      sq_nonneg (z.re - R)]


def middle (R x : ℝ) :=
  ∫ t in R/2..3*R/2, integrand R x t

theorem middle_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 4 ≤ R → ∀ x : ℝ, 12 ≤ x →
      ‖middle R x‖ ≤ C * R^2 * Real.exp (-R/8) := by
  obtain ⟨C,hC,h⟩ := arch_box
  refine ⟨2*C, by positivity, ?_⟩
  intro R hR x hx
  have hp : 0 < R := by linarith
  let f := integrand R x
  have hu : Set.uIcc (R/2) (3*R/2) = Set.Icc (R/2) (3*R/2) :=
    Set.uIcc_of_le (by linarith)
  have hv : Set.uIcc (0:ℝ) (R/2) = Set.Icc (0:ℝ) (R/2) :=
    Set.uIcc_of_le (by linarith)
  have hd := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((R/2:ℝ):ℂ) (((3*R/2:ℝ):ℂ) + ((R/2:ℝ):ℂ)*I) (by
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, hu]
      intro z hz
      exact (integrand_diff (by linarith [show R/2 ≤ z.re from hz.1.1]) R x).differentiableWithinAt)
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_im, Complex.mul_im,
    Complex.I_im, mul_one, zero_add, Complex.ofReal_zero] at hd
  let M := Real.exp (-R/8) * (C*R)
  have he (u v : ℝ) (hu : R/2 ≤ u) (hw : u ≤ 3*R/2) (hv : 0 ≤ v) (hj : v ≤ R/2)
      (hb : u = R/2 ∨ u = 3*R/2 ∨ v = R/2) :
      ‖f ((u:ℂ) + v*I)‖ ≤ M := by
    apply (integrand_norm hR hx _ (by simpa using hv) (by simpa using hj) (by simpa using hb)).trans
    exact mul_le_mul_of_nonneg_left (h R hR _ (by simpa using hu) (by simpa using hw)
      (by simpa using hv) (by simpa using hj))
      (Real.exp_pos _).le
  have ht : ‖∫ t in R/2..3*R/2, f ((t:ℂ) + ((R/2:ℝ):ℂ)*I)‖ ≤ M*R := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := R/2) (b := 3*R/2)
      (f := fun t : ℝ => f ((t:ℂ) + ((R/2:ℝ):ℂ)*I)) (C := M) (by
        intro t h
        rw [Set.uIoc_of_le (by linarith : R/2 ≤ 3*R/2)] at h
        exact he _ _ h.1.le h.2 (by positivity) le_rfl (Or.inr (Or.inr rfl)))
    rwa [show 3*R/2 - R/2 = R by ring, abs_of_pos hp] at hb
  have hs (u : ℝ) (hh : u = R/2 ∨ u = 3*R/2) :
      ‖I • ∫ v in (0:ℝ)..R/2, f ((u:ℂ) + v*I)‖ ≤ M*(R/2) := by
    rw [norm_smul, norm_I, one_mul]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := R/2) (f := fun v : ℝ => f ((u:ℂ) + v*I)) (C := M) (by
        intro v h
        rw [Set.uIoc_of_le (by positivity : 0 ≤ R/2)] at h
        rcases hh with rfl|rfl
        · exact he _ _ le_rfl (by linarith) h.1.le h.2 (Or.inl rfl)
        · exact he _ _ (by linarith) le_rfl h.1.le h.2 (Or.inr (Or.inl rfl)))
    rwa [sub_zero, abs_of_pos (by positivity : 0 < R/2)] at hb
  rw [sub_eq_zero, ← eq_sub_iff_add_eq, sub_eq_iff_eq_add] at hd
  change ‖∫ t in R/2..3*R/2, f (t:ℂ)‖ ≤ _
  rw [hd]
  refine (norm_add_le _ _).trans ?_
  have hx' := (norm_sub_le _ _).trans
    (add_le_add (hs (R/2) (.inl rfl)) (hs (3*R/2) (.inr rfl)))
  exact (add_le_add hx' ht).trans_eq (by unfold M; ring)

end RiemannResearch.Analysis.MellinSampleGaussian
