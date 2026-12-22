import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.RH.WeilExplicitFormula
import RiemannResearch.RH.WeilGammaFourierAdapter
import RiemannResearch.RH.WeilExplicitFormula.Poisson.PaperFT
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import RiemannResearch.RH.WeilGammaSymmetry
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.LSeries.Dirichlet
/-!
# Recovery of summatory von Mangoldt jumps from a localized positive band

Source: user-provided modulated test, 22 December 2026. The proof uses the
compact Weil formula with its actual multiplicities and gamma integral.
Six integrations by parts allow the reciprocal-square zero sum to control
the entire omitted spectrum, even without a critical-line hypothesis.
-/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology ContDiff
namespace RiemannResearch.Analysis.LocalizedTwins
open ActualZeroOrdinate CalibratedTwins RiemannResearch.RH.WeilExplicitFormula

/-- The compact Weil test. The half-density cancels the weight on the prime side. -/
def test (φ : ℝ → ℂ) (h freq : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  φ ((u - Real.log n) / h) *
    Complex.exp ((u : ℂ) / 2 - Complex.I * freq * ((u : ℂ) - (Real.log n : ℂ)))

private theorem test_log_gap {a b h : ℝ} (ha : 0 < a) (hab : a + 1 ≤ b)
    (hh : h * (a + 1) < 1) : h < Real.log b - Real.log a := by
  have hp : 0 < a + 1 := by linarith
  have hs := Real.log_le_sub_one_of_pos (div_pos ha hp)
  rw [Real.log_div ha.ne' hp.ne'] at hs
  have hd : a / (a + 1) < 1 - h := (div_lt_iff₀ hp).mpr (by linarith)
  linarith [Real.log_le_log hp hab]

/-- Neither the prime-power predicate nor an interpolation polynomial is needed
for exact localization, including at the two extra upper sites. -/
theorem test_props {φ : ℝ → ℂ} (hf : ContDiff ℝ 2 φ) (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1)
    {M : ℝ} (hb : ∀ u, ‖φ u‖ ≤ M) (h0 : φ 0 = 1) {X n : ℕ} (hx : 16 ≤ X)
    (hl : X < n) (hu : n ≤ 2 * X + 2) (freq : ℝ) :
    let h := 1 / (8 * (X : ℝ))
    let k := test φ h freq n
    ContDiff ℝ 2 k ∧ HasCompactSupport k ∧ 1 ≤ Real.log n - h ∧
      (∀ u, k u ≠ 0 → |u - Real.log n| ≤ h) ∧ (∀ u, ‖k u‖ ≤ M * Real.exp (u / 2)) ∧
      (∑' m : ℕ, ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
        (k (Real.log m) + k (-Real.log m))) = (ArithmeticFunction.vonMangoldt n : ℂ) := by
  intro h k
  have hx' : (16 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X : ℝ) := by linarith
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hx.trans hl.le
  have hn : 0 < (n : ℝ) := by linarith
  have hu' : (n : ℝ) ≤ 2 * X + 2 := by exact_mod_cast hu
  have hh : 0 < h := by unfold h; positivity
  have hsmall : h * ((n : ℝ) + 1) < 1 := by
    unfold h
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have hlo : 1 ≤ Real.log n - h := by
    have h4 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 by norm_num)
    have hm := Real.log_le_log (show (0 : ℝ) < 4 * 4 by norm_num)
      (show (4 : ℝ) * 4 ≤ n by linarith)
    rw [Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num) (show (4 : ℝ) ≠ 0 by norm_num)] at hm
    have ht : h ≤ 1 / 2 := (div_le_iff₀ (show 0 < 8 * (X : ℝ) by positivity)).mpr
      (by linarith)
    linarith
  have hsup (u : ℝ) (hk : k u ≠ 0) : |u - Real.log n| ≤ h := by
    have hφ : φ ((u - Real.log n) / h) ≠ 0 := left_ne_zero_of_mul hk
    have hle := hs _ hφ
    rwa [abs_div, abs_of_pos hh, div_le_iff₀ hh, one_mul] at hle
  refine ⟨?_, ?_, hlo, hsup, ?_, ?_⟩
  · unfold k test
    have hr : ContDiff ℝ 2 (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
    have he : ContDiff ℝ 2 (fun u : ℝ =>
        (u : ℂ) / 2 - Complex.I * freq * ((u : ℂ) - (Real.log n : ℂ))) :=
      (hr.div_const _).sub (contDiff_const.mul (hr.sub contDiff_const))
    exact (hf.comp (by fun_prop : ContDiff ℝ 2 (fun u : ℝ => (u - Real.log n) / h))).mul
      he.cexp
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := Real.log n - h) (b := Real.log n + h))
    intro u hu'
    obtain ⟨hl', hr'⟩ := abs_le.mp (hsup u hu')
    exact ⟨by linarith, by linarith⟩
  · intro u
    unfold k test
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right (hb _) (Real.exp_pos _).le
  · have hneg (m : ℕ) : k (-Real.log m) = 0 := by
      have hm : 0 ≤ Real.log m := by
        by_cases he : m = 0
        · simp [he]
        exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
      by_contra he
      linarith [(abs_le.mp (hsup _ he)).1]
    have hdiag : k (Real.log n) = (Real.sqrt n : ℂ) := by
      unfold k test
      simp only [sub_self, zero_div, h0, mul_zero, sub_zero, one_mul]
      have hc : (Real.log n : ℂ) / 2 = ((Real.log n / 2 : ℝ) : ℂ) := by
        simp [Complex.ofReal_div]
      rw [hc, ← Complex.ofReal_exp, Real.exp_half, Real.exp_log hn]
    rw [tsum_eq_single n]
    · rw [hneg, add_zero, hdiag, ← Complex.ofReal_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn).ne']
    · intro m hmn
      have hoff : k (Real.log m) = 0 := by
        by_cases hm : m = 0
        · simpa [hm] using hneg 0
        have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
        by_contra he
        obtain ⟨hmin, hmax⟩ := abs_le.mp (hsup _ he)
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · have hg : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
          have hs' : h * ((m : ℝ) + 1) < 1 :=
            (mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) + 1 ≤ (n : ℝ) + 1) hh.le).trans_lt
              hsmall
          linarith [test_log_gap hm' hg hs']
        · have hg : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
          linarith [test_log_gap hn hg hsmall]
      rw [hoff, hneg, add_zero, mul_zero]

section Archimedean

open RiemannResearch.RH.SignedWeilCorrelation

/-- For complex tests supported away from the origin on the positive
half-line, reflection gives the spatial formula for the real part. -/
theorem gamma_positive_re {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hc : HasCompactSupport k) (hz : ∀ t : ℝ, t ≤ 0 → k t = 0) :
    (gammaFunctional k).re = -(∫ t : ℝ, weilGammaKernel t * (k t).re) := by
  have hk' : ContDiff ℝ 2 (fun t : ℝ => k (-t)) := hk.comp (by fun_prop)
  have hc' : HasCompactSupport (fun t : ℝ => k (-t)) :=
    hc.comp_homeomorph (Homeomorph.neg ℝ)
  have he := gamma_spatial_of_contDiff_two (hk.add hk') (hc.add hc')
    (show ∀ t : ℝ, (k (-t) + k (-(-t))).re = (k t + k (-t)).re by
      intro t; simp [add_comm])
  change (gammaFunctional (fun t => k t + k (-t))).re = _ at he
  rw [gammaFunctional_add hk hk' hc hc', gammaFunctional_reflect] at he
  simp only [Complex.add_re, neg_zero, hz 0 le_rfl, Complex.zero_re, add_zero,
    mul_zero, sub_zero, zero_sub] at he
  have hhalf : (∫ t, weilGammaKernel t * ((k t).re + (k (-t)).re)
      ∂positiveMeasure) = ∫ t, weilGammaKernel t * (k t).re ∂positiveMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hz (-t) (by linarith [show 0 < t from ht]), Complex.zero_re, add_zero]
  have hall : (∫ t, weilGammaKernel t * (k t).re ∂positiveMeasure) =
      ∫ t, weilGammaKernel t * (k t).re := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))
    intro t ht
    rw [hz t (le_of_not_gt (show ¬0 < t from ht)), Complex.zero_re, mul_zero]
  rw [hhalf, hall] at he
  linarith only [he]

/-- Uniform gamma term for a localized, one-sided, modulated test. -/
theorem gamma_bound {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k)
    {x h : ℝ} (hx : 1 ≤ x - h) (hh : 0 < h) (hs : ∀ u, k u ≠ 0 → |u - x| ≤ h)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ u, ‖k u‖ ≤ M * Real.exp (u / 2)) :
    |((1 / (2 * Real.pi) : ℂ) * (∫ r : ℝ, paperFT k r * (EF.gammaBracket r : ℂ))).re| ≤
      8 * M * h := by
  have hm (t : ℝ) (ht : k t ≠ 0) : t ∈ Set.Icc (x - h) (x + h) := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hs t ht)
    exact ⟨by linarith, by linarith⟩
  have hz (t : ℝ) (ht : t ≤ 0) : k t = 0 := by
    by_contra hn
    linarith [(hm t hn).1]
  have hcut : (∫ t in Set.Icc (x - h) (x + h), weilGammaKernel t * (k t).re) =
      ∫ t, weilGammaKernel t * (k t).re := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have ht0 : k t = 0 := by
      by_contra hn
      exact ht (hm t hn)
    rw [ht0, Complex.zero_re, mul_zero]
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (x - h) (x + h)) :
      ‖weilGammaKernel t * (k t).re‖ ≤ 4 * M := by
    have ht1 : 1 ≤ t := hx.trans ht.1
    have hp : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hn : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hd : 0 < Real.exp t - Real.exp (-t) := by linarith
    have hg : 0 ≤ weilGammaKernel t := div_nonneg (Real.exp_pos _).le hd.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm (k t)).trans (hb t)) hg).trans ?_
    rw [mul_left_comm, mul_comm 4]
    apply mul_le_mul_of_nonneg_left _ hM
    rw [weilGammaKernel, div_mul_eq_mul_div, ← Real.exp_add, add_halves]
    exact (div_le_iff₀ hd).mpr (by linarith)
  change |(gammaFunctional k).re| ≤ _
  rw [gamma_positive_re hk hc hz, abs_neg, ← Real.norm_eq_abs, ← hcut]
  refine (norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Set.Icc (x - h) (x + h)) (f := fun t => weilGammaKernel t * (k t).re)
    isCompact_Icc.measure_lt_top hpoint).trans ?_
  rw [Real.volume_real_Icc_of_le (show x - h ≤ x + h by linarith)]
  linarith

end Archimedean
/-- Scaled Laplace transform in Fourier coordinates. -/
def transform (φ : ℝ → ℂ) (h : ℝ) (s : ℂ) : ℂ :=
  (h : ℂ) * paperFT φ (-Complex.I * h * s)

def width (X : ℕ) : ℝ := 1 / (8 * (X : ℝ))
def height (X : ℕ) : ℝ := (X : ℝ) ^ 2
def kernel (φ : ℝ → ℂ) (X : ℕ) (_ : ℕ) := transform φ (width X)

private theorem two_le_infty : (2 : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top)

theorem sixth {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, |z.im| ≤ 1 → ‖paperFT φ z‖ * ‖z‖ ^ 6 ≤ A := by
  let g := deriv (deriv φ)
  let f := deriv (deriv g)
  have hg : ContDiff ℝ ∞ g := hf.deriv'.deriv'
  have hF : ContDiff ℝ ∞ f := hg.deriv'.deriv'
  have hcs := hasCompactSupport_of_support_subset_abs hs
  have hd {q : ℝ → ℂ} (h : ∀ u, q u ≠ 0 → |u| ≤ 1) :
      ∀ u, deriv (deriv q) u ≠ 0 → |u| ≤ 1 := by
    intro u hu
    have hm : u ∈ tsupport q :=
      tsupport_deriv_subset (support_deriv_subset (Function.mem_support.mpr hu))
    exact abs_le.mpr (tsupport_subset_of_support_subset_abs h hm)
  let K := ∫ u, ‖deriv (deriv f) u‖
  have hk : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  refine ⟨Real.exp 1 * K, by positivity, fun z hz => ?_⟩
  have h := norm_paperFT_mul_sq_le (hF.of_le two_le_infty) (hd (hd hs)) z
  unfold f at h
  rw [paperFT_deriv_deriv (hg.of_le two_le_infty) hcs.deriv.deriv] at h
  unfold g at h
  rw [paperFT_deriv_deriv (hf.of_le two_le_infty) hcs] at h
  simp only [norm_mul, norm_neg, norm_pow, mul_one] at h
  refine le_trans (le_of_eq (by ring : ‖paperFT φ z‖ * ‖z‖ ^ 6 =
    ‖z‖ ^ 2 * (‖z‖ ^ 2 * ‖paperFT φ z‖) * ‖z‖ ^ 2)) (h.trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz) hk

/-- Exact Laplace shift, valid also at the two pole arguments. -/
theorem test_ft (φ : ℝ → ℂ) {h : ℝ} (hh : 0 < h) (freq : ℝ)
    {n : ℕ} (hn : 0 < (n : ℝ)) (s : ℂ) :
    paperFT (test φ h freq n) (gammaOf s) =
      (n : ℂ) ^ s * transform φ h (s - (freq : ℂ) * Complex.I) := by
  let z := -Complex.I * h * (s - (freq : ℂ) * Complex.I)
  let F := fun v : ℝ => φ v * Complex.exp (Complex.I * z * v)
  have hm : (∫ u : ℝ, F ((u - Real.log n) / h)) = (h : ℂ) * paperFT φ z := by
    rw [integral_sub_right_eq_self (fun v : ℝ => F (v / h)) (Real.log n)]
    simp_rw [div_eq_inv_mul]
    rw [Measure.integral_comp_mul_left, inv_inv, abs_of_pos hh, Complex.real_smul]
    try rfl
  change _ = (n : ℂ) ^ s * ((h : ℂ) * paperFT φ z)
  rw [← hm, ← integral_const_mul_C, paperFT_def]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : Complex.log n = (Real.log n : ℂ) := by
    rw [Complex.ofReal_log hn.le, Complex.ofReal_natCast]
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  apply integral_congr_ae
  filter_upwards with u
  unfold test F z gammaOf
  rw [Complex.cpow_def_of_ne_zero hn', hlog, mul_assoc, ← Complex.exp_add,
    mul_left_comm (Complex.exp _) (φ _), ← Complex.exp_add]
  congr 2
  rw [show Complex.I * ((s - 1 / 2) / Complex.I) = s - 1 / 2 by field_simp,
    show Complex.I * (-Complex.I * (h : ℂ) * (s - (freq : ℂ) * Complex.I)) =
      (h : ℂ) * (s - (freq : ℂ) * Complex.I) by
        rw [← mul_assoc, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]
  push_cast
  field_simp
  ring

private theorem polynomial_bound {X d y : ℝ} (hx : 2 ≤ X) (hd : X ^ 2 / 2 ≤ d)
    (hy : d ≤ 8 * X * y) :
    4 * X * (18 * d ^ 2) ≤ 10 ^ 10 * y ^ 6 := by
  have h1 : 1 ≤ d := by nlinarith
  have h2 : 0 < X := by linarith
  have h3 : X ≤ 16 * y := by
    apply le_of_mul_le_mul_left _ h2
    nlinarith
  have h4 : 0 ≤ y := by linarith
  calc
    _ ≤ 4 * X * (18 * (8 * X * y) ^ 2) := by gcongr
    _ = 4608 * X ^ 3 * y ^ 2 := by ring
    _ ≤ 4608 * X ^ 4 * y ^ 2 := by gcongr <;> linarith
    _ ≤ 4608 * (16 * y) ^ 4 * y ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [show 0 ≤ y ^ 6 by positivity]

private theorem offband_bound {φ : ℝ → ℂ} {A : ℝ}
    (ha : ∀ z : ℂ, |z.im| ≤ 1 → ‖paperFT φ z‖ * ‖z‖ ^ 6 ≤ A)
    {X n : ℕ} (hx : 16 ≤ X) (hl : X < n) (hu : n ≤ 2 * X + 2)
    (s : ℂ) (hs : 0 ≤ s.re) (hs1 : s.re ≤ 1)
    (hd : height X / 2 ≤ |s.im - 3 * height X / 2|) :
    ‖(n : ℂ) ^ s * kernel φ X n (s - (3 * (height X : ℂ) / 2) * Complex.I)‖ *
      (1 + Complex.normSq (gammaOf s)) ≤ 10 ^ 10 * A * width X := by
  have hx' : (16 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X : ℝ) := by linarith
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn' : (n : ℝ) ≤ 4 * X := by exact_mod_cast (show n ≤ 4 * X by omega)
  have hh : 0 < width X := by unfold width; positivity
  have hw : width X ≤ 1 := (div_le_iff₀ (by positivity : 0 < 8 * (X : ℝ))).mpr (by linarith)
  let d := |s.im - 3 * height X / 2|
  have h1 : 1 ≤ d := le_trans (by unfold height; nlinarith) hd
  have h2 : |s.im| ≤ 4 * d := by
    have h3 : 0 ≤ height X := sq_nonneg _
    have h4 : height X / 2 ≤ d := hd
    have h5 : |s.im - 3 * height X / 2| ≤ d := le_rfl
    rw [abs_le] at h5 ⊢
    constructor <;> linarith
  have h6 : 1 + Complex.normSq (gammaOf s) ≤ 18 * d ^ 2 := by
    rw [Complex.normSq_apply, WeilEF.gammaOf_re, WeilEF.gammaOf_im]
    have hsq : s.im ^ 2 ≤ (4 * d) ^ 2 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
    nlinarith
  let z := -Complex.I * (width X : ℂ) * (s - (3 * (height X : ℂ) / 2) * Complex.I)
  have hz : |z.im| ≤ 1 := by
    have e : z.im = -(width X * s.re) := by
      simp [z, Complex.mul_im, Complex.mul_re]
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right hh.le hs1).trans hw
  have hy : d ≤ 8 * (X : ℝ) * ‖z‖ := by
    have e : z.re = width X * (s.im - 3 * height X / 2) := by
      simp [z, Complex.mul_im, Complex.mul_re]
    have h := Complex.abs_re_le_norm z
    rw [e, abs_mul, abs_of_pos hh, width, div_mul_eq_mul_div, one_mul,
      div_le_iff₀ (by positivity)] at h
    rwa [mul_comm ‖z‖] at h
  have hp : ‖(n : ℂ) ^ s‖ ≤ 4 * (X : ℝ) := by
    have hn0 : 0 < (n : ℝ) := by linarith
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    exact (Real.rpow_le_rpow_of_exponent_le hn hs1).trans (by simpa using hn')
  have hb : ‖(n : ℂ) ^ s‖ * (1 + Complex.normSq (gammaOf s)) ≤ 10 ^ 10 * ‖z‖^6 :=
    (mul_le_mul hp h6 (add_nonneg zero_le_one (Complex.normSq_nonneg _)) (by positivity)).trans
      (polynomial_bound (by linarith) hd hy)
  change ‖(n : ℂ) ^ s * ((width X : ℂ) * paperFT φ z)‖ * _ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  calc
    _ = ‖(n : ℂ) ^ s‖ * (1 + Complex.normSq (gammaOf s)) *
        (width X * ‖paperFT φ z‖) := by ring
    _ ≤ 10 ^ 10 * ‖z‖^6 * (width X * ‖paperFT φ z‖) := by gcongr
    _ = 10 ^ 10 * (‖paperFT φ z‖ * ‖z‖^6) * width X := by ring
    _ ≤ _ := by gcongr; exact ha z hz

abbrev Z := ↥zetaZeroConfig.carrier

def mass : ℝ := ∑' ρ : Z, (zeroMult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))

/-- Cut out exactly the occurrences in the half-open band. -/
theorem band_error {T C : ℝ} (ht : 0 < T) (hc : 0 ≤ C) {F : ℂ → ℂ}
    (hs : Summable (fun ρ : Z => (zeroMult ρ : ℂ) * F ρ))
    (hb : ∀ ρ : ℂ, IsNontrivialZero ρ → T / 2 ≤ |ρ.im - 3 * T / 2| →
      ‖F ρ‖ * (1 + Complex.normSq (gammaOf ρ)) ≤ C) :
    |(∑ i : Copies (2 * T), if T < copyOrdinate (2 * T) i then -(F i.1.val).re else 0) +
      (∑' ρ : Z, (zeroMult ρ : ℂ) * F ρ).re| ≤ mass * C := by
  classical
  let e : {z // z ∈ cutoff (2 * T)} → Z := fun z => ⟨z, (mem_cutoff.mp z.property).1⟩
  let S := (cutoff (2 * T)).attach.image e
  let g := fun ρ : Z => (zeroMult ρ : ℂ) * F ρ
  let b := fun ρ : Z => if T < ρ.val.im ∧ ρ.val.im ≤ 2 * T then g ρ else 0
  have hout (ρ : Z) (h : ρ ∉ S) : b ρ = 0 := by
    unfold b
    split
    · next hp =>
      exact (h (Finset.mem_image.mpr
        ⟨⟨ρ, mem_cutoff.mpr ⟨ρ.property, ht.trans hp.1, hp.2⟩⟩,
          Finset.mem_attach _ _, rfl⟩)).elim
    · rfl
  have hbs : Summable b := summable_of_ne_finset_zero (s := S) hout
  have he : (∑ i : Copies (2 * T), if T < copyOrdinate (2 * T) i then -(F i.1.val).re else 0)
      = -(∑' ρ : Z, b ρ).re := by
    have hinj : Set.InjOn e ↑(cutoff (2 * T)).attach :=
      fun a _ c _ h => Subtype.ext (congrArg (fun z : Z => z.val) h)
    rw [tsum_eq_sum hout, Finset.sum_image hinj, Complex.re_sum, ← Finset.sum_neg_distrib]
    simp only [Copies, Fintype.sum_sigma, copyOrdinate]
    apply Finset.sum_congr rfl
    intro z _
    have hz := (mem_cutoff.mp z.property).2.2
    by_cases hm : T < z.val.im <;> simp [b, e, g, hz, hm]
  rw [he, neg_add_eq_sub, ← Complex.sub_re, ← hs.tsum_sub hbs]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hw := reciprocal_square_zero_sum_summable.mul_right C
  unfold mass
  rw [← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm (hs.sub hbs).norm).trans
    ((hs.sub hbs).norm.tsum_le_tsum ?_ hw)
  intro ρ
  change ‖g ρ - b ρ‖ ≤ _ / _ * C
  have hpos : 0 < 1 + Complex.normSq (gammaOf ρ) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg _)
  by_cases hm : T < ρ.val.im ∧ ρ.val.im ≤ 2 * T
  · simp only [b, if_pos hm, sub_self, norm_zero]
    positivity
  have hd : T / 2 ≤ |ρ.val.im - 3 * T / 2| := by
    by_contra! h
    have ht' := abs_lt.mp h
    exact hm ⟨by linarith, by linarith⟩
  simp only [b, if_neg hm, sub_zero, g, norm_mul, Complex.norm_natCast]
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb ρ ρ.property hd) (by positivity)

private theorem gamma_zero : gammaOf 0 = Complex.I / 2 := by
  apply Complex.ext <;> norm_num [WeilEF.gammaOf_re, WeilEF.gammaOf_im]

private theorem gamma_one : gammaOf 1 = -Complex.I / 2 := by
  apply Complex.ext <;> norm_num [WeilEF.gammaOf_re, WeilEF.gammaOf_im]

open RiemannResearch.RH.SignedWeilCorrelation in
theorem unnormalized {φ : ℝ → ℂ} (hf : ContDiff ℝ 2 φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ u, ‖φ u‖ ≤ M) (h0 : φ 0 = 1)
    {A : ℝ} (ha : 0 ≤ A)
    (hA : ∀ z : ℂ, |z.im| ≤ 1 → ‖paperFT φ z‖ * ‖z‖ ^ 6 ≤ A)
    {X n : ℕ} (hx : 16 ≤ X) (hl : X < n) (hu : n ≤ 2 * X + 2) :
    |(∑ i : Copies (2 * height X), wave (height X) (kernel φ X) n i) -
      ArithmeticFunction.vonMangoldt n| ≤ ((mass + 2) * (10 ^ 10 * A) + 8 * M) * width X := by
  have hx' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < width X := by unfold width; positivity
  have ht : 0 < height X := by unfold height; positivity
  let freq := 3 * height X / 2
  let k := test φ (width X) freq n
  let F := fun s : ℂ => paperFT k (gammaOf s)
  let C := 10 ^ 10 * A * width X
  have hft (s : ℂ) : F s = (n : ℂ) ^ s * kernel φ X n
      (s - (3 * (height X : ℂ) / 2) * Complex.I) := by
    unfold F k
    rw [test_ft φ hh freq hn]
    unfold freq kernel
    push_cast <;> rfl
  have hoff (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1)
      (hd : height X / 2 ≤ |s.im - 3 * height X / 2|) :
      ‖F s‖ * (1 + Complex.normSq (gammaOf s)) ≤ C := by
    rw [hft]
    exact offband_bound hA hx hl hu s hs0 hs1 hd
  have hp (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) (hi : s.im = 0) : |(F s).re| ≤ C := by
    have hd : height X / 2 ≤ |s.im - 3 * height X / 2| := by
      rw [hi, zero_sub, abs_neg, abs_of_pos (by positivity)]
      linarith
    exact (Complex.abs_re_le_norm _).trans ((le_mul_of_one_le_right (norm_nonneg _)
      (le_add_of_nonneg_right (Complex.normSq_nonneg _))).trans (hoff s hs0 hs1 hd))
  obtain ⟨hk, hc, hxk, hsk, hbk, hprime⟩ := test_props hf hs hb h0 hx hl hu freq
  have hg : |(gammaFunctional k).re| ≤ 8 * M * width X := gamma_bound hk hc hxk hh hsk hM hbk
  obtain ⟨hsum, hweil⟩ := compact_explicit_formula k hk hc
  have ho := band_error ht (show 0 ≤ C by unfold C; positivity) (F := F) hsum
    (fun s hz hd => hoff s hz.2.1.le hz.2.2.le hd)
  have heq : (∑' ρ : Z, (zeroMult ρ : ℂ) * F ρ) =
      F 0 + F 1 - (ArithmeticFunction.vonMangoldt n : ℂ) + gammaFunctional k := by
    unfold F
    rw [gamma_zero, gamma_one]
    unfold k width at hweil
    rw [hprime] at hweil
    exact hweil
  rw [heq, Complex.add_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re] at ho
  have hw : (∑ i : Copies (2 * height X), wave (height X) (kernel φ X) n i) =
      ∑ i : Copies (2 * height X), if height X < copyOrdinate (2 * height X) i
        then -(F i.1.val).re else 0 := by
    simp_rw [hft]
    rfl
  rw [hw]
  have hp0 := hp 0 (by simp) (by simp) (by simp)
  have hp1 := hp 1 (by simp) (by simp) (by simp)
  obtain ⟨ho1, ho2⟩ := abs_le.mp ho
  obtain ⟨hp01, hp02⟩ := abs_le.mp hp0
  obtain ⟨hp11, hp12⟩ := abs_le.mp hp1
  obtain ⟨hg1, hg2⟩ := abs_le.mp hg
  unfold C at ho1 ho2 hp01 hp02 hp11 hp12
  rw [abs_le]
  constructor <;> linarith only [ho1, ho2, hp01, hp02, hp11, hp12, hg1, hg2]

open RiemannResearch.RH.ChebyshevMidpoint in
/-- Uniform, including all prime powers, before the sieve is applied. -/
theorem all_jumps {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X < n → n ≤ 2 * X + 2 →
      |reading (height X) (kernel φ X) n -
        (psiNat n - psiNat (n - 1)) / Real.log n| ≤ 1 / (8 * (X : ℝ)) := by
  obtain ⟨A, ha, hA⟩ := sixth hf hs
  obtain ⟨u, hb⟩ := hf.continuous.norm.exists_forall_ge_of_hasCompactSupport
    (hasCompactSupport_of_support_subset_abs hs).norm
  let M := ‖φ u‖
  have hM : 0 ≤ M := norm_nonneg _
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16,
    hl.eventually (eventually_ge_atTop ((mass + 2) * (10 ^ 10 * A) + 8 * M))] with X hx hc
  intro n hn hu
  have hx0 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hn0 : (X : ℝ) < n := by exact_mod_cast hn
  have hp := Real.log_pos (hx0.trans hn0)
  rw [reading, CalibratedMultiplicity.psi_jump, ← sub_div, abs_div, abs_of_pos hp,
    div_le_iff₀ hp, mul_comm (1 / (8 * (X : ℝ)))]
  have htwo : ContDiff ℝ 2 φ := hf.of_le two_le_infty
  exact (unnormalized htwo hs hM hb h0 ha hA hx hn hu).trans
    (mul_le_mul_of_nonneg_right (hc.trans (Real.log_le_log (by linarith) hn0.le))
      (by unfold width; positivity))

theorem jump {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    JumpEstimate height (kernel φ) := by
  filter_upwards [all_jumps hf hs h0] with X hx
  exact fun n hl hu _ => hx n hl hu

open PrimePareto in
theorem joint (rh : RiemannHypothesis) {b : ℝ} (hb : b ≠ 0)
    {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ) (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1)
    (h0 : φ 0 = 1) :
    ((∀ y : ℝ, ∃ n : ℕ, PrimeMultiplicity.row n 1 y < 2) ∧
      ∃ᶠ X in atTop, ∃ r : ℕ, 1 / 2 + variation (sites X) (height X) (kernel φ X) * (1 / 2) ^ r <
        mixed (sites X) (height X) (kernel φ X) (fun d => 1 - phaseLoss b (height X) d ^ r)) ↔
      (∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) ∧ Twins := by
  apply joint_iff rh (jump hf hs h0) _ hb
  filter_upwards [eventually_ge_atTop 1] with X hx
  have h : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  unfold height
  positivity


end RiemannResearch.Analysis.LocalizedTwins
