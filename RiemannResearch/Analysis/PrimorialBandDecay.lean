import RiemannResearch.Analysis.LocalizedTwins
import RiemannResearch.Analysis.PrimorialAdjacent
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimorialParseval
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinPrimorialResidual
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.RH.WeilExplicitFormula
import RiemannResearch.RH.WeilGammaFourierAdapter
import RiemannResearch.RH.SignedWeilCorrelation
import RiemannResearch.RH.WeilGammaSymmetry
import RiemannResearch.RH.WeilExplicitFormula.Poisson.PaperFT
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Lean.Elab.Tactic.Omega

/-!
# Vanishing error for adjacent projections

Source: Write Up Theorems Recommended, proposals “A fixed cutoff for the
modulus-three jump” and “False positives at the logarithmic endpoint”.
We keep one power of X in the sixth-order estimate of LocalizedTwins.
The gamma integral is combined exactly with the pole at zero. The remaining
kernel has an extra exponentially decaying factor on the support.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology ContDiff
namespace RiemannResearch.Analysis.LocalizedTwins
open ActualZeroOrdinate CalibratedTwins RiemannResearch.RH.WeilExplicitFormula
open RiemannResearch.RH.SignedWeilCorrelation

private theorem gamma_zero' : gammaOf 0 = Complex.I / 2 := by
  apply Complex.ext <;> norm_num [WeilEF.gammaOf_re, WeilEF.gammaOf_im]

private theorem gamma_one' : gammaOf 1 = -Complex.I / 2 := by
  apply Complex.ext <;> norm_num [WeilEF.gammaOf_re, WeilEF.gammaOf_im]

private theorem gamma_denom {t : ℝ} (ht : 1 ≤ t) :
    0 < Real.exp t - Real.exp (-t) ∧ Real.exp t ≤ 2 * (Real.exp t - Real.exp (-t)) := by
  have hp : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hn : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  constructor <;> linarith

private theorem pole_kernel {t : ℝ} (ht : 1 ≤ t) :
    |Real.exp (-(t / 2)) - weilGammaKernel t| * Real.exp (t / 2) ≤
      2 / Real.exp t := by
  obtain ⟨hd, he⟩ := gamma_denom ht
  rw [← abs_of_pos (Real.exp_pos (t/2)), ← abs_mul, sub_mul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, weilGammaKernel,
    div_mul_eq_mul_div, ← Real.exp_add, add_halves]
  rw [show 1 - Real.exp t / (Real.exp t - Real.exp (-t)) =
      -(Real.exp (-t) / (Real.exp t - Real.exp (-t))) by field_simp; ring,
    abs_neg, abs_of_pos (div_pos (Real.exp_pos _) hd),
    div_le_div_iff₀ hd (Real.exp_pos t), ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith [Real.add_one_le_exp t]

/-- Cancellation of the pole at zero against the leading gamma kernel. -/
theorem pole_gamma_bound {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k)
    {x h : ℝ} (hx : 1 ≤ x - h) (hh : 0 < h) (hs : ∀ u, k u ≠ 0 → |u - x| ≤ h)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ u, ‖k u‖ ≤ M * Real.exp (u / 2))
    {Y : ℝ} (hy : 0 < Y) (hsmall : h ≤ 1) (hex : Y ≤ Real.exp x) :
    |(paperFT k (gammaOf 0)).re + (gammaFunctional k).re| ≤
      4 * Real.exp 1 * M * h / Y := by
  let I := Set.Icc (x-h) (x+h)
  have hm (t : ℝ) (ht : k t ≠ 0) : t ∈ I := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hs t ht)
    exact ⟨by linarith, by linarith⟩
  have hz (t : ℝ) (ht : t ≤ 0) : k t = 0 := by
    by_contra hn
    linarith [(hm t hn).1]
  have hcut (f : ℝ → ℝ) : (∫ t in I, f t * (k t).re) = ∫ t, f t * (k t).re := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have ht0 : k t = 0 := by
      by_contra hn
      exact ht (hm t hn)
    rw [ht0, Complex.zero_re, mul_zero]
  have hp : (paperFT k (gammaOf 0)).re = ∫ t : ℝ, Real.exp (-(t/2)) * (k t).re := by
    let f := fun t : ℝ => k t * Complex.exp (Complex.I * gammaOf 0 * t)
    have hi : Integrable f := by
      unfold f
      exact (hk.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right
    have he : (∫ t, (f t).re) = (∫ t, f t).re := integral_re hi
    change (∫ t, f t).re = _
    rw [← he]
    apply integral_congr_ae
    filter_upwards with t
    unfold f
    have harg : Complex.I * gammaOf 0 * (t : ℂ) = ((-(t / 2) : ℝ) : ℂ) := by
      rw [gamma_zero', ← mul_div_assoc, Complex.I_mul_I]
      push_cast
      ring
    rw [harg, ← Complex.ofReal_exp, Complex.mul_re]
    rw [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-(t/2)) * (k t).re) I :=
    ((show Continuous (fun t : ℝ => Real.exp (-(t/2))) by fun_prop).mul
      (Complex.continuous_re.comp hk.continuous)).integrableOn_Icc
  have hg : IntegrableOn (fun t : ℝ => weilGammaKernel t * (k t).re) I := by
    have hg' : ContinuousOn weilGammaKernel I := by
      unfold weilGammaKernel
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · exact fun t ht => (gamma_denom (hx.trans ht.1)).1.ne'
    exact (hg'.mul (Complex.continuous_re.comp hk.continuous).continuousOn).integrableOn_Icc
  have hpoint (t : ℝ) (ht : t ∈ I) :
      ‖Real.exp (-(t/2)) * (k t).re - weilGammaKernel t * (k t).re‖ ≤
        2 * Real.exp 1 * M / Y := by
    have ht1 : 1 ≤ t := hx.trans ht.1
    have hxy : Y ≤ Real.exp t * Real.exp 1 := by
      rw [← Real.exp_add]
      exact hex.trans (Real.exp_le_exp.mpr (by linarith [ht.1]))
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm (k t)).trans (hb t))
      (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (pole_kernel ht1) hM).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (Real.exp_pos t) hy]
    nlinarith only [mul_le_mul_of_nonneg_left hxy hM]
  rw [hp, gamma_positive_re hk hc hz, ← hcut (fun t => Real.exp (-(t/2))),
    ← hcut weilGammaKernel, ← sub_eq_add_neg, ← integral_sub hi hg, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := I) (f := fun t => Real.exp (-(t/2)) * (k t).re - weilGammaKernel t * (k t).re)
    isCompact_Icc.measure_lt_top hpoint).trans ?_
  unfold I
  rw [Real.volume_real_Icc_of_le (show x - h ≤ x + h by linarith)]
  exact le_of_eq (by ring)

private theorem polynomial_gain {X d y : ℝ} (hx : 2 ≤ X) (hd : X ^ 2 / 2 ≤ d)
    (hy : d ≤ 8 * X * y) :
    4 * X * (18 * d ^ 2) * X ≤ 10 ^ 10 * y ^ 6 := by
  have h1 : 1 ≤ d := by nlinarith
  have h2 : 0 < X := by linarith
  have h3 : X ≤ 16 * y := by
    apply le_of_mul_le_mul_left _ h2
    nlinarith
  have h4 : 0 ≤ y := by linarith
  calc
    _ ≤ 4 * X * (18 * (8 * X * y) ^ 2) * X := by gcongr
    _ = 4608 * X ^ 4 * y ^ 2 := by ring
    _ ≤ 4608 * (16 * y) ^ 4 * y ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [show 0 ≤ y ^ 6 by positivity]

private theorem offband_gain {φ : ℝ → ℂ} {A : ℝ}
    (ha : ∀ z : ℂ, |z.im| ≤ 1 → ‖paperFT φ z‖ * ‖z‖ ^ 6 ≤ A)
    {X n : ℕ} (hx : 16 ≤ X) (hl : X < n) (hu : n ≤ 2 * X + 2)
    (s : ℂ) (hs : 0 ≤ s.re) (hs1 : s.re ≤ 1)
    (hd : height X / 2 ≤ |s.im - 3 * height X / 2|) :
    ‖(n : ℂ) ^ s * kernel φ X n (s - (3 * (height X : ℂ) / 2) * Complex.I)‖ *
      (1 + Complex.normSq (gammaOf s)) ≤ 10 ^ 10 * A * width X / X := by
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
  have hb : ‖(n : ℂ) ^ s‖ * (1 + Complex.normSq (gammaOf s)) * X ≤ 10 ^ 10 * ‖z‖^6 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hp h6
      (add_nonneg zero_le_one (Complex.normSq_nonneg _)) (by positivity)) hx0.le).trans
      (polynomial_gain (by linarith) hd hy)
  change ‖(n : ℂ) ^ s * ((width X : ℂ) * paperFT φ z)‖ * _ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, le_div_iff₀ hx0]
  calc
    _ = ‖(n : ℂ) ^ s‖ * (1 + Complex.normSq (gammaOf s)) * X *
        (width X * ‖paperFT φ z‖) := by ring
    _ ≤ 10 ^ 10 * ‖z‖^6 * (width X * ‖paperFT φ z‖) := by gcongr
    _ = 10 ^ 10 * (‖paperFT φ z‖ * ‖z‖^6) * width X := by ring
    _ ≤ _ := by gcongr; exact ha z hz

theorem unnormalized_quadratic {φ : ℝ → ℂ} (hf : ContDiff ℝ 2 φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ u, ‖φ u‖ ≤ M) (h0 : φ 0 = 1)
    {A : ℝ} (ha : 0 ≤ A)
    (hA : ∀ z : ℂ, |z.im| ≤ 1 → ‖paperFT φ z‖ * ‖z‖ ^ 6 ≤ A)
    {X n : ℕ} (hx : 16 ≤ X) (hl : X < n) (hu : n ≤ 2 * X + 2) :
    |(∑ i : Copies (2 * height X), wave (height X) (kernel φ X) n i) -
      ArithmeticFunction.vonMangoldt n| ≤
        ((mass + 1) * (10 ^ 10 * A) + 4 * Real.exp 1 * M) * width X / X := by
  have hx' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < width X := by unfold width; positivity
  have ht : 0 < height X := by unfold height; positivity
  let freq := 3 * height X / 2
  let k := test φ (width X) freq n
  let F := fun s : ℂ => paperFT k (gammaOf s)
  let C := 10 ^ 10 * A * width X / X
  have hft (s : ℂ) : F s = (n : ℂ) ^ s * kernel φ X n
      (s - (3 * (height X : ℂ) / 2) * Complex.I) := by
    unfold F k
    rw [test_ft φ hh freq hn]
    unfold freq kernel
    push_cast
    rfl
  have hoff (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1)
      (hd : height X / 2 ≤ |s.im - 3 * height X / 2|) :
      ‖F s‖ * (1 + Complex.normSq (gammaOf s)) ≤ C := by
    rw [hft]
    exact offband_gain hA hx hl hu s hs0 hs1 hd
  have hp (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) (hi : s.im = 0) : |(F s).re| ≤ C := by
    have hd : height X / 2 ≤ |s.im - 3 * height X / 2| := by
      rw [hi, zero_sub, abs_neg, abs_of_pos (by positivity)]
      linarith
    exact (Complex.abs_re_le_norm _).trans ((le_mul_of_one_le_right (norm_nonneg _)
      (le_add_of_nonneg_right (Complex.normSq_nonneg _))).trans (hoff s hs0 hs1 hd))
  obtain ⟨hk, hc, hxk, hsk, hbk, hprime⟩ := test_props hf hs hb h0 hx hl hu freq
  have hsmall : width X ≤ 1 := by
    have : 16 ≤ (X : ℝ) := by exact_mod_cast hx
    exact (div_le_iff₀ (by positivity : 0 < 8 * (X : ℝ))).2 (by linarith)
  have hg : |(F 0).re + (gammaFunctional k).re| ≤ 4 * Real.exp 1 * M * width X / X :=
    pole_gamma_bound hk hc hxk hh hsk hM hbk hx' hsmall
      (by rw [Real.exp_log hn]; exact_mod_cast hl.le)
  obtain ⟨hsum, hweil⟩ := compact_explicit_formula k hk hc
  have ho := band_error ht (show 0 ≤ C by unfold C; positivity) (F := F) hsum
    (fun s hz hd => hoff s hz.2.1.le hz.2.2.le hd)
  have heq : (∑' ρ : Z, (zeroMult ρ : ℂ) * F ρ) =
      F 0 + F 1 - (ArithmeticFunction.vonMangoldt n : ℂ) + gammaFunctional k := by
    unfold F
    rw [gamma_zero', gamma_one']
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
  have hp1 := hp 1 (by simp) (by simp) (by simp)
  obtain ⟨ho1, ho2⟩ := abs_le.mp ho
  obtain ⟨hp11, hp12⟩ := abs_le.mp hp1
  obtain ⟨hg1, hg2⟩ := abs_le.mp hg
  rw [show ((mass + 1) * (10 ^ 10 * A) + 4 * Real.exp 1 * M) * width X / X =
    mass * C + C + 4 * Real.exp 1 * M * width X / X by unfold C; ring, abs_le]
  constructor <;> linarith only [ho1, ho2, hp11, hp12, hg1, hg2]

end RiemannResearch.Analysis.LocalizedTwins

namespace RiemannResearch.Analysis.PrimorialProjection
open TwinPowerTransfer TwinPrimorialResidual LogarithmicPrimePairs ActualZeroOrdinate

theorem smooth_row_quadratic {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ, 16 ≤ Y →
      RowError Y (smoothRow Y φ) (C / Y / Y) := by
  obtain ⟨A, ha, hA⟩ := LocalizedTwins.sixth hf hs
  have hc : HasCompactSupport φ := by
    apply (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).of_isClosed_subset (isClosed_tsupport φ)
    exact closure_minimal (show Function.support φ ⊆ Set.Icc (-1) 1 from
      fun x hx => abs_le.mp (hs x hx)) isClosed_Icc
  obtain ⟨u, hb⟩ := hf.continuous.norm.exists_forall_ge_of_hasCompactSupport hc.norm
  let B := (LocalizedTwins.mass + 1) * (10 ^ 10 * A) + 4 * Real.exp 1 * ‖φ u‖
  refine ⟨|B| / 8, by positivity, ?_⟩
  intro Y hY n hn hu
  have h₂ : (2 : ℕ∞ω) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top)
  have h := LocalizedTwins.unnormalized_quadratic (hf.of_le h₂) hs
    (norm_nonneg (φ u)) hb h0 ha hA hY hn hu
  unfold smoothRow
  rw [show ∀ a b : ℝ, 1 - a - (1 - b) = -(a - b) from fun a b => by ring, abs_neg]
  refine h.trans ?_
  change B * (1 / (8 * (Y : ℝ))) / Y ≤ |B| / 8 / Y / Y
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity :
    0 ≤ 1 / (8 * (Y : ℝ)))).trans (le_of_eq (by ring))

theorem band_quadratic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ, 16 ≤ Y → RowError Y (band Y) (C / Y / Y) := by
  apply smooth_row_quadratic (φ := fun t => (bump t : ℂ))
  · exact Complex.ofRealCLM.contDiff.comp bump.contDiff
  · intro u hu
    by_contra! h
    have hz := bump.zero_of_le_dist (x := u) (by
      rw [Real.dist_eq, sub_zero]
      exact h.le)
    exact hu (by simp [hz])
  · have h := bump.one_of_mem_closedBall (x := 0)
      (Metric.mem_closedBall_self bump.rIn_pos.le)
    simp [h]

namespace Adjacent

theorem deviation_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y m : ℕ) [NeZero m], 16 ≤ Y → |deviation Y m| ≤ K / Y := by
  obtain ⟨C,hc,hb⟩ := band_quadratic
  refine ⟨2 * C * (48 + C), by positivity, ?_⟩
  intro Y m inst hy
  have hy' : (16:ℝ) ≤ Y := by exact_mod_cast hy
  have hy0 : (0:ℝ) < Y := by linarith
  have hr := corrected_error Y m (by positivity : 0 ≤ C / (Y:ℝ) / Y) (hb Y hy)
  have he : deviation Y m = Y * (corrected Y m (band Y) - W Y) := by
    unfold deviation observed corrected W leakage projected
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos hy0]
  refine (mul_le_mul_of_nonneg_left hr hy0.le).trans ?_
  have h0 : ∑ n ∈ block Y, left n ≤ 24 * (Y:ℝ) := row_mass Y (by omega) (h := 0) (by decide)
  have h2 : ∑ n ∈ block Y, right n ≤ 24 * (Y:ℝ) := row_mass Y (by omega) (h := 2) le_rfl
  have hm : (∑ n ∈ block Y, left n) + (∑ n ∈ block Y, right n) + Y * (C/Y/Y) ≤
      Y * (48 + C) := by
    rw [show (Y:ℝ) * (C/Y/Y) = C/Y by field_simp]
    nlinarith only [h0,h2,hc,hy',div_le_self hc (by linarith : 1 ≤ (Y:ℝ))]
  unfold rowCost
  calc
    _ ≤ (Y:ℝ) * (2 * (C/Y/Y * (Y * (48 + C)) / Y)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hy0.le)
          (by norm_num)) hy0.le
    _ = _ := by field_simp

/-- The unnormalized error vanishes, even for varying moduli. -/
theorem deviation_tendsto_schedule (Q : ℕ → ℕ) [∀ X, NeZero (Q X)] :
    Tendsto (fun X => deviation X (Q X)) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := deviation_bound
  have hz : Tendsto (fun X : ℕ => K / (X:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hn := hz.neg
  rw [neg_zero] at hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hn hz
  · filter_upwards [eventually_ge_atTop 16] with X hX
    exact (abs_le.mp (hK X (Q X) hX)).1
  · filter_upwards [eventually_ge_atTop 16] with X hX
    exact (abs_le.mp (hK X (Q X) hX)).2

theorem deviation_tendsto (q : ℕ) [NeZero q] :
    Tendsto (fun X => deviation X q) atTop (𝓝 0) :=
  deviation_tendsto_schedule (fun _ => q)

#print axioms deviation_tendsto

end Adjacent
end RiemannResearch.Analysis.PrimorialProjection
