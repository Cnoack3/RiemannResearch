import RiemannResearch.RH.BurnolNymanHardyRange
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Localized boundary evaluations of the projected Nyman target

For a smooth compactly supported test, apply Fourier inversion after damping
at real part 1/L. The projected Mellin transform is bounded on the whole right
half-plane, so dominated convergence needs only the continuation at the chosen
boundary point. This proves the boundary-test step of
`RiemannResearch/NYMAN_OPTIMAL_TRIAL_COST.md`.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology FourierTransform SchwartzMap
namespace RiemannResearch.RH.Burnol.Volterra.NymanRange
open ContinuousNyman

private abbrev projectedInput := closedSpace.starProjection unitVector

/-- Unnormalized physical boundary pairing on the positive logarithmic axis. -/
def windowPair (x : HalfLine) (γ L : ℝ) (w : ℝ → ℂ) : ℂ :=
  ∫ t, Complex.exp (-(γ * Complex.I * t)) * x t * w (t / L) ∂halfLineMeasure


theorem windowPair_integrable (x : HalfLine) (γ : ℝ) {L : ℝ} (hL : L ≠ 0)
    {w : ℝ → ℂ} (hc : Continuous w) (hs : HasCompactSupport w) :
    Integrable (fun t : ℝ => Complex.exp (-(γ * Complex.I * t)) * x t * w (t/L)) halfLineMeasure := by
  let f := fun t : ℝ => Complex.exp (-(γ * Complex.I * t)) * w (t/L)
  have h : HasCompactSupport (fun t : ℝ => w (t/L)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hs.comp_smul (inv_ne_zero hL)
  have hf : MemLp f 2 halfLineMeasure := Continuous.memLp_of_hasCompactSupport
    (by dsimp [f]; fun_prop) h.mul_left
  exact (hf.integrable_mul (Lp.memLp x)).congr (.of_forall fun t => by dsimp [f]; ring)

theorem windowPair_const_mul (x : HalfLine) (γ L : ℝ) (a : ℂ) (w : ℝ → ℂ) :
    windowPair x γ L (fun t => a * w t) = a * windowPair x γ L w := by
  unfold windowPair
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun t => by ring)

theorem windowPair_sub (x y : HalfLine) (γ : ℝ) {L : ℝ} (hL : L ≠ 0)
    {w : ℝ → ℂ} (hc : Continuous w) (hs : HasCompactSupport w) :
    windowPair (x-y) γ L w = windowPair x γ L w - windowPair y γ L w := by
  unfold windowPair
  rw [← integral_sub (windowPair_integrable x γ hL hc hs) (windowPair_integrable y γ hL hc hs)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub x y] with t ht
  rw [ht]
  dsimp
  ring

private def sample (γ L y : ℝ) : ℂ :=
  (1 / L : ℝ) + (γ + 2 * Real.pi * y / L : ℝ) * Complex.I

private theorem sample_re (γ L y : ℝ) : (sample γ L y).re = 1/L := by
  simp [sample]

private theorem packet_identity (x : HalfLine) (γ : ℝ) {L : ℝ} (hL : 0 < L)
    (k : 𝓢(ℝ, ℂ)) :
    windowPair x γ L (fun u => (Real.exp (-u) : ℂ) * (𝓕 k) u) =
      ∫ y, k y * laplaceTransform x (sample γ L y) := by
  let f := fun t : ℝ => Complex.exp (-(((1/L : ℝ) : ℂ) * t)) * x t
  have hf : Integrable f halfLineMeasure :=
    laplaceTransform_integrable x _ (by simpa using one_div_pos.mpr hL)
  let F := fun (t y : ℝ) => k y * (Complex.exp (-(sample γ L y * t)) * x t)
  have hn (t y : ℝ) : ‖F t y‖ = ‖f t‖ * ‖k y‖ := by
    simp only [F, f, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, sample_re]
    ring
  have hme : Measurable (Function.uncurry F) := by
    dsimp [F, Function.uncurry, sample]
    fun_prop
  have hi : Integrable (Function.uncurry F) (halfLineMeasure.prod volume) := by
    apply (hf.norm.mul_prod k.integrable.norm).mono' hme.aestronglyMeasurable
    exact .of_forall fun p => (hn p.1 p.2).le
  have he (t y : ℝ) :
      (Complex.exp (-(γ * Complex.I * t)) * x t) *
          ((Real.exp (-(t / L)) : ℂ) *
            (Complex.exp (((-2 * Real.pi * y * (t/L) : ℝ) : ℂ) * Complex.I) * k y)) =
        F t y := by
    unfold F sample
    rw [Complex.ofReal_exp]
    push_cast
    rw [show ∀ a b c d e : ℂ, (a*b)*(c*(d*e)) = e*((a*c*d)*b) by intros; ring,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 3 <;> ring
  unfold windowPair
  calc
    _ = ∫ t, ∫ y, F t y ∂volume ∂halfLineMeasure := by
      apply integral_congr_ae
      exact .of_forall fun t => by
        change _ * ((Real.exp (-(t/L)) : ℂ) * (𝓕 (k : ℝ → ℂ)) (t/L)) = ∫ y, F t y
        rw [Real.fourier_real_eq_integral_exp_smul (k : ℝ → ℂ) (t/L),
          ← integral_const_mul, ← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun y => he t y
    _ = ∫ y, ∫ t, F t y ∂halfLineMeasure ∂volume := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun y => by simp only [F, laplaceTransform, integral_const_mul]

private theorem projection_mellin_bound {s : ℂ} (hs : 1/2 < s.re) :
    ‖intervalMellin projectedInput s‖ ≤ 2 * product := by
  have hr := Complex.abs_re_le_norm s
  have hnorm : 1/2 < ‖s‖ := hs.trans_le ((le_abs_self s.re).trans hr)
  rw [burnol_projection_mellin hs, norm_div, norm_mul, blaschke_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos product_pos, div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (blaschke_norm_le_one hs) product_pos.le,
    mul_le_mul_of_nonneg_left hnorm.le product_pos.le]

/-- Every compactly supported smooth window reads the same boundary value,
scaled by its value at zero. The value is common to all windows and schedules. -/
theorem projected_boundary_tests (ρ : ℂ) (hr : ρ.re = 1/2) :
    ∃ b : ℂ, ‖b‖ = product / ‖ρ‖ ∧
      ∀ (w : ℝ → ℂ), ContDiff ℝ (↑(⊤ : ℕ∞)) w → HasCompactSupport w →
      ∀ (L : ℕ → ℝ), Tendsto L atTop atTop →
      Tendsto (fun n => windowPair (logImage projectedInput) ρ.im (L n) w)
        atTop (𝓝 (w 0 * b)) := by
  obtain ⟨H, hH, hnorm, hagree⟩ := blaschke_boundary_continuation ρ hr
  have hρ : ρ ≠ 0 := by rintro rfl; norm_num at hr
  let b : ℂ := (product : ℂ) * H ρ / ρ
  refine ⟨b, by simp [b, norm_div, norm_mul, hnorm, abs_of_pos product_pos], ?_⟩
  intro w hw hc L hL
  let W : ℝ → ℂ := fun t => (Real.exp t : ℂ) * w t
  have hcW : HasCompactSupport W := hc.mul_left
  have hwW : ContDiff ℝ (↑(⊤ : ℕ∞)) W := by
    exact (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).mul hw
  let k : 𝓢(ℝ, ℂ) := 𝓕⁻ (hcW.toSchwartzMap hwW)
  have hk (u : ℝ) : (𝓕 k) u = W u := by simp [k]
  have hwk (u : ℝ) : (Real.exp (-u) : ℂ) * (𝓕 k) u = w u := by
    rw [hk, show W u = (Real.exp u : ℂ) * w u from rfl, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hpos := hL.eventually_gt_atTop (0 : ℝ)
  have hinv : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hL
  let S := fun n y => sample ρ.im (L n) y + 1 / 2
  have hright (n) (hn : 0 < L n) (y : ℝ) : 1/2 < (S n y).re := by
    simp only [S, Complex.add_re, sample_re]
    norm_num <;> linarith [one_div_pos.mpr hn]
  have hlim (y : ℝ) : Tendsto (fun n => S n y) atTop (𝓝 ρ) := by
    let g := fun r : ℝ => (r : ℂ) + ((ρ.im + 2 * Real.pi * y * r : ℝ) : ℂ) * Complex.I + 1/2
    have cg : Continuous g := by dsimp [g]; fun_prop
    have h0 : g 0 = ρ := by
      apply Complex.ext <;> norm_num [g, hr]
    have ht := cg.continuousAt.tendsto.comp hinv
    rw [h0] at ht
    apply ht.congr'
    exact .of_forall fun n => by simp [g, S, sample, div_eq_mul_inv]
  let F := fun n (y : ℝ) => k y * intervalMellin projectedInput (S n y)
  have hi : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) := by
    filter_upwards [hpos] with n hn
    apply Continuous.aestronglyMeasurable
    apply k.continuous.mul
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (intervalMellin_analytic (hright n hn y) _).continuousAt.comp (by dsimp [S,sample]; fun_prop)
  have hb : ∀ᶠ n in atTop, ∀ᵐ y, ‖F n y‖ ≤ (2 * product) * ‖k y‖ := by
    filter_upwards [hpos] with n hn
    exact .of_forall fun y => by
      change ‖k y * intervalMellin projectedInput (S n y)‖ ≤ _
      rw [norm_mul, mul_comm (2 * product)]
      exact mul_le_mul_of_nonneg_left (projection_mellin_bound (hright n hn y)) (norm_nonneg _)
  have hp : ∀ᵐ y : ℝ, Tendsto (fun n => F n y) atTop (𝓝 (k y * b)) := by
    refine .of_forall fun y => ?_
    have hv := ((tendsto_const_nhds (x := (product : ℂ))).mul
      (hH.continuousAt.tendsto.comp (hlim y))).div (hlim y) hρ
    apply (hv.const_mul (k y)).congr'
    filter_upwards [hpos, (hlim y).eventually hagree] with n hn ha
    change k y * ((product : ℂ) * H (S n y) / S n y) =
      k y * intervalMellin projectedInput (S n y)
    rw [burnol_projection_mellin (hright n hn y), ha (hright n hn y), blaschke_one]
  have ht := tendsto_integral_filter_of_dominated_convergence (fun y => (2 * product) * ‖k y‖)
    hi hb (k.integrable.norm.const_mul _) hp
  have h0 : (∫ y, k y) = w 0 := by
    have h := hk 0
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul] at h
    simpa [W] using h
  rw [integral_mul_const, h0] at ht
  apply ht.congr'
  filter_upwards [hpos] with n hn
  rw [← funext hwk, packet_identity _ _ hn k]
  simp [F, S, logImage_laplace]

end RiemannResearch.RH.Burnol.Volterra.NymanRange
