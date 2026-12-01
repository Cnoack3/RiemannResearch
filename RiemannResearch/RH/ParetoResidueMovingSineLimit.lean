import RiemannResearch.RH.ParetoResidueMovingHeightBand
import RiemannResearch.RH.ParetoResidueSineLimit
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Sine determinants at a moving physical height

Source: Section 6 of `Infinite_DPP_and_Sine_Limits_20261109.md`. At height
H = M+1 use period H² and unfold by log H/(2π). These kernels belong to the
complete nonzero residue partition. The bounds are uniform over the indicated
centers and compact offset windows, including coincident arguments.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.Pareto.ResidueMellin
open SpectralObstruction
open MellinFrequency (criticalPoint)

def squarePeriodKernel (M : ℕ) (c x y : ℝ) : ℂ :=
  let l := Real.log ((M : ℝ) + 1)
  classFrequencyKernel (M + M*(M+1))
    (c + 2*Real.pi * x/l) (c + 2*Real.pi*y/l) / (l : ℂ)

private def bandPhase (x : ℝ) : ℂ :=
  Complex.exp (-((2*Real.pi * x : ℝ) : ℂ)*Complex.I)

/-- The phase-adjusted sine kernel on the unfolded scale of `squarePeriodKernel`. -/
def squarePeriodSineKernel (x y : ℝ) : ℂ :=
  bandPhase (x-y) * logPhaseKernel (2*Real.pi*(x-y))

private theorem bandPhase_sub (x y : ℝ) :
    bandPhase (x-y) = bandPhase x * bandPhase (-y) := by
  unfold bandPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_squarePeriodSineKernel_le (x y : ℝ) : ‖squarePeriodSineKernel x y‖ ≤ 1 := by
  have hp : ‖bandPhase (x-y)‖ = 1 := by simp [bandPhase, Complex.norm_exp]
  rw [squarePeriodSineKernel, norm_mul, hp, one_mul, norm_logPhaseKernel]
  exact Real.abs_sinc_le_one _

/-- Uniform numerator in the finite-height square-period kernel estimate. -/
def squarePeriodErrorConstant : ℝ :=
  2*(1 + criticalTailMass) ^ 2 + 8 + 13 + 2*(1 + 3*reciprocalSquareMass)

private theorem logHeight_atTop :
    Tendsto (fun M : ℕ => Real.log ((M : ℝ) + 1)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun n : ℕ =>
    show (n:ℝ) ≤ n+1 by linarith) tendsto_natCast_atTop_atTop)

/-- At every height `H = M+1` with `M ≥ 2`, the same error bound holds on the
closed window `2πR ≤ log H`. Source: user-provided growing-window argument. -/
theorem squarePeriodKernel_growingWindow_bound {M : ℕ} {c R x y : ℝ}
    (hM : 2 ≤ M) (hc₁ : (M : ℝ) + 1 ≤ c) (hc₂ : c ≤ 2 * ((M : ℝ) + 1))
    (hR : 2 * Real.pi * R ≤ Real.log ((M : ℝ) + 1))
    (hx : |x| ≤ R) (hy : |y| ≤ R) :
    ‖squarePeriodKernel M c x y - squarePeriodSineKernel x y‖ ≤
      squarePeriodErrorConstant / Real.log ((M : ℝ) + 1) := by
  let l := Real.log ((M : ℝ) + 1)
  let t := c+2*Real.pi * x/l
  let u := c+2*Real.pi*y/l
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hl : 0 < l := Real.log_pos (by linarith)
  have hm0 : (0 : ℝ) < M := by linarith
  have hoff (v : ℝ) (hv : |v| ≤ R) : |2*Real.pi*v/l| ≤ 1 := by
    rw [abs_div, abs_of_pos hl, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    apply (div_le_one hl).mpr
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
      hR
  have a := abs_le.mp (hoff x hx)
  have b := abs_le.mp (hoff y hy)
  have ht : (M:ℝ) ≤ t ∧ t ≤ 4*M := by dsimp [t]; constructor <;> linarith
  have hu : (M:ℝ) ≤ u ∧ u ≤ 4*M := by dsimp [u]; constructor <;> linarith
  have hd : |t-u| ≤ 2 := by dsimp [t,u]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hn (v : ℝ) : v ≤ ‖criticalPoint v‖ := by
    calc v ≤ |v| := le_abs_self _
         _ = |(criticalPoint v).im| := by simp [criticalPoint]
         _ ≤ _ := Complex.abs_im_le_norm _
  have hp (v : ℝ) (hv : (M:ℝ) ≤ v ∧ v ≤ 4*M) :
      ‖criticalPoint v + 1‖ ≤ 2+4*M := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have hv0 : 0 ≤ v := hm0.le.trans hv.1
    simp [criticalPoint, abs_of_nonneg hv0]
    linarith [hv.2]
  have hd' : ‖((t-u:ℝ):ℂ)*Complex.I+1‖ ≤ 3 := by
    have h := norm_add_le (((t-u:ℝ):ℂ)*Complex.I) 1
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_one] at h
    linarith only [h, hd]
  have hprod := mul_le_mul (ht.1.trans (hn t)) (hu.1.trans (hn u))
    hm0.le (norm_nonneg _)
  have hfrac : 8*(M:ℝ) ^ 2 / (‖criticalPoint t‖*‖criticalPoint u‖) ≤ 8 := by
    have ht' := hm0.trans_le (ht.1.trans (hn t))
    have hu' := hm0.trans_le (hu.1.trans (hn u))
    apply (div_le_iff₀ (mul_pos ht' hu')).mpr
    nlinarith only [hprod]
  have hmid : (1+‖criticalPoint t+1‖+‖criticalPoint u+1‖)/(M:ℝ) ≤ 13 := by
    apply (div_le_iff₀ hm0).mpr
    linarith [hp t ht,hp u hu]
  have hmass : 0 ≤ reciprocalSquareMass := by
    unfold reciprocalSquareMass
    positivity
  have hg : (t-u)*l = 2*Real.pi*(x-y) := by
    dsimp [t,u]; field_simp [hl.ne']; ring
  have h := classFrequencyKernel_squarePeriod_sine_le t u M (by omega)
  dsimp only at h
  change ‖classFrequencyKernel _ t u - (l:ℂ) *
    (Complex.exp (-(((t-u)*l:ℝ):ℂ)*Complex.I)*logPhaseKernel ((t-u)*l))‖ ≤ _ at h
  rw [hg] at h
  have hb : ‖classFrequencyKernel (M+M*(M+1)) t u - (l:ℂ)*squarePeriodSineKernel x y‖ ≤
      2*(1+criticalTailMass) ^ 2+8+13+2*(1+3*reciprocalSquareMass) := by
    exact h.trans (by nlinarith only [hfrac,hmid,mul_le_mul_of_nonneg_left hd' hmass])
  change ‖classFrequencyKernel _ t u / (l:ℂ) - squarePeriodSineKernel x y‖ ≤
    squarePeriodErrorConstant/l
  rw [show classFrequencyKernel (M+M*(M+1)) t u / (l:ℂ) - squarePeriodSineKernel x y =
    (classFrequencyKernel (M+M*(M+1)) t u - (l:ℂ)*squarePeriodSineKernel x y)/(l:ℂ) by
    field_simp [Complex.ofReal_ne_zero.mpr hl.ne']]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
  apply div_le_div_of_nonneg_right _ hl.le
  exact hb

/-- A single constant works on every fixed offset window; its size only
affects the height at which the bound starts. -/
private theorem squarePeriodKernel_error (R : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ c x y : ℝ, (M : ℝ) + 1 ≤ c → c ≤ 2 * ((M : ℝ) + 1) →
      |x| ≤ R → |y| ≤ R →
      ‖squarePeriodKernel M c x y - squarePeriodSineKernel x y‖ ≤
        squarePeriodErrorConstant / Real.log ((M : ℝ) + 1) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    logHeight_atTop.eventually_ge_atTop (2 * Real.pi * R)] with M hM hR c x y hc₁ hc₂ hx hy
  exact squarePeriodKernel_growingWindow_bound hM hc₁ hc₂ hR hx hy

theorem squarePeriodErrorConstant_pos : 0 < squarePeriodErrorConstant := by
  have hmass : 0 ≤ reciprocalSquareMass := by unfold reciprocalSquareMass; positivity
  dsimp [squarePeriodErrorConstant]
  positivity

theorem squarePeriodSineKernel_eq (x y : ℝ) :
    squarePeriodSineKernel x y = Complex.exp (((-3 * Real.pi * (x-y) : ℝ) : ℂ) * Complex.I) *
      (Real.sinc (Real.pi * (x-y)) : ℂ) := by
  unfold squarePeriodSineKernel bandPhase logPhaseKernel
  rw [← mul_assoc, ← Complex.exp_add, show 2 * Real.pi * (x-y) / 2 = Real.pi * (x-y) by ring]
  congr 2
  push_cast
  ring

/-- The uniform physical-scale kernel estimate, including its phase and its
logarithmic rate. The same positive constant works on every bounded window. -/
theorem squarePeriodKernel_uniform_sine_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, ∀ᶠ M : ℕ in atTop, ∀ c x y : ℝ,
      (M : ℝ) + 1 ≤ c → c ≤ 2 * ((M : ℝ) + 1) → |x| ≤ R → |y| ≤ R →
      ‖squarePeriodKernel M c x y -
        Complex.exp (((-3 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I) *
          (Real.sinc (Real.pi * (x - y)) : ℂ)‖ ≤ C / Real.log ((M : ℝ) + 1) := by
  refine ⟨squarePeriodErrorConstant, squarePeriodErrorConstant_pos, ?_⟩
  intro R
  filter_upwards [squarePeriodKernel_error R] with M h c x y hc₁ hc₂ hx hy
  rw [← squarePeriodSineKernel_eq]
  exact h c x y hc₁ hc₂ hx hy

private theorem kernel_tendsto (c : ℕ → ℝ)
    (hc : ∀ᶠ M : ℕ in atTop, (M : ℝ) + 1 ≤ c M ∧ c M ≤ 2 * ((M : ℝ) + 1)) (x y : ℝ) :
    Tendsto (fun M => squarePeriodKernel M (c M) x y) atTop (𝓝 (squarePeriodSineKernel x y)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  have hz : Tendsto (fun M : ℕ => squarePeriodErrorConstant / Real.log ((M : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logHeight_atTop
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [hc, squarePeriodKernel_error (max |x| |y|)] with M hc he
  exact he (c M) x y hc.1 hc.2 (le_max_left ..) (le_max_right ..)

/-- The diagonal phase conjugation cancels at every determinant order. -/
theorem squarePeriodSineKernel_det_eq_sine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) :
    Matrix.det (fun i j => squarePeriodSineKernel (x i) (x j)) =
      Matrix.det (fun i j => (Real.sinc (Real.pi*(x i-x j)) : ℂ)) := by
  let A : Matrix ι ι ℂ := fun i j => logPhaseKernel (2*Real.pi*(x i-x j))
  let G : Matrix ι ι ℂ := fun i j => squarePeriodSineKernel (x i) (x j)
  have he : G = Matrix.of (fun i j => bandPhase (x i) *
      (Matrix.of (fun p q => bandPhase (-x q) * A p q)) i j) := by
    funext i j
    simp [G, squarePeriodSineKernel, bandPhase_sub, A, mul_assoc, Matrix.of_apply]
  have hd : G.det = A.det := by
    rw [he, Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc, ← Finset.prod_mul_distrib]
    have hinv (z : ℝ) : bandPhase z * bandPhase (-z) = 1 := by
      rw [← bandPhase_sub, sub_self]; simp [bandPhase]
    simp [hinv]
  exact hd.trans (logPhaseKernel_scaled_det_eq_sine x)

/-- At integer height H=M+1 and period H², every fixed-order determinant
converges along any sequence of centers in [H,2H]. -/
theorem squarePeriod_det_movingCenter_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℕ → ℝ) (hc : ∀ᶠ M : ℕ in atTop, (M : ℝ) + 1 ≤ c M ∧ c M ≤ 2 * ((M : ℝ) + 1))
    (x : ι → ℝ) :
    Tendsto (fun M => Matrix.det (fun i j => squarePeriodKernel M (c M) (x i) (x j)))
      atTop (𝓝 (Matrix.det (fun i j => (Real.sinc (Real.pi*(x i-x j)) : ℂ)))) := by
  let G : Matrix ι ι ℂ := fun i j => squarePeriodSineKernel (x i) (x j)
  have hm : Tendsto (fun M i j => squarePeriodKernel M (c M) (x i) (x j)) atTop (𝓝 G) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      kernel_tendsto c hc (x i) (x j)
  have ht := (continuous_id.matrix_det.tendsto G).comp hm
  change Tendsto _ _ (𝓝 (Matrix.det (fun i j => squarePeriodSineKernel (x i) (x j)))) at ht
  exact (squarePeriodSineKernel_det_eq_sine x) ▸ ht

/-- The real part of the actual two-by-two model determinant at offsets 0,x. -/
def squarePeriodPair (M : ℕ) (c x : ℝ) : ℝ :=
  let K := squarePeriodKernel M c
  (K 0 0 * K x x - K 0 x * K x 0).re

/-- The determinant of the limiting two-point matrix is real, including at zero. -/
theorem squarePeriodSineKernel_pair (x : ℝ) :
    squarePeriodSineKernel 0 0 * squarePeriodSineKernel x x -
        squarePeriodSineKernel 0 x * squarePeriodSineKernel x 0 =
      ((1 - Real.sinc (Real.pi * x)^2 : ℝ) : ℂ) := by
  let pts : Fin 2 → ℝ := ![0,x]
  let D (K : ℝ → ℝ → ℂ) := Matrix.det (fun i j : Fin 2 => K (pts i) (pts j))
  have hd (K : ℝ → ℝ → ℂ) : D K = K 0 0 * K x x - K 0 x * K x 0 := by
    exact Matrix.det_fin_two (Matrix.of fun i j : Fin 2 => K (pts i) (pts j))
  let S := fun a b : ℝ => (Real.sinc (Real.pi*(a-b)) : ℂ)
  have h : D squarePeriodSineKernel = D S := squarePeriodSineKernel_det_eq_sine pts
  rw [hd, hd] at h
  simpa [S, pow_two] using h

theorem squarePeriod_pair_movingCenter_tendsto (c : ℕ → ℝ)
    (hc : ∀ᶠ M : ℕ in atTop, (M : ℝ) + 1 ≤ c M ∧ c M ≤ 2 * ((M : ℝ) + 1)) (x : ℝ) :
    Tendsto (fun M => squarePeriodPair M (c M) x) atTop
      (𝓝 (1 - Real.sinc (Real.pi * x) ^ 2)) := by
  let pts : Fin 2 → ℝ := ![0,x]
  let D (K : ℝ → ℝ → ℂ) := Matrix.det (fun i j : Fin 2 => K (pts i) (pts j))
  have hd (K : ℝ → ℝ → ℂ) : D K = K 0 0 * K x x - K 0 x * K x 0 := by
    exact Matrix.det_fin_two (Matrix.of fun i j : Fin 2 => K (pts i) (pts j))
  let S := fun a b : ℝ => (Real.sinc (Real.pi*(a-b)) : ℂ)
  have hs : D S = ((1 - Real.sinc (Real.pi * x) ^ 2 : ℝ) : ℂ) := by
    rw [hd]
    simp [S, pow_two]
  have h := squarePeriod_det_movingCenter_tendsto c hc pts
  change Tendsto (fun M => D (squarePeriodKernel M (c M))) atTop (𝓝 (D S)) at h
  rw [hs] at h
  simp_rw [hd] at h
  exact (Complex.continuous_re.tendsto _).comp h

private theorem measurable_classFeature (N : ℕ) (r : Fin N) :
    Measurable (classFrequencyFeature N r) := by
  unfold classFrequencyFeature classMellin
  apply Measurable.div
  · apply Measurable.tsum
    intro k
    unfold RiemannResearch.Analysis.Cesaro.mellinFirst MellinFrequency.criticalPoint
    apply Continuous.measurable
    fun_prop (disch := positivity)
  · unfold MellinFrequency.criticalPoint
    fun_prop

theorem measurable_squarePeriodPair (M : ℕ) (c : ℝ) :
    Measurable (squarePeriodPair M c) := by
  have hk (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun x => squarePeriodKernel M c (f x) (g x)) := by
    unfold squarePeriodKernel classFrequencyKernel
    apply Measurable.div _ measurable_const
    apply Finset.measurable_fun_sum
    intro i _
    apply Measurable.mul
    · apply (measurable_classFeature _ i).comp
      fun_prop
    · apply (continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp
      apply (measurable_classFeature _ i).comp
      fun_prop
  exact Complex.continuous_re.measurable.comp
    (((hk _ _ measurable_const measurable_const).mul (hk _ _ measurable_id measurable_id)).sub
      ((hk _ _ measurable_const measurable_id).mul (hk _ _ measurable_id measurable_const)))

private theorem eventually_pair_bounded (c : ℕ → ℝ)
    (hc : ∀ᶠ M : ℕ in atTop, (M : ℝ) + 1 ≤ c M ∧ c M ≤ 2 * ((M : ℝ) + 1))
    {q : ℝ} (hq : 0 ≤ q) :
    ∀ᶠ M : ℕ in atTop, ∀ x : ℝ, |x| ≤ q → ‖squarePeriodPair M (c M) x‖ ≤ 8 := by
  have hsmall : Tendsto (fun M : ℕ => squarePeriodErrorConstant / Real.log ((M : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logHeight_atTop
  filter_upwards [hc, squarePeriodKernel_error q, hsmall.eventually_lt_const zero_lt_one]
    with M hC he hsmall x hxq
  have h0 : |(0 : ℝ)| ≤ q := by simpa using hq
  let K := squarePeriodKernel M (c M)
  have hK (a b : ℝ) (ha : |a| ≤ q) (hb : |b| ≤ q) : ‖K a b‖ ≤ 2 := by
    have h := he (c M) a b hC.1 hC.2 ha hb
    have hsum := norm_add_le (K a b - squarePeriodSineKernel a b) (squarePeriodSineKernel a b)
    rw [sub_add_cancel] at hsum
    change ‖K a b - squarePeriodSineKernel a b‖ ≤ _ at h
    linarith [norm_squarePeriodSineKernel_le a b]
  change ‖(K 0 0 * K x x - K 0 x * K x 0).re‖ ≤ 8
  rw [Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  nlinarith only [mul_le_mul (hK 0 0 h0 h0) (hK x x hxq hxq) (norm_nonneg _) (by norm_num),
    mul_le_mul (hK 0 x h0 hxq) (hK x 0 hxq h0) (norm_nonneg _) (by norm_num)]

/-- The full two-point model determinant integrates to the sine-pair mass,
with a freely moving center in the physical height band. -/
theorem squarePeriod_pair_integral_tendsto (c : ℕ → ℝ)
    (hc : ∀ᶠ M : ℕ in atTop, (M : ℝ) + 1 ≤ c M ∧ c M ≤ 2 * ((M : ℝ) + 1))
    {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun M => ∫ x in (0 : ℝ)..q, squarePeriodPair M (c M) x) atTop
      (𝓝 (∫ x in (0 : ℝ)..q, 1 - Real.sinc (Real.pi * x) ^ 2)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (8:ℝ))
  · exact Eventually.of_forall fun M => (measurable_squarePeriodPair M (c M)).aestronglyMeasurable
  · filter_upwards [eventually_pair_bounded c hc hq] with M hb
    apply Eventually.of_forall
    intro x hx
    rw [Set.uIoc_of_le hq] at hx
    exact hb x (by simpa only [abs_of_pos hx.1] using hx.2)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun x _ => squarePeriod_pair_movingCenter_tendsto c hc x

/-- Signed compact-window tests of the entire two-point model density,
including tests that are nonzero at the origin. -/
theorem squarePeriod_pair_test_tendsto (c : ℕ → ℝ)
    (hc : ∀ᶠ M : ℕ in atTop, (M : ℝ) + 1 ≤ c M ∧ c M ≤ 2 * ((M : ℝ) + 1))
    {g : ℝ → ℝ} (hg : MeasureTheory.Integrable g)
    {R : ℝ} (hR : 0 ≤ R) (hz : ∀ x, R < |x| → g x = 0) :
    Tendsto (fun M => ∫ x, g x * squarePeriodPair M (c M) x) atTop
      (𝓝 (∫ x, g x * (1 - Real.sinc (Real.pi * x) ^ 2))) := by
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ * 8)
  · exact Eventually.of_forall fun M => hg.aestronglyMeasurable.mul
      (measurable_squarePeriodPair M (c M)).aestronglyMeasurable
  · filter_upwards [eventually_pair_bounded c hc hR] with M hb
    apply Eventually.of_forall
    intro x
    by_cases hx : |x| ≤ R
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)
    · simp [hz x (lt_of_not_ge hx)]
  · exact hg.norm.mul_const 8
  · exact Eventually.of_forall fun x =>
      (squarePeriod_pair_movingCenter_tendsto c hc x).const_mul (g x)

open MeasureTheory

private theorem twoByTwo_entry_error (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (hAB : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    ‖A.det - B.det‖ ≤ 4 * ε + 2 * ε ^ 2 := by
  have hA (i j : Fin 2) : ‖A i j‖ ≤ 1 + ε := calc
    _ = ‖(A i j - B i j) + B i j‖ := by rw [sub_add_cancel]
    _ ≤ ‖A i j - B i j‖ + ‖B i j‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [hAB i j, hB i j]
  have hp (i j k m : Fin 2) : ‖A i j * A k m - B i j * B k m‖ ≤
      (1 + ε) * ε + ε := by
    rw [show A i j * A k m - B i j * B k m =
      A i j * (A k m - B k m) + (A i j - B i j) * B k m by ring]
    calc
      _ ≤ ‖A i j * (A k m - B k m)‖ + ‖(A i j - B i j) * B k m‖ := norm_add_le _ _
      _ = ‖A i j‖ * ‖A k m - B k m‖ + ‖A i j - B i j‖ * ‖B k m‖ := by rw [norm_mul, norm_mul]
      _ ≤ (1 + ε) * ε + ε * 1 := add_le_add
        (mul_le_mul (hA i j) (hAB k m) (norm_nonneg _) (by linarith))
        (mul_le_mul (hAB i j) (hB k m) (norm_nonneg _) hε)
      _ = _ := by ring
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  rw [show (A 0 0 * A 1 1 - A 0 1 * A 1 0) - (B 0 0 * B 1 1 - B 0 1 * B 1 0) =
    (A 0 0 * A 1 1 - B 0 0 * B 1 1) - (A 0 1 * A 1 0 - B 0 1 * B 1 0) by ring]
  exact (norm_sub_le _ _).trans (by linarith only [hp 0 0 1 1, hp 0 1 1 0])

/-- Error in the full, unnormalized two-point density. -/
def squarePeriodPairError (M : ℕ) : ℝ :=
  let ε := squarePeriodErrorConstant / Real.log ((M : ℝ) + 1)
  4 * ε + 2 * ε ^ 2

/-- A one-log bound independent of the width, for all heights with log H at least one. -/
theorem squarePeriodPairError_le_inv_log {M : ℕ} (hl : 1 ≤ Real.log ((M : ℝ) + 1)) :
    squarePeriodPairError M ≤ (4 + 2 * squarePeriodErrorConstant) * squarePeriodErrorConstant /
      Real.log ((M : ℝ) + 1) := by
  let ε := squarePeriodErrorConstant / Real.log ((M : ℝ) + 1)
  have hε : 0 ≤ ε := div_nonneg squarePeriodErrorConstant_pos.le (by linarith)
  have hεC : ε ≤ squarePeriodErrorConstant := by
    exact div_le_self squarePeriodErrorConstant_pos.le hl
  calc
    squarePeriodPairError M = 4 * ε + 2 * ε ^ 2 := rfl
    _ ≤ (4 + 2 * squarePeriodErrorConstant) * ε := by
      nlinarith only [mul_le_mul_of_nonneg_right hεC hε]
    _ = _ := by dsimp [ε]; ring

/-- A simultaneous estimate on all offsets in the admissible closed window. -/
theorem squarePeriod_pair_growingWindow_bound {M : ℕ} {c q x : ℝ}
    (hM : 2 ≤ M) (hc₁ : (M : ℝ) + 1 ≤ c) (hc₂ : c ≤ 2 * ((M : ℝ) + 1))
    (hwin : 2 * Real.pi * q ≤ Real.log ((M : ℝ) + 1)) (hx : |x| ≤ q) :
    |squarePeriodPair M c x - (1 - Real.sinc (Real.pi * x) ^ 2)| ≤ squarePeriodPairError M := by
  let pts : Fin 2 → ℝ := ![0, x]
  let A : Matrix (Fin 2) (Fin 2) ℂ := fun i j => squarePeriodKernel M c (pts i) (pts j)
  let B : Matrix (Fin 2) (Fin 2) ℂ := fun i j => squarePeriodSineKernel (pts i) (pts j)
  have hpts (i : Fin 2) : |pts i| ≤ q := by
    fin_cases i
    · simpa [pts] using (abs_nonneg x).trans hx
    · simpa [pts] using hx
  have hlog : 0 ≤ Real.log ((M : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hdet := twoByTwo_entry_error A B
    (squarePeriodErrorConstant / Real.log ((M : ℝ) + 1))
    (div_nonneg squarePeriodErrorConstant_pos.le hlog)
    (fun i j => norm_squarePeriodSineKernel_le (pts i) (pts j))
    (fun i j => squarePeriodKernel_growingWindow_bound hM hc₁ hc₂ hwin (hpts i) (hpts j))
  have hB : B.det = ((1 - Real.sinc (Real.pi * x) ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    exact squarePeriodSineKernel_pair x
  rw [hB, Matrix.det_fin_two] at hdet
  exact (Complex.abs_re_le_norm _).trans hdet

/-- The absolute integral also controls every bounded measurable test on this interval. -/
theorem squarePeriod_pair_L1_growingWindow_bound {M : ℕ} {c q : ℝ}
    (hM : 2 ≤ M) (hc₁ : (M : ℝ) + 1 ≤ c) (hc₂ : c ≤ 2 * ((M : ℝ) + 1))
    (hq : 0 ≤ q) (hwin : 2 * Real.pi * q ≤ Real.log ((M : ℝ) + 1)) :
    (∫ x in (0 : ℝ)..q, |squarePeriodPair M c x - (1 - Real.sinc (Real.pi * x) ^ 2)|) ≤
      q * squarePeriodPairError M := by
  let f := fun x => squarePeriodPair M c x - (1 - Real.sinc (Real.pi * x) ^ 2)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := q) (f := fun x => |f x|) (C := squarePeriodPairError M) (by
      intro x hx
      rw [Set.uIoc_of_le hq] at hx
      simpa [f, Real.norm_eq_abs] using squarePeriod_pair_growingWindow_bound hM hc₁ hc₂ hwin
        (x := x) (by simpa only [abs_of_pos hx.1] using hx.2))
  simpa [f, Real.norm_eq_abs, abs_of_nonneg hq, mul_comm] using
    (le_abs_self _).trans h

private theorem sinePair_continuous : Continuous (fun x : ℝ => 1 - Real.sinc (Real.pi * x) ^ 2) :=
  continuous_const.sub ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)

/-- The difference of the two separate masses, with their common moving cutoff. -/
theorem squarePeriod_pair_integral_growingWindow_bound {M : ℕ} {c q : ℝ}
    (hM : 2 ≤ M) (hc₁ : (M : ℝ) + 1 ≤ c) (hc₂ : c ≤ 2 * ((M : ℝ) + 1))
    (hq : 0 ≤ q) (hwin : 2 * Real.pi * q ≤ Real.log ((M : ℝ) + 1)) :
    |(∫ x in (0 : ℝ)..q, squarePeriodPair M c x) -
      (∫ x in (0 : ℝ)..q, 1 - Real.sinc (Real.pi * x) ^ 2)| ≤ q * squarePeriodPairError M := by
  let f := squarePeriodPair M c
  let s := fun x : ℝ => 1 - Real.sinc (Real.pi * x) ^ 2
  have hs : IntervalIntegrable s volume 0 q := sinePair_continuous.intervalIntegrable ..
  have hd : IntervalIntegrable (fun x => f x - s x) volume 0 q := by
    apply (intervalIntegrable_const (c := squarePeriodPairError M)).mono_fun'
      (((measurable_squarePeriodPair M c).sub sinePair_continuous.measurable).aestronglyMeasurable)
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    apply Eventually.of_forall
    intro x hx
    rw [Set.uIoc_of_le hq] at hx
    exact squarePeriod_pair_growingWindow_bound hM hc₁ hc₂ hwin
      (x := x) (by simpa only [abs_of_pos hx.1] using hx.2)
  have hf : IntervalIntegrable f volume 0 q := by
    simpa only [sub_add_cancel] using hd.add hs
  rw [← intervalIntegral.integral_sub hf hs]
  calc
    _ ≤ ∫ x in (0 : ℝ)..q, |f x - s x| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm
          (μ := volume) (f := fun x => f x - s x) hq)
    _ ≤ _ := squarePeriod_pair_L1_growingWindow_bound hM hc₁ hc₂ hq hwin

/-- The error per unit length stays uniformly bounded even at the closed logarithmic endpoint. -/
theorem squarePeriod_pair_average_growingWindow_bound {M : ℕ} {c q : ℝ}
    (hM : 2 ≤ M) (hc₁ : (M : ℝ) + 1 ≤ c) (hc₂ : c ≤ 2 * ((M : ℝ) + 1))
    (hq : 0 < q) (hwin : 2 * Real.pi * q ≤ Real.log ((M : ℝ) + 1)) :
    |((∫ x in (0 : ℝ)..q, squarePeriodPair M c x) -
      (∫ x in (0 : ℝ)..q, 1 - Real.sinc (Real.pi * x) ^ 2)) / q| ≤ squarePeriodPairError M := by
  rw [abs_div, abs_of_pos hq, div_le_iff₀ hq, mul_comm (squarePeriodPairError M) q]
  exact squarePeriod_pair_integral_growingWindow_bound hM hc₁ hc₂ hq.le hwin

/-- Per-unit-window errors go to zero for varying model ranks, centers and positive
widths up to the closed physical-length-one endpoint. -/
theorem squarePeriod_pair_average_growingWindow_tendsto {ι : Type*} {l : Filter ι}
    (m : ι → ℕ) (hm : Tendsto m l atTop) (c q : ι → ℝ)
    (hc : ∀ᶠ t in l, (m t : ℝ) + 1 ≤ c t ∧ c t ≤ 2 * ((m t : ℝ) + 1))
    (hq : ∀ᶠ t in l, 0 < q t)
    (hw : ∀ᶠ t in l, 2 * Real.pi * q t ≤ Real.log ((m t : ℝ) + 1)) :
    Tendsto (fun t => ((∫ x in (0 : ℝ)..q t, squarePeriodPair (m t) (c t) x) -
      (∫ x in (0 : ℝ)..q t, 1 - Real.sinc (Real.pi * x)^2)) / q t) l (𝓝 0) := by
  have hlog : Tendsto (fun t => Real.log ((m t : ℝ) + 1)) l atTop := logHeight_atTop.comp hm
  have he : Tendsto (fun t =>
      ((4 + 2 * squarePeriodErrorConstant) * squarePeriodErrorConstant) /
        Real.log ((m t : ℝ) + 1)) l (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero_norm' _ he
  filter_upwards [hm.eventually_ge_atTop 2, hc, hq, hw,
    hlog.eventually_ge_atTop 1] with t ht hc' hq' hw' hl'
  exact (squarePeriod_pair_average_growingWindow_bound ht hc'.1 hc'.2 hq' hw').trans
    (squarePeriodPairError_le_inv_log hl')

end RiemannResearch.RH.Pareto.ResidueMellin
