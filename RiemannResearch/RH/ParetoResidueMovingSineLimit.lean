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

private def bandLimit (x y : ℝ) : ℂ :=
  bandPhase (x-y) * logPhaseKernel (2*Real.pi*(x-y))

private theorem bandPhase_sub (x y : ℝ) :
    bandPhase (x-y) = bandPhase x * bandPhase (-y) := by
  unfold bandPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem norm_bandLimit_le (x y : ℝ) : ‖bandLimit x y‖ ≤ 1 := by
  have hp : ‖bandPhase (x-y)‖ = 1 := by simp [bandPhase, Complex.norm_exp]
  rw [bandLimit, norm_mul, hp, one_mul, norm_logPhaseKernel]
  exact Real.abs_sinc_le_one _

private def bandBound : ℝ :=
  2*(1 + criticalTailMass) ^ 2 + 8 + 13 + 2*(1 + 3*reciprocalSquareMass)

private theorem logHeight_atTop :
    Tendsto (fun M : ℕ => Real.log ((M : ℝ) + 1)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun n : ℕ =>
    show (n:ℝ) ≤ n+1 by linarith) tendsto_natCast_atTop_atTop)

/-- A single constant works on every fixed offset window; its size only
affects the height at which the bound starts. -/
private theorem squarePeriodKernel_error (R : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ c x y : ℝ, (M : ℝ) + 1 ≤ c → c ≤ 2 * ((M : ℝ) + 1) →
      |x| ≤ R → |y| ≤ R →
      ‖squarePeriodKernel M c x y - bandLimit x y‖ ≤
        bandBound / Real.log ((M : ℝ) + 1) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    logHeight_atTop.eventually_gt_atTop (max 1 (2*Real.pi*R))] with M hM hlog
  intro c x y hc₁ hc₂ hx hy
  let l := Real.log ((M : ℝ) + 1)
  let t := c+2*Real.pi * x/l
  let u := c+2*Real.pi*y/l
  have hl : 0 < l := lt_trans (by positivity : (0 : ℝ)<1)
    ((le_max_left _ _).trans_lt hlog)
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0 : ℝ) < M := by linarith
  have hoff (v : ℝ) (hv : |v| ≤ R) : |2*Real.pi*v/l| ≤ 1 := by
    rw [abs_div, abs_of_pos hl, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    apply (div_le_one hl).mpr
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
      ((le_max_right _ _).trans hlog.le)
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
  have hb : ‖classFrequencyKernel (M+M*(M+1)) t u - (l:ℂ)*bandLimit x y‖ ≤
      2*(1+criticalTailMass) ^ 2+8+13+2*(1+3*reciprocalSquareMass) := by
    exact h.trans (by nlinarith only [hfrac,hmid,mul_le_mul_of_nonneg_left hd' hmass])
  change ‖classFrequencyKernel _ t u / (l:ℂ) - bandLimit x y‖ ≤ bandBound/l
  rw [show classFrequencyKernel (M+M*(M+1)) t u / (l:ℂ) - bandLimit x y =
    (classFrequencyKernel (M+M*(M+1)) t u - (l:ℂ)*bandLimit x y)/(l:ℂ) by
    field_simp [Complex.ofReal_ne_zero.mpr hl.ne']]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
  apply div_le_div_of_nonneg_right _ hl.le
  exact hb

/-- The uniform physical-scale kernel estimate, including its phase and its
logarithmic rate. The same positive constant works on every bounded window. -/
theorem squarePeriodKernel_uniform_sine_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, ∀ᶠ M : ℕ in atTop, ∀ c x y : ℝ,
      (M : ℝ) + 1 ≤ c → c ≤ 2 * ((M : ℝ) + 1) → |x| ≤ R → |y| ≤ R →
      ‖squarePeriodKernel M c x y -
        Complex.exp (((-3 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I) *
          (Real.sinc (Real.pi * (x - y)) : ℂ)‖ ≤ C / Real.log ((M : ℝ) + 1) := by
  have hmass : 0 ≤ reciprocalSquareMass := by unfold reciprocalSquareMass; positivity
  refine ⟨bandBound, by dsimp [bandBound]; positivity, ?_⟩
  intro R
  filter_upwards [squarePeriodKernel_error R] with M h c x y hc₁ hc₂ hx hy
  have he : bandLimit x y = Complex.exp (((-3 * Real.pi * (x-y) : ℝ) : ℂ) * Complex.I) *
      (Real.sinc (Real.pi * (x-y)) : ℂ) := by
    unfold bandLimit bandPhase logPhaseKernel
    rw [← mul_assoc, ← Complex.exp_add, show 2 * Real.pi * (x-y) / 2 = Real.pi * (x-y) by ring]
    congr 2
    push_cast
    ring
  rw [← he]
  exact h c x y hc₁ hc₂ hx hy

private theorem kernel_tendsto (c : ℕ → ℝ)
    (hc : ∀ᶠ M : ℕ in atTop, (M : ℝ) + 1 ≤ c M ∧ c M ≤ 2 * ((M : ℝ) + 1)) (x y : ℝ) :
    Tendsto (fun M => squarePeriodKernel M (c M) x y) atTop (𝓝 (bandLimit x y)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  have hz : Tendsto (fun M : ℕ => bandBound / Real.log ((M : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logHeight_atTop
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [hc, squarePeriodKernel_error (max |x| |y|)] with M hc he
  exact he (c M) x y hc.1 hc.2 (le_max_left ..) (le_max_right ..)

/-- At integer height H=M+1 and period H², every fixed-order determinant
converges along any sequence of centers in [H,2H]. -/
theorem squarePeriod_det_movingCenter_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℕ → ℝ) (hc : ∀ᶠ M : ℕ in atTop, (M : ℝ) + 1 ≤ c M ∧ c M ≤ 2 * ((M : ℝ) + 1))
    (x : ι → ℝ) :
    Tendsto (fun M => Matrix.det (fun i j => squarePeriodKernel M (c M) (x i) (x j)))
      atTop (𝓝 (Matrix.det (fun i j => (Real.sinc (Real.pi*(x i-x j)) : ℂ)))) := by
  let A : Matrix ι ι ℂ := fun i j => logPhaseKernel (2*Real.pi*(x i-x j))
  let G : Matrix ι ι ℂ := fun i j => bandLimit (x i) (x j)
  have hm : Tendsto (fun M i j => squarePeriodKernel M (c M) (x i) (x j)) atTop (𝓝 G) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      kernel_tendsto c hc (x i) (x j)
  have he : G = Matrix.of (fun i j => bandPhase (x i) *
      (Matrix.of (fun p q => bandPhase (-x q) * A p q)) i j) := by
    funext i j
    simp [G, bandLimit, bandPhase_sub, A, mul_assoc, Matrix.of_apply]
  have hd : G.det = A.det := by
    rw [he, Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc, ← Finset.prod_mul_distrib]
    have hinv (z : ℝ) : bandPhase z * bandPhase (-z) = 1 := by
      rw [← bandPhase_sub, sub_self]; simp [bandPhase]
    simp [hinv]
  have ht := (continuous_id.matrix_det.tendsto G).comp hm
  change Tendsto _ _ (𝓝 G.det) at ht
  rw [hd] at ht
  exact (logPhaseKernel_scaled_det_eq_sine x) ▸ ht

/-- The real part of the actual two-by-two model determinant at offsets 0,x. -/
def squarePeriodPair (M : ℕ) (c x : ℝ) : ℝ :=
  let K := squarePeriodKernel M c
  (K 0 0 * K x x - K 0 x * K x 0).re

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

private theorem measurable_pair (M : ℕ) (c : ℝ) :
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
  have hsmall : Tendsto (fun M : ℕ => bandBound / Real.log ((M : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logHeight_atTop
  filter_upwards [hc, squarePeriodKernel_error q, hsmall.eventually_lt_const zero_lt_one]
    with M hC he hsmall x hxq
  have h0 : |(0 : ℝ)| ≤ q := by simpa using hq
  let K := squarePeriodKernel M (c M)
  have hK (a b : ℝ) (ha : |a| ≤ q) (hb : |b| ≤ q) : ‖K a b‖ ≤ 2 := by
    have h := he (c M) a b hC.1 hC.2 ha hb
    have hsum := norm_add_le (K a b - bandLimit a b) (bandLimit a b)
    rw [sub_add_cancel] at hsum
    change ‖K a b - bandLimit a b‖ ≤ _ at h
    linarith [norm_bandLimit_le a b]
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
  · exact Eventually.of_forall fun M => (measurable_pair M (c M)).aestronglyMeasurable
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
      (measurable_pair M (c M)).aestronglyMeasurable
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

end RiemannResearch.RH.Pareto.ResidueMellin
