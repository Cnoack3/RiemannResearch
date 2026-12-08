import RiemannResearch.RH.MellinFrequencyLogUpper
import RiemannResearch.RH.MellinFrequencyScalingTargets
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local bounds for the actual logarithmically unfolded legal Mellin kernel

Source: the user-provided DPP/Fredholm research program and the existing
`MellinFrequencyLogUpper` estimate. The kernel is the actual conductor-prefix
inverse-Gram kernel, with reference measure dt/(2π) before unfolding and dx
after unfolding. The explicit moving schedule has rank n, H_n=1+log(n+1),
center sqrt(H_n), and frequency scale H_n/(2π).

The uniform diagonal, local trace and squared-kernel bounds are unconditional.
The final convergence statements are conditional reductions: pointwise
convergence of these actual kernels is a stated premise, not supplied here.
Neither a nonempty limiting DPP, trace-norm convergence, nor a limiting
Fredholm determinant is asserted by this module.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.MellinFrequency

def logHeight (n : ℕ) : ℝ := 1 + Real.log ((n : ℝ) + 1)

theorem logHeight_pos (n : ℕ) : 0 < logHeight n := by
  have h := Real.log_nonneg (show 1 ≤ (n : ℝ) + 1 by
    linarith [Nat.cast_nonneg (α := ℝ) n])
  dsimp [logHeight]
  linarith

theorem logHeight_atTop : Tendsto logHeight atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun n : ℕ => show (n : ℝ) ≤ n + 1 by linarith) tendsto_natCast_atTop_atTop)
  exact tendsto_atTop_mono (fun n => by dsimp [logHeight]; linarith) hlog

/-- Exact dx kernel: dt/(2π)=dx/H_n under the displayed affine change. -/
def logUnfoldedKernel (n : ℕ) (c x y : ℝ) : ℂ :=
  (((logHeight n)⁻¹ : ℝ) : ℂ) * kernel n
    (c + 2 * Real.pi * x / logHeight n)
    (c + 2 * Real.pi * y / logHeight n)

def logarithmicScaling (c : ℕ → ℝ) : FrequencyScaling where
  rank := fun n => n
  center := c
  scale := fun n => logHeight n / (2 * Real.pi)
  phase := fun _ _ => 0

theorem logarithmicScaling_scale_pos (c : ℕ → ℝ) (n : ℕ) :
    0 < (logarithmicScaling c).scale n :=
  div_pos (logHeight_pos n) (by positivity)

theorem logarithmicScaling_kernel (c : ℕ → ℝ) (n : ℕ) (x y : ℝ) :
    scaledKernel (logarithmicScaling c) n x y = logUnfoldedKernel n (c n) x y := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hH := (logHeight_pos n).ne'
  have hden : 2 * Real.pi * (logHeight n / (2 * Real.pi)) = logHeight n := by
    field_simp [hp]
  have harg (v : ℝ) : v / (logHeight n / (2 * Real.pi)) =
      2 * Real.pi * v / logHeight n := by
    field_simp [hp, hH]
  simp only [scaledKernel, logarithmicScaling, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, star_one, mul_one]
  rw [hden, harg x, harg y]
  simp only [logUnfoldedKernel, one_div]

/-- One explicit moving-height choice, with both height and rank cofinal. -/
def logarithmicMovingScaling : FrequencyScaling :=
  logarithmicScaling (fun n => Real.sqrt (logHeight n))

theorem logarithmicMovingScaling_schedule :
    (∀ n, 0 < logarithmicMovingScaling.scale n) ∧
    Tendsto logarithmicMovingScaling.rank atTop atTop ∧
    Tendsto logarithmicMovingScaling.center atTop atTop ∧
    Tendsto logarithmicMovingScaling.scale atTop atTop := by
  refine ⟨logarithmicScaling_scale_pos _, tendsto_id, ?_, ?_⟩
  · exact Real.tendsto_sqrt_atTop.comp logHeight_atTop
  · exact logHeight_atTop.atTop_div_const (by positivity)

/-- The selected center grows more slowly than the logarithmic bandwidth. -/
theorem logarithmicMovingScaling_slow_center :
    Tendsto (fun n => (1 + |logarithmicMovingScaling.center n|) / logHeight n)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => 1 / logHeight n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop logHeight_atTop
  have h2 : Tendsto (fun n => 1 / Real.sqrt (logHeight n)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp logHeight_atTop)
  have he (n : ℕ) : (1 + |logarithmicMovingScaling.center n|) / logHeight n =
      1 / logHeight n + 1 / Real.sqrt (logHeight n) := by
    change (1 + |Real.sqrt (logHeight n)|) / logHeight n = _
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs := Real.sqrt_pos.mpr (logHeight_pos n)
    field_simp [(logHeight_pos n).ne', hs.ne']
    nlinarith only [Real.sq_sqrt (logHeight_pos n).le]
  simp_rw [he]
  simpa only [zero_add] using h1.add h2

/-- Cauchy--Schwarz for the actual finite orthonormal Mellin features. -/
theorem kernel_cauchy (n : ℕ) (t u : ℝ) :
    ‖kernel n t u‖ ^ 2 ≤ (kernel n t t).re * (kernel n u u).re := by
  have hn : ‖kernel n t u‖ ≤
      ∑ i : Fin n, ‖modeFeature i.val t‖ * ‖modeFeature i.val u‖ := by
    rw [kernel_eq_mode_sum]
    simpa only [norm_mul, norm_star] using
      norm_sum_le Finset.univ
        (fun i : Fin n => modeFeature i.val t * star (modeFeature i.val u))
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => ‖modeFeature i.val t‖)
    (fun i : Fin n => ‖modeFeature i.val u‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (by simpa only [diagonal_eq_sum_norm_sq] using hc)

theorem kernel_joint_continuous (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => kernel n p.1 p.2) := by
  simp only [kernel_eq_mode_sum]
  exact continuous_finsetSum Finset.univ fun (i : Fin n) _ =>
    ((modeFeature_continuous i.val).comp continuous_fst).mul
      (((modeFeature_continuous i.val).comp continuous_snd).star)

theorem logUnfoldedKernel_joint_continuous (n : ℕ) (c : ℝ) :
    Continuous (fun p : ℝ × ℝ => logUnfoldedKernel n c p.1 p.2) := by
  have ha : Continuous (fun x : ℝ => c + 2 * Real.pi * x / logHeight n) :=
    continuous_const.add ((continuous_const.mul continuous_id).div_const _)
  have hp : Continuous (fun p : ℝ × ℝ =>
      (c + 2 * Real.pi * p.1 / logHeight n,
        c + 2 * Real.pi * p.2 / logHeight n)) :=
    (ha.comp continuous_fst).prodMk (ha.comp continuous_snd)
  have hk := (kernel_joint_continuous n).comp hp
  have hs : Continuous (fun _p : ℝ × ℝ => (((logHeight n)⁻¹ : ℝ) : ℂ)) :=
    continuous_const
  simpa only [logUnfoldedKernel, Function.comp_def] using
    continuous_mul.comp (hs.prodMk hk)

theorem logUnfoldedKernel_diagonal_continuous (n : ℕ) (c : ℝ) :
    Continuous (fun x : ℝ => (logUnfoldedKernel n c x x).re) := by
  have hp : Continuous (fun x : ℝ => (x, x)) := continuous_id.prodMk continuous_id
  have hk : Continuous (fun x : ℝ => logUnfoldedKernel n c x x) := by
    simpa only [Function.comp_def] using (logUnfoldedKernel_joint_continuous n c).comp hp
  exact Complex.continuous_re.comp hk

theorem logUnfoldedKernel_diagonal (n : ℕ) (c x : ℝ) :
    (logUnfoldedKernel n c x x).re =
      (kernel n (c + 2 * Real.pi * x / logHeight n)
        (c + 2 * Real.pi * x / logHeight n)).re / logHeight n := by
  simp only [logUnfoldedKernel, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, div_eq_mul_inv]
  exact mul_comm _ _

/-- The bound is uniform over all centers and all unfolded points. -/
theorem logUnfoldedKernel_diagonal_bounds (n : ℕ) (c x : ℝ) :
    0 ≤ (logUnfoldedKernel n c x x).re ∧
      (logUnfoldedKernel n c x x).re ≤ 256 := by
  rw [logUnfoldedKernel_diagonal]
  constructor
  · apply div_nonneg _ (logHeight_pos n).le
    rw [diagonal_eq_sum_norm_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · apply (div_le_iff₀ (logHeight_pos n)).mpr
    refine (legal_diagonal_log_upper n _).trans ?_
    have h := Real.log_nonneg (show 1 ≤ (n : ℝ) + 1 by
      linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [logHeight]
    nlinarith

theorem logUnfoldedKernel_cauchy (n : ℕ) (c x y : ℝ) :
    ‖logUnfoldedKernel n c x y‖ ^ 2 ≤
      (logUnfoldedKernel n c x x).re * (logUnfoldedKernel n c y y).re := by
  rw [logUnfoldedKernel_diagonal, logUnfoldedKernel_diagonal]
  calc
    _ = (logHeight n)⁻¹ ^ 2 *
        ‖kernel n (c + 2 * Real.pi * x / logHeight n)
          (c + 2 * Real.pi * y / logHeight n)‖ ^ 2 := by
      simp only [logUnfoldedKernel, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    _ ≤ (logHeight n)⁻¹ ^ 2 *
        ((kernel n (c + 2 * Real.pi * x / logHeight n)
            (c + 2 * Real.pi * x / logHeight n)).re *
          (kernel n (c + 2 * Real.pi * y / logHeight n)
            (c + 2 * Real.pi * y / logHeight n)).re) :=
      mul_le_mul_of_nonneg_left
        (kernel_cauchy n (c + 2 * Real.pi * x / logHeight n)
          (c + 2 * Real.pi * y / logHeight n)) (sq_nonneg _)
    _ = _ := by ring

theorem logUnfoldedKernel_norm_sq_le (n : ℕ) (c x y : ℝ) :
    ‖logUnfoldedKernel n c x y‖ ^ 2 ≤ 256 ^ 2 := by
  exact (logUnfoldedKernel_cauchy n c x y).trans (by
    simpa only [pow_two] using mul_le_mul
      (logUnfoldedKernel_diagonal_bounds n c x).2
      (logUnfoldedKernel_diagonal_bounds n c y).2
      (logUnfoldedKernel_diagonal_bounds n c y).1 (by norm_num : (0 : ℝ) ≤ 256))

theorem logUnfoldedKernel_norm_le (n : ℕ) (c x y : ℝ) :
    ‖logUnfoldedKernel n c x y‖ ≤ 256 :=
  (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    (logUnfoldedKernel_norm_sq_le n c x y)

theorem logUnfoldedKernel_diagonal_integrable (n : ℕ) (c : ℝ) {W : Set ℝ}
    (hW : volume W < ⊤) :
    IntegrableOn (fun x => (logUnfoldedKernel n c x x).re) W := by
  letI : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hW⟩
  apply (integrable_const (256 : ℝ)).mono'
    (logUnfoldedKernel_diagonal_continuous n c).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (logUnfoldedKernel_diagonal_bounds n c x).1]
  exact (logUnfoldedKernel_diagonal_bounds n c x).2

theorem logUnfoldedKernel_trace_bounds (n : ℕ) (c : ℝ) {W : Set ℝ}
    (hW : volume W < ⊤) :
    0 ≤ (∫ x in W, (logUnfoldedKernel n c x x).re) ∧
      (∫ x in W, (logUnfoldedKernel n c x x).re) ≤ volume.real W * 256 := by
  letI : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hW⟩
  refine ⟨integral_nonneg (fun x => (logUnfoldedKernel_diagonal_bounds n c x).1), ?_⟩
  calc
    _ ≤ ∫ _ in W, (256 : ℝ) :=
      integral_mono (logUnfoldedKernel_diagonal_integrable n c hW)
        (integrable_const _) (fun x => (logUnfoldedKernel_diagonal_bounds n c x).2)
    _ = _ := by rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]

/-- Actual local squared-kernel integrability, with no operator provider. -/
theorem logUnfoldedKernel_hs_integrable (n : ℕ) (c : ℝ) {W : Set ℝ}
    (hW : volume W < ⊤) :
    Integrable (fun p : ℝ × ℝ => ‖logUnfoldedKernel n c p.1 p.2‖ ^ 2)
      ((volume.restrict W).prod (volume.restrict W)) := by
  have hd := logUnfoldedKernel_diagonal_integrable n c hW
  apply (hd.mul_prod hd).mono'
    ((logUnfoldedKernel_joint_continuous n c).norm.pow 2).aestronglyMeasurable
  apply ae_of_all
  intro p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact logUnfoldedKernel_cauchy n c p.1 p.2

/-- The local Hilbert--Schmidt energy is bounded by the exact squared local trace. -/
theorem logUnfoldedKernel_hs_le_trace_sq (n : ℕ) (c : ℝ) {W : Set ℝ}
    (hW : volume W < ⊤) :
    (∫ p : ℝ × ℝ, ‖logUnfoldedKernel n c p.1 p.2‖ ^ 2
      ∂((volume.restrict W).prod (volume.restrict W))) ≤
      (∫ x in W, (logUnfoldedKernel n c x x).re) ^ 2 := by
  have hd := logUnfoldedKernel_diagonal_integrable n c hW
  calc
    _ ≤ ∫ p : ℝ × ℝ,
        (logUnfoldedKernel n c p.1 p.1).re * (logUnfoldedKernel n c p.2 p.2).re
        ∂((volume.restrict W).prod (volume.restrict W)) :=
      integral_mono (logUnfoldedKernel_hs_integrable n c hW) (hd.mul_prod hd)
        (fun p => logUnfoldedKernel_cauchy n c p.1 p.2)
    _ = _ := by
      simpa only [pow_two] using
        (integral_prod_mul (μ := volume.restrict W) (ν := volume.restrict W)
          (f := fun x => (logUnfoldedKernel n c x x).re)
          (g := fun x => (logUnfoldedKernel n c x x).re))

theorem logUnfoldedKernel_hs_bound (n : ℕ) (c : ℝ) {W : Set ℝ}
    (hW : volume W < ⊤) :
    (∫ p : ℝ × ℝ, ‖logUnfoldedKernel n c p.1 p.2‖ ^ 2
      ∂((volume.restrict W).prod (volume.restrict W))) ≤ (volume.real W * 256) ^ 2 :=
  (logUnfoldedKernel_hs_le_trace_sq n c hW).trans
    (pow_le_pow_left₀ (logUnfoldedKernel_trace_bounds n c hW).1
      (logUnfoldedKernel_trace_bounds n c hW).2 2)

/-- Conditional local trace passage for this actual unfolded kernel family. -/
theorem logUnfoldedKernel_trace_tendsto (c : ℕ → ℝ) (K : ℝ → ℝ → ℂ)
    (hpoint : ∀ x y, Tendsto (fun n => logUnfoldedKernel n (c n) x y)
      atTop (𝓝 (K x y))) {W : Set ℝ} (hW : volume W < ⊤) :
    Tendsto (fun n => ∫ x in W, (logUnfoldedKernel n (c n) x x).re)
      atTop (𝓝 (∫ x in W, (K x x).re)) := by
  letI : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hW⟩
  apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => (256 : ℝ))
  · intro n
    exact (logUnfoldedKernel_diagonal_continuous n (c n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (logUnfoldedKernel_diagonal_bounds n (c n) x).1]
    exact (logUnfoldedKernel_diagonal_bounds n (c n) x).2
  · apply ae_of_all
    intro x
    exact Complex.continuous_re.continuousAt.tendsto.comp (hpoint x x)

/-- Conditional Hilbert--Schmidt convergence on every finite-measure window.
Pointwise convergence of the actual legal kernels remains the research premise. -/
theorem logUnfoldedKernel_hs_tendsto (c : ℕ → ℝ) (K : ℝ → ℝ → ℂ)
    (hpoint : ∀ x y, Tendsto (fun n => logUnfoldedKernel n (c n) x y)
      atTop (𝓝 (K x y))) {W : Set ℝ} (hW : volume W < ⊤) :
    Tendsto (fun n => ∫ p : ℝ × ℝ,
      ‖logUnfoldedKernel n (c n) p.1 p.2 - K p.1 p.2‖ ^ 2
      ∂((volume.restrict W).prod (volume.restrict W))) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hW⟩
  have hK : AEStronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2)
      ((volume.restrict W).prod (volume.restrict W)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (logUnfoldedKernel_joint_continuous n (c n)).aestronglyMeasurable)
      (ae_of_all _ fun p => hpoint p.1 p.2)
  have hlim (x y : ℝ) : ‖K x y‖ ≤ 256 :=
    le_of_tendsto (hpoint x y).norm
      (Eventually.of_forall fun n => logUnfoldedKernel_norm_le n (c n) x y)
  have hz : (∫ _p : ℝ × ℝ, (0 : ℝ)
      ∂((volume.restrict W).prod (volume.restrict W))) = 0 := by simp
  rw [← hz]
  apply tendsto_integral_of_dominated_convergence (fun _p : ℝ × ℝ => (512 : ℝ) ^ 2)
  · intro n
    exact (((logUnfoldedKernel_joint_continuous n (c n)).aestronglyMeasurable.sub hK).norm.pow 2)
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (norm_sub_le _ _).trans (by
      linarith [logUnfoldedKernel_norm_le n (c n) p.1 p.2, hlim p.1 p.2])
  · apply ae_of_all
    intro p
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((hpoint p.1 p.2).sub_const (K p.1 p.2)).norm.pow 2

end RiemannResearch.RH.Pareto.MellinFrequency
