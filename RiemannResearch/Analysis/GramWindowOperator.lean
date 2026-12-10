import RiemannResearch.Analysis.HilbertNuclearComparison
import RiemannResearch.Analysis.MarkedIntegralCauchy
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Positive Gram kernels on a common spatial L² space

For a square-integrable Hilbert-valued row v, synthesis sends a to
x ↦ ⟪v x,a⟫. Its covariance has the spatial Gram kernel and the trace
∫ ‖v x‖². All nuclear norms below are on the spatial Hilbert space.
-/
noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology BigOperators
namespace RiemannResearch.Analysis.GramWindow
open SquareSummableSynthesis HilbertNuclear
variable {X F : Type*} [MeasurableSpace X] {μ : Measure X}
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

abbrev Space (μ : Measure X) := Lp ℂ 2 μ

def synthesis (v : Lp F 2 μ) : F →L[ℂ] Space μ :=
  LinearMap.mkContinuous
    { toFun := fun a => ((innerSLFlip ℂ a).compLpL 2 μ) v
      map_add' := by intro a b; simp [ContinuousLinearMap.add_compLpL]
      map_smul' := by intro z a; simp [ContinuousLinearMap.smul_compLpL] }
    (‖(innerSLFlip ℂ : F →L[ℂ] F →L⋆[ℂ] ℂ)‖ * ‖v‖) (by
      intro a
      calc
        _ ≤ ‖(innerSLFlip ℂ a).compLpL 2 μ‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖innerSLFlip ℂ a‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le _) (norm_nonneg _)
        _ ≤ (‖(innerSLFlip ℂ : F →L[ℂ] F →L⋆[ℂ] ℂ)‖ * ‖a‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = _ := by ring)

omit [CompleteSpace F] in
theorem synthesis_ae {v : X → F} (hv : MemLp v 2 μ) (a : F) :
    ⇑(synthesis (hv.toLp v) a) =ᵐ[μ] fun x => inner ℂ (v x) a := by
  filter_upwards [(innerSLFlip ℂ a).coeFn_compLpL (hv.toLp v), hv.coeFn_toLp] with x hx h
  exact hx.trans (by rw [h]; rfl)

def operator {v : X → F} (hv : MemLp v 2 μ) : Space μ →L[ℂ] Space μ :=
  let S := synthesis (hv.toLp v)
  S.comp S.adjoint

theorem operator_isPositive {v : X → F} (hv : MemLp v 2 μ) : (operator hv).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint _

theorem operator_finite_range [FiniteDimensional ℂ F] {v : X → F} (hv : MemLp v 2 μ) :
    FiniteDimensional ℂ (LinearMap.range (operator hv).toLinearMap) := by
  let S := synthesis (hv.toLp v)
  have hi : LinearMap.range (operator hv).toLinearMap ≤ LinearMap.range S.toLinearMap := by
    rintro _ ⟨x,rfl⟩
    exact ⟨S.adjoint x,rfl⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion hi) (Submodule.inclusion_injective hi)

theorem operator_apply_ae {v : X → F} (hv : MemLp v 2 μ) (f : Space μ) :
    ⇑(operator hv f) =ᵐ[μ] fun x => ∫ y, inner ℂ (v x) (v y) * f y ∂μ := by
  let S := synthesis (hv.toLp v)
  filter_upwards [synthesis_ae hv (S.adjoint f)] with x hx
  change (S (S.adjoint f)) x = _
  rw [hx, S.adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [synthesis_ae hv (v x)] with y hy
  change inner ℂ ((S (v x)) y) (f y) = _
  rw [hy, RCLike.inner_apply, inner_conj_symm, mul_comm]

private theorem sqint {G : Type*} [NormedAddCommGroup G] {f : X → G} (h : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖^2) μ := by
  simpa using h.integrable_norm_rpow (by norm_num) (by norm_num)

set_option maxHeartbeats 800000 in
-- Parseval and Bochner integration use different presentations of the L² columns.
theorem column_mass {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ F)
    {v : X → F} (hv : MemLp v 2 μ) :
    HasSum (fun i => ‖synthesis (hv.toLp v) (b i)‖ ^ 2) (∫ x, ‖v x‖^2 ∂μ) := by
  classical
  let S := synthesis (hv.toLp v)
  let g := fun i x => ‖inner ℂ (v x) (b i)‖^2
  have point (x : X) : HasSum (fun i => g i x) (‖v x‖^2) := by
    have hh := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner (v x) (v x))
    have he (i : ι) : (inner ℂ (v x) (b i) * inner ℂ (b i) (v x)).re = g i x := by
      rw [← inner_conj_symm (𝕜 := ℂ) (b i) (v x)]
      simp only [g, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    have hx : (inner ℂ (v x) (v x)).re = ‖v x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (v x)).symm
    simpa only [Complex.reCLM_apply, he, hx] using hh
  have gm (i : ι) : MemLp (fun x => inner ℂ (v x) (b i)) 2 μ :=
    MemLp.ae_eq (synthesis_ae hv (b i)) (Lp.memLp (S (b i)))
  have gi (i : ι) : Integrable (g i) μ := by
    exact sqint (f := fun x => inner ℂ (v x) (b i)) (gm i)
  have eqi (i : ι) : (∫ x, g i x ∂μ) = ‖S (b i)‖^2 := by
    rw [MarkedIntegralCauchy.integral_norm_sq_eq_toLp_norm_sq (gm i)]
    congr 2
  have bound (s : Finset ι) : ∑ i ∈ s, ‖S (b i)‖^2 ≤ ∫ x, ‖v x‖^2 ∂μ := by
    simp_rw [← eqi]
    rw [← integral_finsetSum _ (fun i _ => gi i)]
    apply integral_mono (integrable_finsetSum _ (fun i _ => gi i)) (sqint hv)
    intro x
    exact ((point x).summable.sum_le_tsum _ (fun i _ => sq_nonneg _)).trans_eq (point x).tsum_eq
  have hs : Summable (fun i => ‖S (b i)‖^2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) bound
  have hab : Summable (fun i => ∫ x, ‖g i x‖ ∂μ) := by
    simpa only [g, Real.norm_of_nonneg (sq_nonneg _)] using
      (show Summable (fun i => ∫ x, g i x ∂μ) by simpa only [eqi] using hs)
  have he := hasSum_integral_of_summable_integral_norm gi hab
  rw [show (fun x => ∑' i, g i x) = (fun x => ‖v x‖^2) from funext (fun x => (point x).tsum_eq)] at he
  change HasSum (fun i => ‖S (b i)‖ ^ 2) (∫ x, ‖v x‖ ^ 2 ∂μ)
  simpa only [eqi] using he

set_option maxHeartbeats 600000 in
-- The basis series is transported twice, by evaluation and by synthesis.
theorem column_expansion {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ F)
    {v : X → F} (hv : MemLp v 2 μ) :
    HasSum (fun i => rankOne (synthesis (hv.toLp v) (b i)) (synthesis (hv.toLp v) (b i)))
      (operator hv) := by
  let S := synthesis (hv.toLp v)
  let r := fun i => rankOne (S (b i)) (S (b i))
  have hr (i : ι) : ‖r i‖ ≤ ‖S (b i)‖^2 := by
    simpa only [sq] using rankOne_norm_le (S (b i)) (S (b i))
  have hs : Summable r := (Summable.of_nonneg_of_le (fun i => norm_nonneg (r i)) hr
    (column_mass b hv).summable).of_norm
  suffices h : ∑' i, r i = operator hv by exact h ▸ hs.hasSum
  apply ContinuousLinearMap.ext
  intro f
  have h1 := (ContinuousLinearMap.apply ℂ (Space μ) f).hasSum hs.hasSum
  have h2 := S.hasSum (b.hasSum_repr (S.adjoint f))
  apply h1.unique
  simpa [r, operator, S, HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right] using h2

theorem traceNorm_operator {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ F)
    {v : X → F} (hv : MemLp v 2 μ) :
    traceNorm (operator hv) = ENNReal.ofReal (∫ x, ‖v x‖^2 ∂μ) :=
  traceNorm_eq_mass _ (column_mass b hv) (column_expansion b hv)

theorem operator_inner {v : X → F} (hv : MemLp v 2 μ) (f g : Space μ) :
    inner ℂ g (operator hv f) =
      ∫ x, (∫ y, inner ℂ (v x) (v y) * f y ∂μ) * star (g x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [operator_apply_ae hv f] with x h
  rw [h, RCLike.inner_apply]
  rfl

end RiemannResearch.Analysis.GramWindow
