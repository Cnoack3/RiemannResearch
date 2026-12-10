import RiemannResearch.Analysis.GramWindowOperator
import RiemannResearch.Analysis.HilbertNuclearWeakLimit
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # From uniform Gram-kernel approximation to spatial trace norm

The approximating feature spaces and their dimensions may vary. The conclusion
uses one fixed spatial L² space. The finite-measure estimate also applies to
general measures supported on the chosen window.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RiemannResearch.Analysis.GramWindow
open HilbertNuclear
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem section_integrable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {v : X → F} (hv : MemLp v 2 μ) (f : Space μ) (x : X) :
    Integrable (fun y => inner ℂ (v x) (v y) * f y) μ := by
  refine (L2.integrable_inner (synthesis (hv.toLp v) (v x)) f).congr ?_
  filter_upwards [synthesis_ae hv (v x)] with y hy
  rw [hy, RCLike.inner_apply, inner_conj_symm, mul_comm]

omit [IsFiniteMeasure μ] in
private theorem outer_integrable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {v : X → F} (hv : MemLp v 2 μ) (f g : Space μ) :
    Integrable (fun x => (∫ y, inner ℂ (v x) (v y) * f y ∂μ) * star (g x)) μ := by
  refine (L2.integrable_inner g (operator hv f)).congr ?_
  filter_upwards [operator_apply_ae hv f] with x hx
  rw [hx, RCLike.inner_apply]
  rfl

theorem operator_inner_error {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {v : X → F} {u : X → G} (hv : MemLp v 2 μ) (hu : MemLp u 2 μ) {e : ℝ}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖inner ℂ (v x) (v y) - inner ℂ (u x) (u y)‖ ≤ e)
    (f g : Space μ) :
    ‖inner ℂ g (operator hv f) - inner ℂ g (operator hu f)‖ ≤
      (e * ∫ y, ‖f y‖ ∂μ) * ∫ x, ‖g x‖ ∂μ := by
  have hf := ((Lp.memLp f).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).norm
  have hg := ((Lp.memLp g).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).norm
  rw [operator_inner hv, operator_inner hu, ← integral_sub (outer_integrable hv f g) (outer_integrable hu f g),
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hg.const_mul _)
  filter_upwards [h] with x hx
  rw [← sub_mul, norm_mul, norm_star]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← integral_sub (section_integrable hv f x) (section_integrable hu f x), ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.const_mul _)
  filter_upwards [hx] with y hy
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

/-- Kernel control off a null set of pairs, together with diagonal-mass
convergence, suffices. The error on the diagonal is a separate hypothesis here. -/
theorem traceNorm_tendsto_of_kernel_error {F : ℕ → Type*}
    [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℂ (F n)] [∀ n, CompleteSpace (F n)]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {ι : ℕ → Type*} [∀ n, Countable (ι n)] {κ : Type*} [Countable κ]
    (b : (n : ℕ) → HilbertBasis (ι n) ℂ (F n)) (d : HilbertBasis κ ℂ G)
    {v : (n : ℕ) → X → F n} {u : X → G} (hv : ∀ n, MemLp (v n) 2 μ) (hu : MemLp u 2 μ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      ‖inner ℂ (v n x) (v n y) - inner ℂ (u x) (u y)‖ ≤ e n)
    (hm : Tendsto (fun n => ∫ x, ‖v n x‖^2 ∂μ) atTop (𝓝 (∫ x, ‖u x‖^2 ∂μ))) :
    Tendsto (fun n => traceNorm (operator (hv n) - operator hu)) atTop (𝓝 0) := by
  apply traceNorm_tendsto_of_weak_of_mass _ _ _ _ (fun n => column_expansion (b n) (hv n))
    (column_expansion d hu) (fun n => column_mass (b n) (hv n)) (column_mass d hu) _ hm
  intro g f
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun n => (e n * ∫ y, ‖f y‖ ∂μ) * ∫ x, ‖g x‖ ∂μ)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · exact h.mono fun n hn => operator_inner_error (hv n) hu hn f g
  · simpa only [zero_mul] using (he.mul_const (∫ y, ‖f y‖ ∂μ)).mul_const (∫ x, ‖g x‖ ∂μ)

omit [IsFiniteMeasure μ] in
/-- If projected and residual rows have additive Gram kernels, their spatial
operators add exactly. -/
theorem operator_sub_eq_of_gram_sub {F G J : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    {v : X → F} {u : X → G} {r : X → J} (hv : MemLp v 2 μ) (hu : MemLp u 2 μ)
    (hr : MemLp r 2 μ) (hk : ∀ x y, inner ℂ (v x) (v y) - inner ℂ (u x) (u y) =
      inner ℂ (r x) (r y)) :
    operator hv - operator hu = operator hr := by
  ext f : 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (operator hv f) (operator hu f), operator_apply_ae hv f,
    operator_apply_ae hu f, operator_apply_ae hr f] with x hx ha hb hc
  change ((operator hv f - operator hu f : Space μ) x) = _
  rw [hx, Pi.sub_apply, ha, hb, hc, ← integral_sub (section_integrable hv f x) (section_integrable hu f x)]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change inner ℂ (v x) (v y) * f y - inner ℂ (u x) (u y) * f y = inner ℂ (r x) (r y) * f y
  rw [← sub_mul, hk]

end RiemannResearch.Analysis.GramWindow
