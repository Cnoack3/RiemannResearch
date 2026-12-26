import RiemannResearch.Analysis.GramDetVariation
import Lean.Util.CollectAxioms
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Basic
import RiemannResearch.Analysis.HilbertNuclearComparison
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.Positivity

/-!
Trace-class comparison on Hilbert space by all finite orthonormal compressions.
Source: user-provided compression argument, 26 December 2026. The accompanying
note proves the identification with the spectral product and the analytic
inputs to the derivative passage. The variational bound needs no such inputs.
-/

open Matrix Finset
open scoped ComplexOrder

namespace RiemannResearch.Analysis.GramDetVariation
noncomputable section

open RiemannResearch.Analysis.SquareSummableSynthesis HilbertNuclear Filter
open scoped ENNReal InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m : ℕ}

abbrev Frame (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (m : ℕ) :=
  EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H

def compress (E : Frame H m) (T : H →L[ℂ] H) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.toEuclideanLin.symm
    ((E.toContinuousLinearMap.adjoint.comp (T.comp E.toContinuousLinearMap)).toLinearMap)

theorem compress_form (E : Frame H m) (T : H →L[ℂ] H) (v : EuclideanSpace ℂ (Fin m)) :
    star (⇑v) ⬝ᵥ (compress E T *ᵥ ⇑v) = ⟪E v, T (E v)⟫_ℂ := by
  rw [dotProduct_comm]
  change ⟪v, Matrix.toEuclideanLin (compress E T) v⟫_ℂ = _
  unfold compress
  rw [LinearEquiv.apply_symm_apply]
  exact ContinuousLinearMap.adjoint_inner_right E.toContinuousLinearMap v (T (E v))

/-- Quadratic-form definition on the ambient Hilbert space. -/
def Window (T : H →L[ℂ] H) : Prop :=
  T.toLinearMap.IsSymmetric ∧ ∀ v : H, 0 ≤ ⟪v, T v⟫_ℂ ∧ ⟪v, T v⟫_ℂ ≤ ⟪v, v⟫_ℂ

theorem Window.finite {T : H →L[ℂ] H} (h : Window T) (E : Frame H m) :
    (compress E T).PosSemidef ∧ (1 - compress E T).PosSemidef := by
  have hm : (compress E T).IsHermitian := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mp
    unfold compress
    rw [LinearEquiv.apply_symm_apply]
    intro x y
    change ⟪E.toContinuousLinearMap.adjoint (T (E x)), y⟫_ℂ =
      ⟪x, E.toContinuousLinearMap.adjoint (T (E y))⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    exact h.1 (E x) (E y)
  constructor
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hm, ?_⟩
    intro x
    exact (h.2 (E (WithLp.toLp 2 x))).1.trans_eq (compress_form E T (WithLp.toLp 2 x)).symm
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_one.sub hm, ?_⟩
    intro x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg]
    let v : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 x
    calc
      _ = ⟪E v, T (E v)⟫_ℂ := compress_form E T v
      _ ≤ ⟪E v, E v⟫_ℂ := (h.2 _).2
      _ = _ := by rw [E.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

omit [CompleteSpace H] in
theorem frame_cost {e : Fin m → H} (he : Orthonormal ℂ e) (x y : H) :
    ∑ i, ‖⟪e i, rankOne x y (e i)⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
  have h₁ := he.sum_inner_products_le (s := univ) x
  have h₂ := he.sum_inner_products_le (s := univ) y
  change ∑ i, ‖⟪e i, ⟪y, e i⟫_ℂ • x⟫_ℂ‖ ≤ _
  simp only [inner_smul_right, norm_mul, norm_inner_symm (𝕜 := ℂ) y]
  have h₃ := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun i => ‖⟪e i, y⟫_ℂ‖) (fun i => ‖⟪e i, x⟫_ℂ‖)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_comm (‖x‖ ^ 2)]
  exact h₃.trans (mul_le_mul h₂ h₁ (by positivity) (by positivity))

omit [CompleteSpace H] in
theorem frame_bound {e : Fin m → H} (he : Orthonormal ℂ e) (D : H →L[ℂ] H) :
    ENNReal.ofReal (∑ i, ‖⟪e i, D (e i)⟫_ℂ‖) ≤ traceNorm D := by
  unfold traceNorm
  refine le_iInf fun a => le_iInf fun b => le_iInf fun hs => le_iInf fun hr => ?_
  apply ENNReal.ofReal_le_ofReal
  have ht : Continuous (fun Z : H →L[ℂ] H => ∑ i, ‖⟪e i, Z (e i)⟫_ℂ‖) := by
    fun_prop
  apply le_of_tendsto_of_tendsto' ((ht.tendsto D).comp hr) hs.hasSum
  intro s
  simp only [Function.comp_apply, _root_.sum_apply, inner_sum]
  refine (sum_le_sum fun i _ => norm_sum_le _ _).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun j _ => frame_cost he (a j) (b j)

variable {P Q : H →L[ℂ] H}

theorem compression_cost (E : Frame H m) (h : (compress E Q - compress E P).IsHermitian) :
    ENNReal.ofReal (traceSize h) ≤ traceNorm (Q - P) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (frame_bound (h.eigenvectorBasis.orthonormal.comp_linearIsometry E) (Q - P))
  apply sum_le_sum
  intro i _
  rw [h.eigenvalues_eq, Matrix.sub_mulVec, dotProduct_sub,
    compress_form, compress_form]
  simp only [Function.comp_apply, _root_.sub_apply, inner_sub_right]
  exact RCLike.abs_re_le_norm _

/-- All finite orthonormal compressions, with the empty determinant. -/
def values (P : H →L[ℂ] H) : Set ℝ :=
  insert 1 {r | ∃ (m : ℕ) (E : Frame H m), r = (1 - compress E P).det.re}

/-- Variational Fredholm determinant of I-P for a positive contraction. -/
def gap (P : H →L[ℂ] H) : ℝ := sInf (values P)

theorem lower (hp : Window P) : BddBelow (values P) := by
  refine ⟨0, ?_⟩
  rintro r (rfl | ⟨m, E, rfl⟩)
  · exact zero_le_one
  exact (Complex.nonneg_iff.mp (hp.finite E).2.det_nonneg).1

theorem gap_one_sided (hp : Window P) (hq : Window Q)
    (ht : traceNorm (Q - P) ≠ ⊤) :
    gap Q - gap P ≤ (traceNorm (Q - P)).toReal := by
  rw [sub_le_comm]
  apply le_csInf (show (values P).Nonempty from ⟨1, .inl rfl⟩)
  rintro r (rfl | ⟨m, E, rfl⟩)
  · exact (sub_le_self _ ENNReal.toReal_nonneg).trans
      (csInf_le (lower hq) (show (1 : ℝ) ∈ values Q from .inl rfl))
  have ha := hp.finite E
  have hb := hq.finite E
  have hc := (ENNReal.ofReal_le_iff_le_toReal ht).mp (compression_cost E (hb.1.1.sub ha.1.1))
  have hd := (det_stability ha.1 ha.2 hb.1 hb.2).trans hc
  have hu : gap Q ≤ (1 - compress E Q).det.re :=
    csInf_le (lower hq) (.inr ⟨m, E, rfl⟩)
  rw [sub_le_comm]
  have hr := (Complex.abs_re_le_norm _).trans hd
  rw [Complex.sub_re] at hr
  exact (sub_le_sub_right hu _).trans ((le_abs_self _).trans hr)

/-- Uniform stability in the repository's extended Hilbert nuclear norm. -/
theorem fredholm_stability (hp : Window P) (hq : Window Q) :
    ENNReal.ofReal |gap Q - gap P| ≤ traceNorm (Q - P) := by
  by_cases ht : traceNorm (Q - P) = ⊤
  · rw [ht]; exact le_top
  apply (ENNReal.ofReal_le_iff_le_toReal ht).mpr
  rw [abs_sub_le_iff]
  refine ⟨gap_one_sided hp hq ht, ?_⟩
  rw [traceNorm_sub_comm]
  exact gap_one_sided hq hp (by rw [traceNorm_sub_comm]; exact ht)

open scoped Topology

/-- The uniform quadratic remainder needed for differentiation through
finite sections. Its proof for trace class in the accompanying note uses
principal minors. The two convergence hypotheses retain the actual signs. -/
theorem derivative_of_sections (K V : (j : ℕ) → Matrix (Fin j) (Fin j) ℂ)
    (h : ∀ j, (K j).IsHermitian) (F : ℝ → ℂ) (d : ℂ) {C : ℝ}
    (hF : ∀ u : ℝ, Tendsto (fun j => (1 - K j - u • V j).det) atTop (𝓝 (F u)))
    (hd : Tendsto (fun j => ∑ i, (∏ l ∈ univ.erase i, (1 - ((h j).eigenvalues l : ℂ))) *
      marks (h j) (V j) i) atTop (𝓝 d))
    (hr : ∀ᶠ u : ℝ in 𝓝 0, ∀ j,
      ‖(1 - K j - u • V j).det - (1 - K j).det -
        u • deriv (fun t : ℝ => (1 - K j - t • V j).det) 0‖ ≤ C * ‖u‖ * ‖u‖) :
    HasDerivAt F (-d) 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun u : ℝ => C * ‖u‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (continuous_norm.tendsto (0 : ℝ))
  filter_upwards [hr, ht.eventually (gt_mem_nhds hε)] with u hu he
  simp only [sub_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he.le (norm_nonneg u))
  apply le_of_tendsto (((hF u).sub (hF 0)).sub (hd.neg.const_smul u)).norm
  filter_upwards with j
  simpa only [zero_smul, sub_zero, (hermitian_variation (h j) (V j)).deriv] using! hu j

end
end RiemannResearch.Analysis.GramDetVariation

run_cmd do
  for decl in [
      ``RiemannResearch.Analysis.GramDetVariation.Frame,
      ``RiemannResearch.Analysis.GramDetVariation.compress,
      ``RiemannResearch.Analysis.GramDetVariation.compress_form,
      ``RiemannResearch.Analysis.GramDetVariation.Window,
      ``RiemannResearch.Analysis.GramDetVariation.Window.finite,
      ``RiemannResearch.Analysis.GramDetVariation.frame_cost,
      ``RiemannResearch.Analysis.GramDetVariation.frame_bound,
      ``RiemannResearch.Analysis.GramDetVariation.compression_cost,
      ``RiemannResearch.Analysis.GramDetVariation.values,
      ``RiemannResearch.Analysis.GramDetVariation.gap,
      ``RiemannResearch.Analysis.GramDetVariation.lower,
      ``RiemannResearch.Analysis.GramDetVariation.gap_one_sided,
      ``RiemannResearch.Analysis.GramDetVariation.fredholm_stability,
      ``RiemannResearch.Analysis.GramDetVariation.derivative_of_sections] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
