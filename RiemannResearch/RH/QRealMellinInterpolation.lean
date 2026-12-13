import RiemannResearch.Analysis.BoundedInterpolation
import RiemannResearch.Analysis.FiniteObservationApproximation
import RiemannResearch.RH.ParetoMellinUniqueness
import RiemannResearch.RH.ParetoMellinTwoKernel
import RiemannResearch.RH.QMellinTransfer
import RiemannResearch.RH.QFullResidueProjection
import RiemannResearch.RH.QOptimizerParityRH
import RiemannResearch.RH.ZetaTwoParetoTransfer
import RiemannResearch.RH.ZetaTwoHilbertSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Real Mellin interpolation in the genuine Q legal span

Source: user-directed real Mellin interpolation research, 15 October 2026.
The zero-based nodes are s_k = 1 + 1/(k+1), representing the requested
positive-index nodes 1+1/k. The observations are the physical step-integral
Mellin transform, and every norm is the full Q norm.

The main equivalence is between uniformly bounded exact finite legal
interpolants and qOne membership in the full legal closure. Sample
separation is proved, not supplied as a domain-specific hypothesis.
The RH implication uses the repository's existing unconditional
closure-to-RH theorem. No RH-to-closure converse is asserted.

-/

noncomputable section
open Filter
open scoped Topology

namespace RiemannResearch.RH.QRealMellinInterpolation
open ZetaTwoHilbert ZetaTwoParetoTransfer QMellinTransfer

/-- Zero-based indexing of the positive real interpolation nodes. -/
def node (k : ℕ) : ℝ := 1 + 1 / ((k : ℝ) + 1)

theorem one_lt_node (k : ℕ) : 1 < node k := by
  have h : 0 < 1 / ((k : ℝ) + 1) := by positivity
  dsimp [node]
  linarith

theorem node_halfPlane (k : ℕ) : (1 / 2 : ℝ) < (node k : ℂ).re := by
  have h := one_lt_node k
  simp only [Complex.ofReal_re]
  linarith

theorem node_ne_one (k : ℕ) : (node k : ℂ) ≠ 1 := by
  intro h
  have hr := congrArg Complex.re h
  have hk := one_lt_node k
  simp only [Complex.ofReal_re, Complex.one_re] at hr
  linarith

theorem node_tendsto : Tendsto node atTop (𝓝 1) := by
  change Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1)
  simpa only [one_div, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem complex_node_tendsto :
    Tendsto (fun k => (node k : ℂ)) atTop (𝓝 1) := by
  simpa only [Complex.ofReal_one, Function.comp_def] using
    (Complex.continuous_ofReal.tendsto 1).comp node_tendsto

/-- Real physical data have real Mellin values on the real axis. -/
theorem qMellin_ofReal_im (f : QHilbert) (σ : ℝ) :
    (qMellin f (σ : ℂ)).im = 0 := by
  have hc : qMellin f (σ : ℂ) =
      starRingEnd ℂ (qMellin f (σ : ℂ)) := by
    simpa [qMellin] using Pareto.paretoMellin_conj (toPareto f) (σ : ℂ)
  have hi := congrArg Complex.im hc
  simp only [Complex.conj_im] at hi
  linarith

/-- The genuine real-valued continuous sample functional. -/
def sample (k : ℕ) : QHilbert →L[ℝ] ℝ :=
  Complex.reCLM.comp (qMellinContinuous (node k : ℂ) (node_halfPlane k))

@[simp] theorem sample_apply (k : ℕ) (f : QHilbert) :
    sample k f = (qMellin f (node k : ℂ)).re := rfl

theorem sample_qOne (k : ℕ) : sample k qOne = 1 / node k := by
  rw [sample_apply, qMellin_one _ (node_halfPlane k)]
  rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]

theorem sample_eq_iff_mellin_eq (k : ℕ) (f g : QHilbert) :
    sample k f = sample k g ↔
      qMellin f (node k : ℂ) = qMellin g (node k : ℂ) := by
  constructor
  · intro h
    apply Complex.ext
    · exact h
    · rw [qMellin_ofReal_im, qMellin_ofReal_im]
  · exact congrArg Complex.re

/-- The actual specified Mellin nodes separate all QHilbert vectors. -/
theorem sample_separates :
    Function.Injective (fun f : QHilbert => fun k => sample k f) := by
  intro f g h
  have hp : toPareto f = toPareto g := by
    apply Pareto.eq_of_paretoMellin_samples_eq
      (toPareto f) (toPareto g) (fun k => (node k : ℂ)) 1
      (by norm_num) complex_node_tendsto node_ne_one
    intro k
    exact (sample_eq_iff_mellin_eq k f g).mp (congrFun h k)
  apply qSequence_injective
  simpa only [toPareto_sequence] using congrArg Pareto.hilbertSequence hp

/-- Actual finite legal vectors matching the first m physical Mellin values. -/
def Feasible (m : ℕ) (f : QHilbert) : Prop :=
  f ∈ QFullResidueProjection.legalSpan ∧
    ∀ k < m, qMellin f (node k : ℂ) = 1 / (node k : ℂ)

/-- One common bound on the complete squared Q norms; no arithmetic bound
or witness is included in this definition. -/
def UniformExactBound : Prop :=
  ∃ C : ℝ, ∀ m : ℕ, ∃ f : QHilbert, Feasible m f ∧ ‖f‖ ^ 2 ≤ C

theorem feasible_iff_samples (m : ℕ) (f : QHilbert) :
    Feasible m f ↔
      f ∈ QFullResidueProjection.legalSpan ∧
        ∀ k < m, sample k f = sample k qOne := by
  constructor
  · rintro ⟨hf, hm⟩
    refine ⟨hf, fun k hk => ?_⟩
    apply (sample_eq_iff_mellin_eq k f qOne).mpr
    rw [qMellin_one _ (node_halfPlane k)]
    exact hm k hk
  · rintro ⟨hf, hm⟩
    refine ⟨hf, fun k hk => ?_⟩
    rw [← qMellin_one _ (node_halfPlane k)]
    exact (sample_eq_iff_mellin_eq k f qOne).mp (hm k hk)

/-- Closure vectors have arbitrarily close finite legal approximants with
all m sample values exact. No row-rank or right-inverse provider is needed. -/
theorem exists_near_exact (h : qOne ∈ QFullResidueProjection.closure)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : QHilbert, Feasible m f ∧ ‖qOne - f‖ < ε := by
  let T : QHilbert →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi (fun k => sample k.val)
  obtain ⟨f, hf, hobs, hnear⟩ :=
    Analysis.exists_near_with_same_finite_observations
      QFullResidueProjection.legalSpan T h hε
  refine ⟨f, (feasible_iff_samples m f).mpr ⟨hf, ?_⟩, hnear⟩
  intro k hk
  exact congrFun hobs ⟨k, hk⟩

/-- Closure membership implies uniformly bounded exact finite interpolants. -/
theorem uniformExactBound_of_mem_closure
    (h : qOne ∈ QFullResidueProjection.closure) : UniformExactBound := by
  refine ⟨4, fun m => ?_⟩
  obtain ⟨f, hf, hnear⟩ := exists_near_exact h m (by norm_num : (0 : ℝ) < 1)
  refine ⟨f, hf, ?_⟩
  have hnorm : ‖f‖ ≤ ‖f - qOne‖ + ‖qOne‖ := by
    simpa only [sub_add_cancel] using norm_add_le (f - qOne) qOne
  rw [norm_sub_rev, qOne_norm] at hnorm
  nlinarith [norm_nonneg f]

/-- Bounded legal interpolation forces membership in the genuine Q closure. -/
theorem mem_closure_of_uniformExactBound (h : UniformExactBound) :
    qOne ∈ QFullResidueProjection.closure := by
  obtain ⟨C, hC⟩ := h
  apply Analysis.BoundedInterpolation.mem_of_bounded_exact_interpolation
    QFullResidueProjection.closure
    QFullResidueProjection.legalSpan.isClosed_topologicalClosure
    sample sample_separates qOne C
  intro N
  obtain ⟨f, hf, hb⟩ := hC (N + 1)
  have hobs := (feasible_iff_samples (N + 1) f).mp hf
  exact ⟨f, QFullResidueProjection.legalSpan.le_topologicalClosure hobs.1,
    fun k hk => hobs.2 k (by omega), hb⟩

/-- The concrete real Mellin interpolation criterion, using every legal
conductor and the full Q norm. -/
theorem uniformExactBound_iff_mem_closure :
    UniformExactBound ↔ qOne ∈ QFullResidueProjection.closure :=
  ⟨mem_closure_of_uniformExactBound, uniformExactBound_of_mem_closure⟩

/-- The real Mellin bounded-interpolation criterion is sufficient for actual RH.
The only hypothesis is the displayed uniform bound, not a separation provider. -/
theorem riemannHypothesis_of_uniformExactBound (h : UniformExactBound) :
    RiemannHypothesis :=
  QFullResidueProjection.riemannHypothesis_of_qOne_mem_full_closure
    (mem_closure_of_uniformExactBound h)

/-- Conditional research reduction: the classical RH-to-closure provider
remains an explicit external obligation. It is not supplied by this module. -/
theorem uniformExactBound_iff_riemannHypothesis
    (hforward : RiemannHypothesis → qOne ∈ QFullResidueProjection.closure) :
    UniformExactBound ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_uniformExactBound,
    fun h => uniformExactBound_of_mem_closure (hforward h)⟩

/-- The closed minimum-norm interpolants converge strongly, retaining the
complete squared-error identity. These minimizers lie in the closed span;
the witnesses in UniformExactBound lie in the algebraic legal span. -/
theorem exists_closed_interpolants_tendsto (h : UniformExactBound) :
    ∃ v : ℕ → QHilbert,
      (∀ N, v N ∈ QFullResidueProjection.closure ∧
        ∀ k ≤ N, qMellin (v N) (node k : ℂ) = 1 / (node k : ℂ)) ∧
      Tendsto v atTop (𝓝 qOne) ∧
      ∀ N, ‖qOne - v N‖ ^ 2 = 1 - ‖v N‖ ^ 2 := by
  obtain ⟨C, hC⟩ := h
  have hb : ∀ N, ∃ f : QHilbert, f ∈ QFullResidueProjection.closure ∧
      (∀ k ≤ N, sample k f = sample k qOne) ∧ ‖f‖ ^ 2 ≤ C := by
    intro N
    obtain ⟨f, hf, hnorm⟩ := hC (N + 1)
    have hobs := (feasible_iff_samples (N + 1) f).mp hf
    exact ⟨f, QFullResidueProjection.legalSpan.le_topologicalClosure hobs.1,
      fun k hk => hobs.2 k (by omega), hnorm⟩
  obtain ⟨v, hv, ht, he⟩ :=
    Analysis.BoundedInterpolation.exists_exact_heads_tendsto_of_bounded
      QFullResidueProjection.closure
      QFullResidueProjection.legalSpan.isClosed_topologicalClosure
      sample sample_separates qOne C hb
  refine ⟨v, ?_, ht, ?_⟩
  · intro N
    refine ⟨(hv N).1, fun k hk => ?_⟩
    rw [← qMellin_one _ (node_halfPlane k)]
    exact (sample_eq_iff_mellin_eq k (v N) qOne).mp ((hv N).2 k hk)
  · intro N
    simpa only [qOne_norm_sq] using he N

end RiemannResearch.RH.QRealMellinInterpolation
