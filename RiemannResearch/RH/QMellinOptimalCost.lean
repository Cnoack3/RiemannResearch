import RiemannResearch.RH.QDyadicMellinInterpolation
import RiemannResearch.RH.QRealMellinInterpolation
import RiemannResearch.RH.QFullResidueProjection
import RiemannResearch.RH.ZetaTwoHilbertSpace
import RiemannResearch.RH.QCovarianceInverse
import RiemannResearch.Analysis.BoundedInterpolation
import RiemannResearch.Analysis.FiniteObservationApproximation
import RiemannResearch.Analysis.FiniteHilbertGramMatrix
import RiemannResearch.Analysis.FiniteHilbertConstraints
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Optimal real Mellin costs in Q

The cost is an infimum over the specified algebraic subspace. Projecting
the sample representers onto its closure gives the exact value. A minimizer
in the closure need not be a finite synthesis. The dyadic right inverse
supplies all ranks used below, including the empty head.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.QRealMellinInterpolation
open ZetaTwoHilbert QCovarianceInverse
open RiemannResearch.Analysis.FiniteHilbertGram
open RiemannResearch.Analysis.FiniteHilbertConstraints

def HasDyadics (V : Submodule ℝ QHilbert) (m : ℕ) : Prop :=
  ∀ i : Fin m, qResidue (dyadic m i) ∈ V

theorem legal_hasDyadics (m : ℕ) : HasDyadics QFullResidueProjection.legalSpan m :=
  fun i => qResidue_legal (dyadic_gt_one m i)

def Matches (m : ℕ) (f : QHilbert) : Prop := ∀ i : Fin m, sample i.val f = target m i

theorem matches_iff (m : ℕ) (f : QHilbert) :
    Matches m f ↔ ∀ k < m, sample k f = sample k qOne := by
  simp only [Matches, target, sample_qOne, Fin.forall_iff]

theorem feasible_iff (m : ℕ) (f : QHilbert) :
    Feasible m f ↔ f ∈ QFullResidueProjection.legalSpan ∧ Matches m f := by
  rw [feasible_iff_samples, matches_iff]

def energies (V : Submodule ℝ QHilbert) (m : ℕ) : Set ℝ :=
  {r | ∃ f : QHilbert, f ∈ V ∧ Matches m f ∧ ‖f‖ ^ 2 = r}

def cost (V : Submodule ℝ QHilbert) (m : ℕ) : ℝ := sInf (energies V m)

variable {V W : Submodule ℝ QHilbert} {m n : ℕ}

theorem energies_nonempty (h : HasDyadics V m) : (energies V m).Nonempty := by
  refine ⟨_, dyadicTrial m, ?_, sample_dyadicCoeffs (target m), rfl⟩
  unfold dyadicTrial qSynthesis
  apply V.sum_mem
  exact fun i _ => V.smul_mem _ (h i)

theorem cost_le {f : QHilbert} (hf : f ∈ V) (hm : Matches m f) :
    cost V m ≤ ‖f‖ ^ 2 := by
  apply csInf_le _ (show ‖f‖ ^ 2 ∈ energies V m from ⟨f,hf,hm,rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨g,_,_,rfl⟩
  exact sq_nonneg _

theorem cost_mono_head (h : HasDyadics V n) (hmn : m ≤ n) :
    cost V m ≤ cost V n := by
  apply le_csInf (energies_nonempty h)
  rintro _ ⟨f,hf,hn,rfl⟩
  exact cost_le hf (fun i => hn ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)

theorem cost_anti_space (h : HasDyadics V m) (hle : V ≤ W) :
    cost W m ≤ cost V m := by
  apply le_csInf (energies_nonempty h)
  rintro _ ⟨f,hf,hm,rfl⟩
  exact cost_le (hle hf) hm

/-- Exact observations can be retained when approximating in the algebraic span. -/
theorem cost_le_closure {f : QHilbert} (hf : f ∈ V.topologicalClosure)
    (hm : Matches m f) : cost V m ≤ ‖f‖ ^ 2 := by
  by_contra! h
  let T : QHilbert →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi (fun i => sample i.val)
  have hc : Continuous (fun g : QHilbert => ‖g‖ ^ 2) := continuous_norm.pow 2
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hc (continuous_const (y := cost V m))) f h
  obtain ⟨g,hg,he,hd⟩ := Analysis.exists_near_with_same_finite_observations V T hf hδ
  have hg' : Matches m g := fun i => (congrFun he i).trans (hm i)
  exact (not_lt_of_ge (cost_le hg hg')) (hball (show g ∈ Metric.ball f δ by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hd))

def sampleVector (k : ℕ) : QHilbert := (InnerProductSpace.toDual ℝ QHilbert).symm (sample k)

theorem sampleVector_inner (k : ℕ) (f : QHilbert) :
    inner ℝ (sampleVector k) f = sample k f := InnerProductSpace.toDual_symm_apply

def projectedRows (U : Submodule ℝ QHilbert) [U.HasOrthogonalProjection] (m : ℕ)
    (i : Fin m) : QHilbert := U.starProjection (sampleVector i.val)

section Projection
variable [V.HasOrthogonalProjection]

theorem projectedRows_inner (i : Fin m) {f : QHilbert} (hf : f ∈ V) :
    inner ℝ (projectedRows V m i) f = sample i.val f := by
  have hmem : sampleVector i.val - V.starProjection (sampleVector i.val) ∈ Vᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have ho := (V.mem_orthogonal _).mp hmem f hf
  rw [real_inner_comm, inner_sub_left, sampleVector_inner] at ho
  exact (sub_eq_zero.mp ho).symm

theorem projectedRows_independent (h : HasDyadics V m) :
    LinearIndependent ℝ (projectedRows V m) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  let b : Fin m → ℝ := fun i => if i = j then 1 else 0
  let f := qSynthesis (dyadic m) (dyadicCoeffs b)
  have hf : f ∈ V := by
    unfold f qSynthesis
    apply V.sum_mem
    exact fun i _ => V.smul_mem _ (h i)
  change Fintype.linearCombination ℝ (projectedRows V m) a = 0 at ha
  have hz : inner ℝ (Fintype.linearCombination ℝ (projectedRows V m) a) f = 0 := by
    rw [ha, inner_zero_left]
  rw [inner_synthesis_left] at hz
  have hr (i : Fin m) : inner ℝ (projectedRows V m i) f = b i :=
    (projectedRows_inner i hf).trans (sample_dyadicCoeffs b i)
  simp_rw [hr] at hz
  simpa [b] using hz

def optimum (h : HasDyadics V m) : QHilbert :=
  minimumVector (projectedRows_independent h) (target m)

theorem optimum_mem (h : HasDyadics V m) : optimum h ∈ V := by
  unfold optimum minimumVector
  rw [Fintype.linearCombination_apply]
  apply V.sum_mem
  intro i _
  exact V.smul_mem _ (V.starProjection_apply_mem _)

theorem optimum_matches (h : HasDyadics V m) : Matches m (optimum h) := by
  intro i
  rw [← projectedRows_inner i (optimum_mem h)]
  exact minimumVector_observation (projectedRows_independent h) (target m) i

theorem optimum_completion (h : HasDyadics V m)
    {f : QHilbert} (hf : f ∈ V) (hm : Matches m f) :
    ‖f‖ ^ 2 = ‖optimum h‖ ^ 2 + ‖f - optimum h‖ ^ 2 :=
  feasible_norm_sq_completion (projectedRows_independent h) (target m) f
    fun i => (projectedRows_inner i hf).trans (hm i)

theorem optimum_value (h : HasDyadics V m) :
    ‖optimum h‖ ^ 2 = dotProduct (target m)
      ((gramMatrix (projectedRows V m))⁻¹.mulVec (target m)) := by
  rw [optimum, minimumVector_norm_sq,
    gramMatrix_inverseSource (projectedRows_independent h), dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

end Projection

theorem HasDyadics.closure (h : HasDyadics V m) :
    HasDyadics V.topologicalClosure m := fun i => V.le_topologicalClosure (h i)

/-- The norm in the closed problem computes the algebraic infimum exactly. -/
theorem cost_eq_optimum (h : HasDyadics V m) :
    cost V m = ‖optimum h.closure‖ ^ 2 := by
  refine le_antisymm (cost_le_closure (optimum_mem h.closure) (optimum_matches h.closure))
    (le_csInf (energies_nonempty h) ?_)
  rintro _ ⟨f,hf,hm,rfl⟩
  rw [optimum_completion h.closure (V.le_topologicalClosure hf) hm]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem cost_inverseGram (h : HasDyadics V m) :
    cost V m = dotProduct (target m)
      ((gramMatrix (projectedRows V.topologicalClosure m))⁻¹.mulVec (target m)) :=
  (cost_eq_optimum h).trans (optimum_value h.closure)

theorem cost_completion (h : HasDyadics V m)
    {f : QHilbert} (hf : f ∈ V.topologicalClosure) (hm : Matches m f) :
    ‖f‖ ^ 2 = cost V m + ‖f - optimum h.closure‖ ^ 2 := by
  rw [cost_eq_optimum h]
  exact optimum_completion h.closure hf hm

theorem cost_increment (hm : HasDyadics V m) (hn : HasDyadics V n) (hmn : m ≤ n) :
    cost V n = cost V m + ‖optimum hn.closure - optimum hm.closure‖ ^ 2 := by
  rw [cost_eq_optimum hn]
  exact cost_completion hm (optimum_mem hn.closure)
    fun i => optimum_matches hn.closure ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩

theorem cost_le_one (hq : qOne ∈ V.topologicalClosure) (m : ℕ) :
    cost V m ≤ 1 := by
  have he : Matches m qOne := (matches_iff m _).mpr fun _ _ => rfl
  simpa only [qOne_norm_sq] using cost_le_closure hq he

theorem optimum_tendsto_of_bdd (h : ∀ n, HasDyadics V n)
    (hb : BddAbove (Set.range (cost V))) :
    Tendsto (fun n => optimum (h n).closure) atTop (𝓝 qOne) := by
  let v : ℕ → QHilbert := fun n => optimum (h n).closure
  have hc : CauchySeq v := by
    apply Analysis.BoundedInterpolation.cauchySeq_of_bounded_exact_energy v (cost V) _ hb
    intro i j hij
    change dist (optimum (h j).closure) (optimum (h i).closure) ^ 2 = _
    rw [dist_eq_norm, cost_increment (h i) (h j) hij, add_sub_cancel_left]
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  have he : w = qOne := by
    apply sample_separates
    funext k
    have ht := ((sample k).continuous.tendsto w).comp hw
    have hev : (fun n => sample k (v n)) =ᶠ[atTop] (fun _ => sample k qOne) := by
      refine eventually_atTop.2 ⟨k + 1, fun n hn => ?_⟩
      exact (matches_iff n _).mp (optimum_matches (h n).closure) k hn
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)
  rw [← he]
  exact hw

theorem cost_bdd_iff (h : ∀ n, HasDyadics V n) :
    BddAbove (Set.range (cost V)) ↔ qOne ∈ V.topologicalClosure := by
  constructor
  · intro hb
    exact V.isClosed_topologicalClosure.mem_of_tendsto (optimum_tendsto_of_bdd h hb)
      (Eventually.of_forall fun n => optimum_mem (h n).closure)
  · intro hq
    refine ⟨1, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact cost_le_one hq n

theorem cost_tendsto_one_iff (h : ∀ n, HasDyadics V n) :
    Tendsto (cost V) atTop (𝓝 1) ↔ qOne ∈ V.topologicalClosure := by
  refine ⟨fun ht => (cost_bdd_iff h).mp ht.bddAbove_range, fun hq => ?_⟩
  have ht := (optimum_tendsto_of_bdd h ((cost_bdd_iff h).mpr hq)).norm.pow 2
  rw [qOne_norm_sq] at ht
  exact ht.congr' (Eventually.of_forall fun n => (cost_eq_optimum (h n)).symm)

theorem cost_tendsto_top_iff (h : ∀ n, HasDyadics V n) :
    Tendsto (cost V) atTop atTop ↔ qOne ∉ V.topologicalClosure := by
  constructor
  · intro ht hq
    obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_atTop 1)).exists
    exact (not_lt_of_ge (cost_le_one hq n)) hn
  · intro hq
    have hm : Monotone (cost V) := fun _ j hij => cost_mono_head (h j) hij
    apply hm.tendsto_atTop_atTop
    intro b
    by_contra! hb
    apply hq
    apply (cost_bdd_iff h).mp
    refine ⟨b, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (hb n).le

def legalCost := cost QFullResidueProjection.legalSpan

theorem legalCost_eq_sInf (m : ℕ) :
    legalCost m = sInf {r | ∃ f : QHilbert, Feasible m f ∧ ‖f‖ ^ 2 = r} := by
  simp only [legalCost, cost, energies, feasible_iff, and_assoc]

theorem legalCost_mono : Monotone legalCost :=
  fun _ j hij => cost_mono_head (legal_hasDyadics j) hij

theorem legalCost_bdd_iff :
    BddAbove (Set.range legalCost) ↔ UniformExactBound :=
  (cost_bdd_iff legal_hasDyadics).trans uniformExactBound_iff_mem_closure.symm

theorem legalCost_tendsto_one_iff :
    Tendsto legalCost atTop (𝓝 1) ↔ UniformExactBound :=
  (cost_tendsto_one_iff legal_hasDyadics).trans uniformExactBound_iff_mem_closure.symm

theorem legalCost_tendsto_top_iff :
    Tendsto legalCost atTop atTop ↔ ¬UniformExactBound :=
  (cost_tendsto_top_iff legal_hasDyadics).trans (not_congr uniformExactBound_iff_mem_closure.symm)

theorem legalCost_dichotomy :
    (Tendsto legalCost atTop (𝓝 1) ∧ ∀ m, legalCost m ≤ 1) ∨
      Tendsto legalCost atTop atTop := by
  by_cases h : UniformExactBound
  · exact Or.inl ⟨legalCost_tendsto_one_iff.mpr h,
      legalCost_mono.ge_of_tendsto (legalCost_tendsto_one_iff.mpr h)⟩
  · exact Or.inr (legalCost_tendsto_top_iff.mpr h)

theorem riemannHypothesis_of_legalCost_bdd (h : BddAbove (Set.range legalCost)) :
    RiemannHypothesis :=
  riemannHypothesis_of_uniformExactBound (legalCost_bdd_iff.mp h)

end RiemannResearch.RH.QRealMellinInterpolation
