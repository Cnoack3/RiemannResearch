import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite support obstruction to a direct Gaussian grid coupling

A single observed ordinate label selects an entire deterministic path.
The selector may depend arbitrarily on the Gaussian grid. Only the
target increments on the chosen edges must be independent. The bound
also applies after grouping labels with the same path by their total mass.

This finite probability estimate concerns the empirical side of the
prime passage comparison. It does not restrict a coupling of continuous
Haar rewards with Gaussian increments. For context on path quantization
see Dereich and Scheutzow, arXiv:math/0504480, Theorem 1.1.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace RiemannResearch.Analysis.FiniteGaussianGridCoupling

/-- A path tolerance of r allows an increment tolerance of 2r. -/
def cost (v : ℝ≥0) (r : ℝ) : ℝ :=
  4 * r * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹

theorem gaussian_interval_le {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    gaussianReal 0 v (Icc (x - 2 * r) (x + 2 * r)) ≤ ENNReal.ofReal (cost v r) := by
  let b := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  let s := Icc (x - 2 * r) (x + 2 * r)
  have h (y : ℝ) : gaussianPDFReal 0 v y ≤ b := by
    rw [gaussianPDFReal_def]
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hs : volume s < ⊤ := isCompact_Icc.measure_lt_top
  have hc : IntegrableOn (fun _ => b) s volume :=
    integrableOn_const (by first | exact hs.ne | exact hs)
  rw [gaussianReal_apply_eq_integral 0 hv]
  apply ENNReal.ofReal_le_ofReal
  refine (setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn hc
    measurableSet_Icc (fun y _ => h y)).trans ?_
  dsimp only [s]
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
  change (x + 2 * r - (x - 2 * r)) * b ≤ 4 * r * b
  exact le_of_eq (by ring)

variable {Ω ι κ δ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype ι] [Fintype δ]

/-- The target grid is sampled on the same space as the selected path. -/
def success (B : κ → Ω → ℝ) (path : ι → κ → ℝ) (pick : Ω → ι) (r : ℝ) : Set Ω :=
  {ω | ∀ t, |B t ω - path (pick ω) t| ≤ r}

def increment (B : κ → Ω → ℝ) (left right : δ → κ) (e : δ) (ω : Ω) : ℝ :=
  B (right e) ω - B (left e) ω

/-- Each label contributes at most its mass and at most one Gaussian box.
There is no independence requirement on the selection of the label. -/
theorem success_le_mass (B : κ → Ω → ℝ) (path : ι → κ → ℝ) (pick : Ω → ι)
    (left right : δ → κ) {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ e, AEMeasurable (increment B left right e) μ)
    (hl : ∀ e, μ.map (increment B left right e) = gaussianReal 0 v)
    (hi : iIndepFun (increment B left right) μ) :
    μ.real (success B path pick r) ≤
      ∑ i, min (μ.real {ω | pick ω = i}) (cost v r ^ Fintype.card δ) := by
  let G := increment B left right
  let part (i : ι) := success B path pick r ∩ {ω | pick ω = i}
  have cover : success B path pick r ⊆ ⋃ i, part i :=
    fun ω h => mem_iUnion.mpr ⟨pick ω,h,rfl⟩
  refine (measureReal_mono cover).trans ((measureReal_iUnion_fintype_le part).trans ?_)
  refine Finset.sum_le_sum fun i _ => le_min (measureReal_mono inter_subset_right) ?_
  let x (e : δ) := path i (right e) - path i (left e)
  let box (e : δ) := Icc (x e - 2 * r) (x e + 2 * r)
  have sub : part i ⊆ ⋂ e ∈ (Finset.univ : Finset δ), G e ⁻¹' box e := by
    rintro ω ⟨hs,hp⟩
    change pick ω = i at hp
    change ∀ t, |B t ω - path (pick ω) t| ≤ r at hs
    rw [hp] at hs
    refine mem_iInter₂.mpr fun e _ => ?_
    have h₁ := abs_le.mp (hs (left e))
    have h₂ := abs_le.mp (hs (right e))
    change x e - 2 * r ≤ G e ω ∧ G e ω ≤ x e + 2 * r
    dsimp only [x, G, increment]
    constructor <;> linarith
  have hb (e : δ) : μ (G e ⁻¹' box e) ≤ ENNReal.ofReal (cost v r) := by
    unfold G
    rw [← Measure.map_apply_of_aemeasurable (hm e) (show MeasurableSet (box e) from
      measurableSet_Icc), hl e]
    exact gaussian_interval_le hv hr (x e)
  have hz : μ (part i) ≤ ENNReal.ofReal (cost v r) ^ Fintype.card δ := by
    refine (measure_mono sub).trans ?_
    have he := hi.measure_inter_preimage_eq_mul Finset.univ (sets := box)
      (fun _ _ => measurableSet_Icc)
    unfold G
    rw [he]
    exact (Finset.prod_le_prod' (fun e _ => hb e)).trans_eq (by simp)
  have hc : 0 ≤ cost v r := by unfold cost; positivity
  simpa only [Measure.real, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono (by finiteness) hz

/-- Cardinality-only bound for any finite collection of paths. -/
theorem success_le_card (B : κ → Ω → ℝ) (path : ι → κ → ℝ) (pick : Ω → ι)
    (left right : δ → κ) {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ e, AEMeasurable (increment B left right e) μ)
    (hl : ∀ e, μ.map (increment B left right e) = gaussianReal 0 v)
    (hi : iIndepFun (increment B left right) μ) :
    μ.real (success B path pick r) ≤
      (Fintype.card ι : ℝ) * cost v r ^ Fintype.card δ := by
  refine (success_le_mass B path pick left right hv hr hm hl hi).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    min_le_right (μ.real {ω | pick ω = i}) (cost v r ^ Fintype.card δ))).trans_eq (by simp)

/--
info: 'RiemannResearch.Analysis.FiniteGaussianGridCoupling.gaussian_interval_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaussian_interval_le

/--
info: 'RiemannResearch.Analysis.FiniteGaussianGridCoupling.success_le_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms success_le_mass

/--
info: 'RiemannResearch.Analysis.FiniteGaussianGridCoupling.success_le_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms success_le_card

end RiemannResearch.Analysis.FiniteGaussianGridCoupling
