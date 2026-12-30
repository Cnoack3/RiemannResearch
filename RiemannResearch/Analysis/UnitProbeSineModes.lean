import RiemannResearch.Analysis.UnitProbeFiniteRank
import RiemannResearch.Analysis.UnitProbeFredholmMinors
import RiemannResearch.Analysis.UnitProbeFredholmEnergy
import RiemannResearch.Analysis.UnitProbeWeightedFredholm
import RiemannResearch.Analysis.UnitProbeMarkedCells
import RiemannResearch.Analysis.UnitProbeDeficit
import RiemannResearch.Analysis.SineWindowClustering
import RiemannResearch.Probability.SinePalmWindowLaw
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

/-!
# Passing from reproducing sine modes to the Fredholm product

Source: user-provided argument for the unit sine Fredholm target.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.SineModes
open RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint
open VoidAverage
variable {s : Finset Center} (D : SineModes s)

theorem partial_bound (F : Finset ℕ) (x y : ℝ) : ‖D.partialKernel F x y‖ ≤ 1 := by
  have h : ∑ i ∈ F, ‖D.v i y * D.v i x‖ ≤
      ∑ i ∈ F, (D.v i x ^ 2 + D.v i y ^ 2) / 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (D.v i x - D.v i y), sq_nonneg (D.v i x + D.v i y)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h
  exact (norm_sum_le _ _).trans (h.trans (by linarith [D.part_norm F x, D.part_norm F y]))

private def detBound (k : ℕ) :=
  ∑ σ : Equiv.Perm (Fin k), ‖(↑(Equiv.Perm.sign σ : ℤ) : ℝ)‖

theorem ranked_bound (F : Finset ℕ) (k : ℕ) (z : Fin k → ℝ) :
    ‖D.ranked F k z‖ ≤ detBound k * ∏ i, symbol s (z i) := by
  have hp : 0 ≤ ∏ i, symbol s (z i) := Finset.prod_nonneg fun _ _ => symbol_nonneg s _
  rw [ranked, norm_mul, Real.norm_of_nonneg hp, Matrix.det_apply']
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) hp
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [norm_mul, norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ =>
      D.partial_bound F (z (σ i)) (z i)))

theorem pointwise {k : ℕ} (z : Fin k → ℝ) :
    Tendsto (fun F => D.ranked F k z) atTop (𝓝 (weightedGram s k z)) := by
  have hm : Tendsto (fun F => D.sectionGram F z) atTop (𝓝 (sineGram z)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have h : Tendsto (fun F : Finset ℕ => ∑ a ∈ F, D.v a (z i) * D.v a (z j)) atTop
        (𝓝 (S (z i - z j))) := D.kernel _ _
    refine h.congr fun F => ?_
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact ((continuous_id.matrix_det.tendsto _).comp hm).mul_const _

theorem minor_limit (k : ℕ) :
    Tendsto (fun F => signedMinor D.eigen F k) atTop (𝓝 (fredholmTerm s k)) := by
  have hi : Integrable (fun z : Fin k → ℝ => ∏ i, symbol s (z i)) :=
    Integrable.fintype_prod (f := fun _ : Fin k => symbol s)
      (μ := fun _ => volume) (fun _ => symbol_int s)
  have ht : Tendsto (fun F => ∫ z, D.ranked F k z) atTop
      (𝓝 (∫ z, weightedGram s k z)) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun z => detBound k * ∏ i, symbol s (z i))
      (Eventually.of_forall fun F => (D.finite_rank_mass F k).1.aestronglyMeasurable)
      (Eventually.of_forall fun F => ae_of_all _ (D.ranked_bound F k))
      (hi.const_mul _) (ae_of_all _ D.pointwise)
  refine (ht.const_mul ((-1 : ℝ)^k / k.factorial)).congr fun F => ?_
  rw [(D.finite_rank_mass F k).2, signedMinor]
  have h : (0 : ℝ) < k.factorial := by positivity
  field_simp

def toMinorData : MinorData s where
  w := D.density
  int := D.density_int
  nonneg := fun _ _ => sq_nonneg _
  normalized := D.unit
  resolution := ae_of_all _ D.diagonal
  minors := D.minor_limit

def toBandData (sine : SineProcessExists) : BandData sine s :=
  D.toMinorData.toBandData sine

theorem spectral_product (sine : SineProcessExists) :
    HasProd (fun i => 1 - D.eigen i) (sineTest sine s) :=
  (D.toBandData sine).product_eq

theorem kernel_trace : (∑' i, D.eigen i ^ 2) = sineTraceTwo s :=
  D.toMinorData.second

include D in
theorem energy_bounds (sine : SineProcessExists) (hs : s.Nonempty) :
    0 < Real.exp (-(s.card : ℝ)) * (Real.exp (deficitTwo s / 2) - 1) ∧
    Real.exp (-(s.card : ℝ)) * (Real.exp (deficitTwo s / 2) - 1) ≤
      sineTest sine s - baseline s ^ 2 ∧
    sineTest sine s - baseline s ^ 2 ≤
      Real.exp (-(s.card : ℝ)) * (Real.exp ((s.card : ℝ) - moment s 1) - 1) :=
  D.toMinorData.enclosure sine hs

end RiemannResearch.Analysis.UnitProbe.SineModes

end
