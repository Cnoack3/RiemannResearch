import RiemannResearch.Analysis.JacobiFixedCapture
import RiemannResearch.Analysis.JacobiMinorEnergy
import RiemannResearch.Analysis.JacobiMellinArcs
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Fixed-interval Jacobi energy

Source: JacobiFixedCapture.md, final energy argument. Uniform convergence on
one fixed interval determines the normalized energy on that interval.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.JacobiGap

theorem fixed_energy_of_uniform {R : ℕ → ℕ → ℝ} {Q : ℕ → ℕ} {S H : ℝ}
    (h : TendstoUniformlyOn (fun X t => normalizedMajor R Q X t)
      (fun t => (S : ℂ) * dyadicProfile t) atTop (Set.Icc (-H) H)) :
    Tendsto (fun X => scaledArc X (R X) (majorSet X (Q X)) H) atTop
      (𝓝 (∫ t in Set.Icc (-H) H, ‖(S : ℂ) * dyadicProfile t‖ ^ 2)) := by
  let g := fun t => (S : ℂ) * dyadicProfile t
  have hg : Integrable (fun t => ‖g t‖ ^ 2) := by
    by_cases hS : S = 0
    · simp [g, hS]
    by_contra hh
    have he : (∫ t, ‖g t‖ ^ 2) = 3 * Real.pi * S ^ 2 := profile_energy S
    rw [integral_undef hh] at he
    exact (by positivity : 0 < 3 * Real.pi * S ^ 2).ne he
  have hE (X : ℕ) : scaledArc X (R X) (majorSet X (Q X)) H =
      ∫ t in Set.Icc (-H) H, ‖normalizedMajor R Q X t‖ ^ 2 := by
    simp only [normalizedMajor, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, integral_const_mul, scaledArc, arcEnergy]
  simp_rw [hE]
  apply tendsto_integral_filter_of_dominated_convergence (fun t => 2 * (‖g t‖ ^ 2 + 1))
  · refine Eventually.of_forall fun X => ?_
    have hf : Continuous (normalizedMajor R Q X) :=
      continuous_const.mul (arc_continuous X (R X) (majorSet X (Q X)))
    exact (hf.norm.pow 2).aestronglyMeasurable
  · filter_upwards [h _ (Metric.dist_mem_uniformity (one_pos : (0 : ℝ) < 1))]
      with X hX
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hd : dist (g t) (normalizedMajor R Q X t) < 1 := hX t ht
    have htri := dist_triangle (normalizedMajor R Q X t) (g t) 0
    rw [dist_zero_right, dist_comm, dist_zero_right] at htri
    have hbound : ‖normalizedMajor R Q X t‖ ≤ 1 + ‖g t‖ :=
      htri.trans (add_le_add hd.le le_rfl)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    change ‖‖normalizedMajor R Q X t‖ ^ 2‖ ≤ 2 * (‖g t‖ ^ 2 + 1)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hs, sq_nonneg (‖g t‖ - 1)]
  · have hi : IntegrableOn (fun _ => (1 : ℝ)) (Set.Icc (-H) H) :=
      continuous_const.integrableOn_Icc
    exact (hg.integrableOn.add hi).const_mul 2
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (h.tendsto_at ht).norm.pow 2

run_cmd do
  for ax in (← Lean.collectAxioms ``fixed_energy_of_uniform) do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected transitive axiom {ax} for fixed_energy_of_uniform"

end RiemannResearch.Analysis.JacobiGap
end
