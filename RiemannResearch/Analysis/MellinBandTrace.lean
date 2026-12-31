import RiemannResearch.Analysis.MellinBandDefs
import RiemannResearch.Analysis.PoissonWindowMesh
import RiemannResearch.Analysis.XiOverlapKernel
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.XiPoissonJoint
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Averaging traces over a compact frequency interval

The Poisson observation at scale one gives a summable bound for every
frequency. This justifies the interchange for signed continuous cutoffs,
retaining analytic multiplicities throughout.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight MontgomeryPositiveGap PoissonWindow XiOverlap

private def envelope (t : ℝ) (ρ : NontrivialZero) :=
  2 * ((zeroMult ρ.val : ℝ) * (1 / (1 + (ρ.val.im - t) ^ 2)))

theorem summable_poisson_band (rh : RiemannHypothesis) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    Summable (fun ρ : NontrivialZero =>
      (zeroMult ρ.val : ℝ) * (1 / (1 + (L * (ρ.val.im - t)) ^ 2))) := by
  let T := Real.exp (2 * Real.pi * L)
  have hT : 1 < T := Real.one_lt_exp_iff.mpr (by positivity)
  have he : unfoldingScale T = L := by
    unfold unfoldingScale T
    rw [Real.log_exp]
    field_simp
  have h := (observation rh hT t (anchor 1 zero_le_one)).summable
  simpa only [actual, anchor, Probe.test, K, one_pow, zero_sub, neg_sq, one_mul, he] using h

private lemma sum_envelope (rh : RiemannHypothesis) (t : ℝ) :
    Summable (envelope t) := by
  have h := summable_poisson_band rh one_pos t
  simp only [one_mul] at h
  exact h.mul_left 2

private lemma pulse_bound (u t : ℝ) (ρ : NontrivialZero) :
    ‖(zeroMult ρ.val : ℝ) * pulse u (ρ.val.im - t)‖ ≤ envelope t ρ := by
  have hp : 0 ≤ envelope t ρ := by unfold envelope; positivity
  have he : (zeroMult ρ.val : ℝ) * pulse u (ρ.val.im - t) =
      envelope t ρ * Real.cos (u * (ρ.val.im - t)) := by
    unfold envelope pulse
    ring
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (Real.abs_cos_le_one _)

private lemma average_entry (h : ℝ → ℝ) (L t : ℝ) (ρ : NontrivialZero) :
    (∫ b in (0 : ℝ)..1, h b * ((zeroMult ρ.val : ℝ) * pulse (b * L) (ρ.val.im - t))) =
      (zeroMult ρ.val : ℝ) * (2 * spectrum h (L * (ρ.val.im - t)) / (1 + (ρ.val.im - t) ^ 2)) := by
  have he (b : ℝ) : h b * ((zeroMult ρ.val : ℝ) * pulse (b * L) (ρ.val.im - t)) =
      envelope t ρ * (h b * Real.cos (b * (L * (ρ.val.im - t)))) := by
    unfold envelope pulse
    rw [mul_assoc b]
    ring
  simp_rw [he, intervalIntegral.integral_const_mul]
  unfold envelope spectrum
  ring

theorem hasSum_average_trace (rh : RiemannHypothesis) (h : ℝ → ℝ) (hc : Continuous h) (L t : ℝ) :
    IntervalIntegrable (fun b => h b * traceAt (b * L) t) volume 0 1 ∧
    HasSum (fun ρ : NontrivialZero => (zeroMult ρ.val : ℝ) *
        (2 * spectrum h (L * (ρ.val.im - t)) / (1 + (ρ.val.im - t) ^ 2)))
      (∫ b in (0 : ℝ)..1, h b * traceAt (b * L) t) := by
  let F (ρ : NontrivialZero) (b : ℝ) :=
    (zeroMult ρ.val : ℝ) * pulse (b * L) (ρ.val.im - t)
  have hF (ρ : NontrivialZero) : Continuous (F ρ) := by
    unfold F pulse
    fun_prop (disch := positivity)
  have hB (ρ : NontrivialZero) (b : ℝ) : ‖F ρ b‖ ≤ envelope t ρ :=
    pulse_bound _ _ _
  have hs := sum_envelope rh t
  constructor
  · exact (hc.mul (continuous_tsum hF hs hB)).intervalIntegrable _ _
  have ha : HasSum (fun ρ => ∫ b in (0 : ℝ)..1, h b * F ρ b)
      (∫ b in (0 : ℝ)..1, h b * traceAt (b * L) t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun ρ b => h b * F ρ b) (f := fun b => h b * traceAt (b * L) t)
      (fun ρ b => ‖h b‖ * envelope t ρ)
    · exact fun ρ => (hc.mul (hF ρ)).aestronglyMeasurable
    · intro ρ
      exact ae_of_all _ fun b _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB ρ b) (norm_nonneg _)
    · exact ae_of_all _ fun b _ => hs.mul_left _
    · simp_rw [tsum_mul_left]
      exact (hc.norm.mul continuous_const).intervalIntegrable _ _
    · exact ae_of_all _ fun b _ =>
        ((hs.of_norm_bounded fun ρ => hB ρ b).hasSum.mul_left (h b))
  have he : (fun ρ => ∫ b in (0 : ℝ)..1, h b * F ρ b) =
      (fun ρ : NontrivialZero => (zeroMult ρ.val : ℝ) *
        (2 * spectrum h (L * (ρ.val.im - t)) / (1 + (ρ.val.im - t) ^ 2))) :=
    funext fun ρ => average_entry h L t ρ
  rwa [← he]

theorem average_trace (rh : RiemannHypothesis) (h : ℝ → ℝ) (hc : Continuous h) (L t : ℝ) :
    IntervalIntegrable (fun b => h b * traceAt (b * L) t) volume 0 1 ∧
    (∫ b in (0 : ℝ)..1, h b * traceAt (b * L) t) =
      ∑' ρ : NontrivialZero, (zeroMult ρ.val : ℝ) *
        (2 * spectrum h (L * (ρ.val.im - t)) / (1 + (ρ.val.im - t) ^ 2)) := by
  obtain ⟨hi,hs⟩ := hasSum_average_trace rh h hc L t
  exact ⟨hi,hs.tsum_eq.symm⟩

end RiemannResearch.Analysis.UnitProbe.MellinSampling
end
