import RiemannResearch.Analysis.PrimeShiftTupleAbel
import RiemannResearch.Analysis.PrimeShiftTupleOccupancy
import RiemannResearch.Analysis.PrimeShiftTupleSeries
import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.Analysis.FMZBalancedBands
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The infinite reversible Fourier wave

Source: user-provided pair-mask argument. The Haar integral here is of the
actual infinite series. The pointwise and integral limits are distinguished.
-/
noncomputable section
open Finset Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

open MeasureTheory AddCircle
local notation "μ" => (@AddCircle.haarAddCircle 1 inferInstance)

def infiniteWave (σ : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑' j : ℕ, (coefficient σ j : ℂ) * fourier (j : ℤ) x

def energy (σ : ℝ) : ℝ := ∫ x, ‖infiniteWave σ x‖ ^ 2 ∂μ

theorem coeff_nonneg (σ : ℝ) (j : ℕ) : 0 ≤ coefficient σ j :=
  mul_nonneg (bounded_range j).1 (pow_nonneg (Real.exp_pos _).le j)

theorem coeff_sum {σ : ℝ} (hs : 0 < σ) : Summable (coefficient σ) :=
  damped_summable bounded_range (half_pos hs)

theorem term_norm (σ : ℝ) (x : AddCircle (1 : ℝ)) (j : ℕ) :
    ‖(coefficient σ j : ℂ) * fourier (j : ℤ) x‖ = coefficient σ j := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (coeff_nonneg σ j)]
  simp [Circle.norm_coe]

theorem wave_limit {σ : ℝ} (hs : 0 < σ) (x : AddCircle (1 : ℝ)) :
    Tendsto (fun J => FMZBands.wave (range J) (coefficient σ) x) atTop
      (𝓝 (infiniteWave σ x)) := by
  have h : Summable (fun j : ℕ => (coefficient σ j : ℂ) * fourier (j : ℤ) x) :=
    Summable.of_norm_bounded (coeff_sum hs) (fun j => (term_norm σ x j).le)
  exact h.hasSum.tendsto_sum_nat

theorem wave_bound {σ : ℝ} (hs : 0 < σ) (J : ℕ) (x : AddCircle (1 : ℝ)) :
    ‖FMZBands.wave (range J) (coefficient σ) x‖ ≤ ∑' j, coefficient σ j := by
  unfold FMZBands.wave
  refine (norm_sum_le _ _).trans ?_
  simp_rw [term_norm]
  exact (coeff_sum hs).sum_le_tsum _ (fun j _ => coeff_nonneg σ j)

theorem wave_integral_limit {σ : ℝ} (hs : 0 < σ) :
    Tendsto (fun J => ∫ x, ‖FMZBands.wave (range J) (coefficient σ) x‖ ^ 2 ∂μ)
      atTop (𝓝 (energy σ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (∑' j, coefficient σ j) ^ 2)
  · intro J
    exact ((FMZBands.continuous_wave _ _).norm.pow 2).aestronglyMeasurable
  · exact integrable_const _
  · intro J
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (wave_bound hs J x) 2
  · filter_upwards with x
    exact (wave_limit hs x).norm.pow 2

theorem energy_eq {σ : ℝ} (hs : 0 < σ) : energy σ = abel square σ := by
  apply tendsto_nhds_unique (wave_integral_limit hs)
  apply (energy_limit hs).congr
  intro J
  rw [FMZBands.parseval,energy_exact]
  refine sum_congr rfl fun j _ => ?_
  have hr : radius (σ / 2) ^ 2 = radius σ := by
    rw [radius,radius,← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [coefficient,mul_pow,← pow_mul,Nat.mul_comm j 2,pow_mul,hr]
  rfl

theorem infinite_energy_iff (rh : RiemannHypothesis) :
    Tendsto energy (𝓝[>] 0) atTop ↔ ∀ N : ℕ, ∃ p > N, Twin p := by
  rw [← divergence_iff rh,← energy_iff rh]
  have he : energy =ᶠ[𝓝[>] 0] abel square := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact energy_eq hσ
  exact tendsto_congr' he

end RiemannResearch.Analysis.PrimeShift.Reversible
