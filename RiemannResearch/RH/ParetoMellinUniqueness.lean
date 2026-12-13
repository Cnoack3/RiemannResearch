import RiemannResearch.RH.ParetoMellinFiniteEnergy
import RiemannResearch.RH.ParetoMellinHardyEndpoint
import RiemannResearch.RH.ParetoMellinFunctional
import RiemannResearch.RH.ParetoStepIsometry
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.Analysis.WeightedMellinHardy
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the actual finite-energy Pareto Mellin transform

Source: user-directed real Mellin interpolation research, 15 October 2026.
The proof uses the repository's full finite-energy holomorphy and exact
Hardy-energy identity, followed by Mathlib's analytic identity theorem.
Every infinite cell and the full Hilbert norm are retained.

-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace RiemannResearch.RH.Pareto

/-- At exponent one, the continuous physical energy is the full Pareto norm. -/
theorem complexPhysicalStep_energy_one (f : ThresholdHilbert) :
    WeightedMellin.energy (complexPhysicalStep f) 1 = ‖f‖ ^ 2 := by
  calc
    _ = ∫ x in Ioi (1 : ℝ), hilbertSequence f ⌊x⌋₊ ^ 2 / x ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      have hp : x ^ (-(1 : ℝ) - 1) = 1 / x ^ 2 := by
        norm_num [Real.rpow_neg hx0.le]
      simp only [WeightedMellin.energy, complexPhysicalStep, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, hp]
      ring
    _ = ‖f‖ ^ 2 := (paretoStep_energy_identity _
        (hilbertSequence_square_summable f)).trans (hilbert_norm_weighted_sq f).symm

/-- Vanishing of the physical Mellin transform on its continuity half-plane
forces the actual Hilbert vector to vanish. No injectivity provider is assumed. -/
theorem eq_zero_of_paretoMellin_eq_zero (f : ThresholdHilbert)
    (hzero : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → paretoMellin f s = 0) :
    f = 0 := by
  have henergy := WeightedMellin.hardy_energy_isLUB
    (complexPhysicalStep_finiteEnergy f)
  have hle : WeightedMellin.energy (complexPhysicalStep f) 1 ≤ 0 := by
    apply henergy.2
    rintro v ⟨σ, hσ, rfl⟩
    have hz : ∀ w : ℝ,
        WeightedMellin.transform (complexPhysicalStep f)
          (WeightedMellin.verticalPoint σ w) = 0 := by
      intro w
      rw [complexPhysicalStep_transform]
      apply hzero
      simpa [WeightedMellin.verticalPoint] using hσ
    simp_rw [hz]
    simp
  rw [complexPhysicalStep_energy_one] at hle
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg f]

/-- Equality on the genuine continuity half-plane determines the physical vector. -/
theorem eq_of_paretoMellin_eq (f g : ThresholdHilbert)
    (heq : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → paretoMellin f s = paretoMellin g s) :
    f = g := by
  apply sub_eq_zero.mp
  apply eq_zero_of_paretoMellin_eq_zero (f - g)
  intro s hs
  change paretoMellinContinuous s hs (f - g) = 0
  rw [map_sub]
  change paretoMellin f s - paretoMellin g s = 0
  rw [heq s hs, sub_self]

private theorem mellinUniqueness_halfPlane_convex :
    Convex ℝ {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  intro x hx y hy a b ha hb hab
  change (1 / 2 : ℝ) < (a • x + b • y).re
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hx' : (1 / 2 : ℝ) < x.re := hx
  have hy' : (1 / 2 : ℝ) < y.re := hy
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa [ha0, hb1] using hy'
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hax := mul_pos hapos (sub_pos.mpr hx')
    have hby := mul_nonneg hb (sub_nonneg.mpr hy'.le)
    nlinarith

/-- A sequence of samples accumulating at an interior point determines every
finite-energy physical vector. The nodes must avoid their accumulation point. -/
theorem eq_of_paretoMellin_samples_eq
    (f g : ThresholdHilbert) (s : ℕ → ℂ) (a : ℂ)
    (ha : (1 / 2 : ℝ) < a.re)
    (htend : Tendsto s atTop (𝓝 a)) (hne : ∀ n, s n ≠ a)
    (heq : ∀ n, paretoMellin f (s n) = paretoMellin g (s n)) :
    f = g := by
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] a, paretoMellin f z = paretoMellin g z := by
    rw [frequently_iff_seq_forall]
    refine ⟨s, ?_, heq⟩
    rw [tendsto_nhdsWithin_iff]
    exact ⟨htend, Filter.Eventually.of_forall (fun n => by simpa using hne n)⟩
  have hglobal : EqOn (paretoMellin f) (paretoMellin g)
      {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (paretoMellin_analyticOnNhd f) (paretoMellin_analyticOnNhd g)
      mellinUniqueness_halfPlane_convex.isPreconnected ha hfreq
  exact eq_of_paretoMellin_eq f g (fun z hz => hglobal hz)

end RiemannResearch.RH.Pareto
