/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.UniformMellinRelocation
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Exact relocation discrepancy along actual zero ordinates

Use the prime Haar law as in ConsecutiveRatioOrbitLaw, here on all prime
coordinates. The cutoff T stays fixed while the ordinate varies.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate CompactGaugeOrbitLaw

local instance relocationTorusMeasurable : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance relocationTorusBorel : BorelSpace PrimeTorus := ⟨rfl⟩

theorem dense_actual_prime_phases :
    Dense {z : PrimeTorus | ∃ (H : ℝ) (i : Copies H), phasePoint (copyOrdinate H i) = z} := by
  rw [dense_iff_inter_open]
  intro U hu hn
  by_contra he
  have hnone (H : ℝ) (i : Copies H) : phasePoint (copyOrdinate H i) ∉ U := by
    intro hi
    exact he ⟨_, hi, H, i, rfl⟩
  have hz : (fun H => (empiricalProbability H : Measure PrimeTorus) U) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_count_pos] with H hH
    rw [empiricalProbability_eq_raw _ hH, rawEmpiricalMeasure, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hnpre : phasePoint (i.1.val.im) ∉ U := hnone H i
    rw [Measure.smul_apply, Measure.dirac_apply' _ hu.measurableSet,
      Set.indicator_of_notMem hnpre, smul_zero]
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_primeHaar hu
  rw [Filter.liminf_congr hz, Filter.liminf_const] at hlim
  have : Measure.IsMulLeftInvariant (primeHaar : Measure PrimeTorus) := by
    constructor
    intro x
    exact congrArg ProbabilityMeasure.toMeasure (primeHaar_translation x)
  have : (primeHaar : Measure PrimeTorus).IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := (primeHaar : Measure PrimeTorus))
      Set.univ isCompact_univ (by simp)
  exact (hu.measure_pos (primeHaar : Measure PrimeTorus) hn).not_ge hlim

end RiemannResearch.Analysis.ActualInfinitePrimeTorus

namespace RiemannResearch.Analysis.TwinFreeMellinSupport
open Finset ActualInfinitePrimeTorus ActualZeroOrdinate CompactGaugeOrbitLaw MontgomeryPrimeTrace

private def atPrime (z : PrimeTorus) (p : ℕ) : ℂ :=
  if hp : p.Prime then (z ⟨p,hp⟩ : ℂ) else 0

private def contrast (T : ℝ) (z : PrimeTorus) : ℂ :=
  ∑ p ∈ range (⌊T⌋₊+1), ((movedWeight p / Real.log T : ℝ) : ℂ) *
    (atPrime z (move p) - atPrime z p)

private theorem continuous_contrast (T : ℝ) : Continuous (contrast T) := by
  have hc (p : ℕ) : Continuous (fun z => atPrime z p) := by
    by_cases hp : p.Prime
    · simp only [atPrime, dif_pos hp]
      exact continuous_subtype_val.comp (continuous_apply _)
    · simp only [atPrime, dif_neg hp]
      exact continuous_const
  exact continuous_finsetSum _ fun p _ => continuous_const.mul ((hc _).sub (hc _))

private def signs : PrimeTorus :=
  fun p => if ((p:ℕ)+2).Prime then -1 else 1

private theorem peak {T : ℝ} (ht : 1 < T) :
    ‖contrast T signs‖ = 2 * movedMass T := by
  have he : contrast T signs = ((2 * movedMass T : ℝ) : ℂ) := by
    rw [contrast, movedMass, movedSum, Finset.sum_div, mul_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime ∧ (p+2).Prime
    · have hd := destination hp.1
      simp [atPrime, signs, hp.1, hp.2, hd.1, hd.2.1]
      ring
    · simp [movedWeight, hp]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (by norm_num) (div_nonneg (movedSum_nonneg _) (Real.log_pos ht).le)

def unfoldHeight (T t : ℝ) : ℝ := t * Real.log T / (2 * Real.pi)

private theorem norm_contrast {T : ℝ} (ht : 1 < T) (t : ℝ) :
    ‖relocated T (unfoldHeight T t) - primeOnlyKernel T (unfoldHeight T t)‖ =
      ‖contrast T (phasePoint t)‖ := by
  let c := Complex.exp (((-(t * Real.log T)/2 : ℝ) : ℂ) * Complex.I)
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hh (p : ℕ) (hp : p.Prime) :
      centeredLogPhase T (unfoldHeight T t) p = c * atPrime (phasePoint t) p := by
    have hl := Real.log_pos ht
    have he : 2 * Real.pi * unfoldHeight T t * (Real.log p / Real.log T - 1/2) =
        -(t * Real.log T)/2 + Real.log p * t := by
      unfold unfoldHeight
      field_simp
      ring
    rw [centeredLogPhase, he, Complex.ofReal_add, add_mul, Complex.exp_add,
      atPrime, dif_pos hp]
    change _ = c * (Circle.exp (Real.log (p : ℝ) * t) : ℂ)
    rw [Circle.coe_exp]
  have he : relocated T (unfoldHeight T t) - primeOnlyKernel T (unfoldHeight T t) =
      c * contrast T (phasePoint t) := by
    rw [signed_difference, contrast, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · rw [hh p hp, hh _ (destination hp).1, ← mul_sub, mul_left_comm]
    · simp [movedWeight, hp]
  rw [he, norm_mul, hc, one_mul]

theorem approach_on_ordinates {T b : ℝ} (ht : 1 < T) (hb : b < 2 * movedMass T) :
    ∃ (H : ℝ) (i : Copies H),
      b < ‖relocated T (unfoldHeight T (copyOrdinate H i)) -
          primeOnlyKernel T (unfoldHeight T (copyOrdinate H i))‖ := by
  have hu : IsOpen {z | b < ‖contrast T z‖} :=
    isOpen_lt continuous_const (continuous_contrast T).norm
  have hn : {z | b < ‖contrast T z‖}.Nonempty := ⟨signs, by
    change b < ‖contrast T signs‖
    rwa [peak ht]⟩
  obtain ⟨z,hz,H,i,rfl⟩ := dense_iff_inter_open.mp dense_actual_prime_phases _ hu hn
  refine ⟨H,i,?_⟩
  rw [norm_contrast ht]
  exact hz

theorem exact_supremum {T : ℝ} (ht : 1 < T) :
    IsLUB (Set.range fun g => ‖relocated T g - primeOnlyKernel T g‖) (2 * movedMass T) := by
  constructor
  · rintro _ ⟨g,rfl⟩
    exact uniform_bound ht g
  · intro b hb
    by_contra! h
    obtain ⟨H,i,hi⟩ := approach_on_ordinates ht h
    exact (not_le_of_gt hi) (hb ⟨unfoldHeight T (copyOrdinate H i),rfl⟩)

end RiemannResearch.Analysis.TwinFreeMellinSupport
