/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TorusOrbitHaar
import RiemannResearch.Analysis.FMZCriticalWiener
import RiemannResearch.Analysis.FMZCriticalSobolev
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZLogCriticalTests
import RiemannResearch.Analysis.FMZSmallFrequencySufficiency
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.PrimeTorusFourierSeries
import RiemannResearch.Analysis.PrimeTorusHaarSpecialization
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Lean.Elab.Tactic.Omega

/-!
# Signed FMZ for continuous Sobolev representatives, uniformly in the translate

Ford, Meng and Zaharescu, Theorem 1 (https://arxiv.org/abs/1511.06814),
motivates the signed statistic and its prime-power coefficient. Here the
reference measure is Haar probability on the translated orbit closure.
The absolute signed residual controls every starting point at once.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate PrimeTorusHaar FMZCriticalSobolev

variable {d : ℕ}

open scoped Classical in
/-- Both signs of a frequency use the same real von Mangoldt multiplier.
The zero frequency is removed before taking a logarithmic resonance. -/
theorem mainMode_vonMangoldt (u : ℝ) :
    mainMode u = if u = 0 then 0 else
      if h : ∃ n : ℕ, |u| = Real.log (n : ℝ) then
        ((-((Λ h.choose : ℝ) / ((2 * Real.pi) * Real.sqrt (h.choose : ℝ))) : ℝ) : ℂ)
      else 0 := by
  by_cases hz : u = 0
  · simp [hz, mainMode, orient]
  have hu : mainMode u = (positiveMain |u| : ℂ) := by simp [mainMode, orient, hz]
  rw [if_neg hz, hu, positiveMain]
  split_ifs with h
  · have hn : 1 < h.choose := by
      have he := h.choose_spec
      have hp := abs_pos.mpr hz
      by_contra! hle
      rcases (by omega : h.choose = 0 ∨ h.choose = 1) with h0 | h1
      · rw [h0, Nat.cast_zero, Real.log_zero] at he
        exact hp.ne' he
      · rw [h1, Nat.cast_one, Real.log_one] at he
        exact hp.ne' he
    rw [rationalLandauMain_eq_vonMangoldt_div_sqrt (by decide) hn]
    simp
  · simp

/-- The signed prime-power bias, synthesized as a continuous function of the translate. -/
def torusBias (α : Fin d → ℝ) (f : C(Torus (Fin d), ℂ)) : C(Torus (Fin d), ℂ) :=
  fourierSeries (fun k => UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ) k *
    mainMode (angularFrequency α k)) id

theorem torusBias_apply (α : Fin d → ℝ) (f : C(Torus (Fin d), ℂ))
    (ha : Summable fun k => ‖UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ) k‖)
    (x : Torus (Fin d)) :
    torusBias α f x = ∑' k, (UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ) k *
      character k x) * mainMode (angularFrequency α k) := by
  let a := UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ)
  have hs : Summable fun k => ‖a k * mainMode (angularFrequency α k)‖ := by
    apply (ha.mul_right (1 / (Real.pi * Real.exp 1))).of_norm_bounded
    intro k
    rw [norm_norm, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_mainMode_le _) (norm_nonneg _)
  rw [torusBias, fourierSeries_apply _ _ hs]
  exact tsum_congr fun k => mul_right_comm _ _ _

/-- Every translated discrepancy has an exact signed residual series. -/
theorem torus_signed_error_eq (α : Fin d → ℝ) (f : C(Torus (Fin d), ℂ))
    (ha : Summable fun k => ‖UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ) k‖)
    (x : Torus (Fin d)) {T : ℝ} (hT : 0 < T) :
    (ActualZeroOrdinate.sum T (fun ρ => f (torusLine α ρ.im + x)) -
      (Ncount 0 T : ℂ) * orbitProjection α x f) / (T : ℂ) - torusBias α f x =
    ∑' k, (UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ) k * character k x) *
      signedMode T (angularFrequency α k) := by
  rw [centered_torusLine_sum α f ha x, torusBias_apply α f ha x]
  apply signedError_eq_tsum hT
  simpa only [norm_mul, norm_character_apply, mul_one] using ha

/-- One fixed critical test, uniformly over the full torus of translates. -/
theorem critical_torus_FMZ_uniform_of_small_frequency_tail (α : Fin d → ℝ)
    (f : C(Torus (Fin d), ℂ))
    (he : Summable (energy (UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ))))
    (hsmall : Tendsto (fun X : ℝ => X * nearZeroMass (angularFrequency α)
      (fun k => ‖UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ) k‖) X) atTop (𝓝 0)) :
    TendstoUniformly (fun (T : ℝ) (x : Torus (Fin d)) =>
      (ActualZeroOrdinate.sum T (fun ρ => f (torusLine α ρ.im + x)) -
        (Ncount 0 T : ℂ) * orbitProjection α x f) / (T : ℂ)) (torusBias α f) atTop := by
  let a := UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ)
  have ha := summable_norm_of_energy he
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (critical_wiener_error_tendsto α a he hsmall).eventually (gt_mem_nhds hε)] with T hT hεT x
  rw [dist_comm, dist_eq_norm_sub, torus_signed_error_eq α f ha x hT]
  have hsum : Summable (fun k => ‖(a k * character k x) *
      signedMode T (angularFrequency α k)‖) := by
    simpa only [norm_mul, norm_character_apply, mul_one] using
      summable_signed_residual (angularFrequency α) a ha hT
  apply (norm_tsum_le_tsum_norm hsum).trans_lt
  simpa only [norm_mul, norm_character_apply, mul_one] using hεT

/-- Signed FMZ on the continuous Sobolev representative. A single threshold
works for all translates, and only active nonconstant modes need a floor. -/
theorem critical_torus_FMZ_uniform (α : Fin d → ℝ) (f : C(Torus (Fin d), ℂ))
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (he : Summable (energy (UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ))))
    (hfloor : ∀ k, UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ) k ≠ 0 →
      angularFrequency α k ≠ 0 → c * Real.exp (-(B * ‖k‖)) ≤ |angularFrequency α k|) :
    TendstoUniformly (fun (T : ℝ) (x : Torus (Fin d)) =>
      (ActualZeroOrdinate.sum T (fun ρ => f (torusLine α ρ.im + x)) -
        (Ncount 0 T : ℂ) * orbitProjection α x f) / (T : ℂ)) (torusBias α f) atTop := by
  apply critical_torus_FMZ_uniform_of_small_frequency_tail α f he
  apply critical_near_tail_of_exponential_floor α _ he (A := B + |Real.log c|)
    (add_nonneg hB (abs_nonneg _))
  intro k hk hu
  exact rescale_exponential_floor hB hc (norm_nonneg k) (hfloor k hk hu)

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.critical_torus_FMZ_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms critical_torus_FMZ_uniform

end RiemannResearch.Analysis.GeneralFrequencyFMZ
