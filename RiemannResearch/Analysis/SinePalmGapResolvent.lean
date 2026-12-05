/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/

import RiemannResearch.Analysis.GapResolvent
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.SineGaussianMoment
import RiemannResearch.Analysis.SinePalmGapBlockSieve
import RiemannResearch.Analysis.SinePalmRankTail
import RiemannResearch.RH.ParetoResiduePalmSineLimit
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# A cubic lower-tail bound from the defining sine–Palm series

In order one the leading integral has diagonal 1 − sinc²(πx). The second
coefficient enters with negative sign and the higher terms are bounded
by their box volumes. This suffices for a finite regularized inverse-square
moment of the first gap under the model law of Theorem 2(iv) in
Arias de Reyna and Rodgers, https://arxiv.org/abs/2311.13441.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.SinePalmGapResolvent
open SinePalmGapBlockSieve ThreePrimeFirstGap SinePalmRankTail
open RiemannResearch.RH.Pareto.ResidueMellin

private theorem coeff_nonneg (q : ℝ) (r : ℕ) :
    0 ≤ palmCoeff (d := 0) q (fun _ => q) r := by
  classical
  unfold palmCoeff
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply integral_nonneg
  intro z
  dsimp only [Pi.zero_apply]
  split_ifs
  · exact (reducedSineKernel_posSemidef z).det_nonneg
  · exact le_rfl

private theorem first_coeff_le {q : ℝ} (hq : 0 ≤ q) :
    palmCoeff (d := 0) q (fun _ => q) 0 ≤ Real.pi ^ 2 / 3 * q ^ 3 := by
  classical
  let b := Set.univ.pi (fun _ : Fin 1 => Ioc 0 q)
  have hb : volume.real b = q := by
    simpa [b, Measure.real] using (Real.volume_pi_Ioc_toReal
      (a := fun _ : Fin 1 => (0 : ℝ)) (b := fun _ : Fin 1 => q) (fun _ => hq))
  let K := Real.pi ^ 2 / 3 * q ^ 2
  have hi : IntegrableOn (fun _ : Fin 1 → ℝ => K) b :=
    integrableOn_const (by simp [b, Real.volume_pi_Ioc])
  refine (le_abs_self _).trans ?_
  unfold palmCoeff
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (μ := volume.restrict b) hi ?_).trans_eq
    (by rw [setIntegral_const, hb, smul_eq_mul]; dsimp [K]; ring)
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with z hz
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (reducedSineKernel_posSemidef z).det_nonneg,
      Matrix.det_fin_one, Matrix.of_apply, reducedSineKernel_diag]
    have hw := hz 0 (mem_univ _)
    calc
      _ ≤ (Real.pi * z 0) ^ 2 / 3 := GaussianGapTests.one_sub_sinc_sq_le _
      _ ≤ (Real.pi * q) ^ 2 / 3 := by
        gcongr
        · exact mul_nonneg Real.pi_pos.le hw.1.le
        · exact hw.2
      _ = _ := by dsimp [K]; ring
  · simp only [norm_zero]; dsimp [K]; positivity

theorem series_le_cubic {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) :
    palmBlockSeries (d := 0) q (fun _ => q) ≤ (Real.pi ^ 2 / 3 + Real.exp 1) * q ^ 3 := by
  let a := palmCoeff (d := 0) q (fun _ => q)
  let f := fun n => (-1 : ℝ) ^ n * a n
  have hs : Summable f := (summable_palmCoeff hq (d := 0) (fun _ => q)).norm.of_norm_bounded
    (fun n => by simp [f, a])
  have hg := (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).mul_left (q ^ 3)
  have hu (n : ℕ) : f (n + 2) ≤ q ^ 3 * (1 ^ n / (n.factorial : ℝ)) := by
    have hv : q ^ (0 + 1 + (n + 2)) ≤ q ^ 3 := by
      rw [show 0 + 1 + (n + 2) = 3 + n by omega, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq h1)
    calc
      _ ≤ |a (n + 2)| := (le_abs_self _).trans_eq (by simp [f, abs_mul, abs_pow])
      _ ≤ q ^ (0 + 1 + (n + 2)) / ((n + 2).factorial : ℝ) := abs_palmCoeff_le hq _ _
      _ ≤ q ^ 3 / (n.factorial : ℝ) := by
        exact div_le_div₀ (by positivity) hv (by positivity)
          (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
      _ = _ := by simp [div_eq_mul_inv]
  have ht := Summable.tsum_le_tsum hu ((summable_nat_add_iff 2).mpr hs) hg.summable
  rw [hg.tsum_eq, ← Real.exp_eq_exp_ℝ] at ht
  change (∑' n, f n) ≤ _
  rw [← hs.sum_add_tsum_nat_add 2]
  have hf : (∑ i ∈ Finset.range 2, f i) = a 0 - a 1 := by
    simp [Finset.sum_range_succ, f, sub_eq_add_neg]
  rw [hf]
  have h₀ : a 0 ≤ Real.pi ^ 2 / 3 * q ^ 3 := first_coeff_le hq
  have h₂ : 0 ≤ a 1 := coeff_nonneg q 1
  linarith only [ht, h₀, h₂]

theorem model_bdd {P : ProbabilityMeasure (ℕ → ℝ)} (h : GUESpacings P) :
    BddAbove (range (GapResolvent.model (firstPalmLaw P))) := by
  refine ⟨1 + 8 * (Real.pi ^ 2 / 3 + Real.exp 1), ?_⟩
  rintro _ ⟨k, rfl⟩
  apply GapResolvent.model_le_of_cubic _ (by positivity) _ k
  intro q hq h1
  rw [firstPalmLaw_cdf h q hq.le]
  exact series_le_cubic hq.le h1

/-- The regularized model values have a finite limit. -/
theorem model_tendsto {P : ProbabilityMeasure (ℕ → ℝ)} (h : GUESpacings P) :
    Tendsto (GapResolvent.model (firstPalmLaw P)) atTop
      (𝓝 (⨆ k, GapResolvent.model (firstPalmLaw P) k)) :=
  tendsto_atTop_ciSup (GapResolvent.model_mono _) (model_bdd h)

end RiemannResearch.Analysis.SinePalmGapResolvent
