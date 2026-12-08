/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.ParetoPrimePeriodPalmObstruction
import RiemannResearch.RH.QResidueMeshNorm
import RiemannResearch.RH.NearbyDilationGram
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Quantitative physical norm of the actual residue generator

For the actual Pareto image of the conductor-d residue, this module keeps the
exact inverse-square-to-Pareto measure correction before estimating it.
Writing C = log (2 pi) - Euler's constant, every positive integer d satisfies

    1/d <= C - d * norm(actualPrimeGenerator d)^2
        <= (zetaTwo + 2 + log d)/d.

In particular d * norm(actualPrimeGenerator d)^2 tends to C. Primality is not
needed for this physical identity or its estimate; the prime-stage span
identification is supplied by ParetoPrimePeriodPalmObstruction. The critical-line
Mellin unit-mass theorem remains the exact Plancherel result in that module.
This does not assert the higher-order fixed-zero feature asymptotic.

The proof uses QResidueMeshNorm.defect_bounds and the exact signed correction
in ZetaTwoParetoTransfer.toPareto_norm_sq_exact. The correction is split at d;
the finite head is harmonic and the complete tail telescopes.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.RH.Pareto
open ZetaTwoProbability ZetaTwoHilbert ZetaTwoParetoTransfer ArithmeticCumulative

def residueLawLossTerm (d n : ℕ) : ℝ :=
  residueFraction d n ^ 2 / ((n : ℝ)^2 * ((n : ℝ) + 1))

theorem residueLawLossTerm_nonneg (d n : ℕ) : 0 ≤ residueLawLossTerm d n := by
  unfold residueLawLossTerm
  positivity

theorem residueLawLossTerm_eq (d n : ℕ) :
    residueLawLossTerm d n =
      zetaTwo * ((positiveQWeight n / ((n : ℝ) + 1)) *
        (qSequence (qResidue d) n)^2) := by
  rw [qSequence_qResidue]
  by_cases hn : n = 0
  · subst n
    simp [residueLawLossTerm, positiveQWeight]
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    unfold residueLawLossTerm positiveQWeight
    field_simp [hnR, zetaTwo_pos.ne']

theorem residueLawLossTerm_summable (d : ℕ) :
    Summable (residueLawLossTerm d) := by
  exact ((normCorrection_summable (qResidue d)).mul_left zetaTwo).congr
    (fun n => (residueLawLossTerm_eq d n).symm)

theorem residueLawLossTerm_tsum (d : ℕ) :
    (∑' n, residueLawLossTerm d n) = zetaTwo * normCorrection (qResidue d) := by
  simp_rw [residueLawLossTerm_eq]
  rw [tsum_mul_left]
  rfl

theorem actualPrimeGenerator_norm_sq_law_loss (d : ℕ) :
    ‖actualPrimeGenerator d‖^2 =
      zetaTwo * ‖qResidue d‖^2 - ∑' n, residueLawLossTerm d n := by
  rw [residueLawLossTerm_tsum]
  exact toPareto_norm_sq_exact (qResidue d)

theorem residueLawLossTerm_head_le (d : ℕ) (hd : 0 < d) :
    (∑ n ∈ Finset.range d, residueLawLossTerm d n) ≤
      (harmonic d : ℝ) / (d : ℝ)^2 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  calc
    _ ≤ ∑ n ∈ Finset.range d, (1 / ((n : ℝ)+1)) / (d : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hn0 : n = 0
      · subst n
        simp [residueLawLossTerm, residueFraction]
      · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        apply le_of_eq
        simp only [residueLawLossTerm, residueFraction, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
        field_simp [hdR, hnR, hn1]
    _ = _ := by
      rw [← Finset.sum_div]
      congr 1
      simp [harmonic, one_div]

theorem residueLawLossTerm_tail_le (d n : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    residueLawLossTerm d n ≤ (1 / (d : ℝ)) * positiveWeight n := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hd.trans_le hdn
  have hdnR : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hg0 : 0 ≤ residueFraction d n := by unfold residueFraction; positivity
  have hg1 : residueFraction d n ≤ 1 := by
    unfold residueFraction
    apply (div_le_one hdR).mpr
    exact_mod_cast (Nat.mod_lt n hd).le
  have hg : residueFraction d n ^ 2 ≤ 1 := by nlinarith
  calc
    _ ≤ 1 / ((n : ℝ)^2 * ((n : ℝ)+1)) :=
      div_le_div_of_nonneg_right hg (by positivity)
    _ = (1 / (n : ℝ)) * positiveWeight n := by
      unfold positiveWeight
      field_simp [hnR.ne']
    _ ≤ (1 / (d : ℝ)) * positiveWeight n :=
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hdR hdnR)
        (positiveWeight_nonneg n)

theorem residueLawLossTerm_tsum_le (d : ℕ) (hd : 0 < d) :
    (∑' n, residueLawLossTerm d n) ≤ ((harmonic d : ℝ) + 1) / (d : ℝ)^2 := by
  have ht : (∑' n, residueLawLossTerm d (n+d)) ≤ 1 / (d : ℝ)^2 := by
    calc
      _ ≤ ∑' n : ℕ, (1 / (d : ℝ)) * positiveWeight (n+d) :=
        ((summable_nat_add_iff d).mpr (residueLawLossTerm_summable d)).tsum_le_tsum
          (fun n => residueLawLossTerm_tail_le d (n+d) hd (Nat.le_add_left d n))
          (((summable_nat_add_iff d).mpr positiveWeight_summable).mul_left _)
      _ = _ := by
        rw [tsum_mul_left, positiveWeight_tail_tsum d hd]
        ring
  have he := (residueLawLossTerm_summable d).sum_add_tsum_nat_add d
  have hh := residueLawLossTerm_head_le d hd
  rw [← he]
  calc
    _ ≤ (harmonic d : ℝ) / (d : ℝ)^2 + 1 / (d : ℝ)^2 := add_le_add hh ht
    _ = _ := by ring

/-- Exact inverse-square quadrature defect plus the complete positive change-of-law loss. -/
theorem actualPrimeGenerator_scaled_norm_defect (d : ℕ) (hd : 0 < d) :
    (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant) -
        (d : ℝ) * ‖actualPrimeGenerator d‖^2 =
      QResidueMeshNorm.defect d / (d : ℝ) +
        (d : ℝ) * ∑' n, residueLawLossTerm d n := by
  rw [actualPrimeGenerator_norm_sq_law_loss]
  unfold QResidueMeshNorm.defect
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hdR]
  <;> ring

/-- Explicit quantitative normalization for every positive period. -/
theorem actualPrimeGenerator_scaled_norm_bounds (d : ℕ) (hd : 0 < d) :
    1 / (d : ℝ) ≤
        (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant) -
          (d : ℝ) * ‖actualPrimeGenerator d‖^2 ∧
    (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant) -
        (d : ℝ) * ‖actualPrimeGenerator d‖^2 ≤
      (zetaTwo + 2 + Real.log (d : ℝ)) / (d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [actualPrimeGenerator_scaled_norm_defect d hd]
  constructor
  · exact le_add_of_le_of_nonneg
      (div_le_div_of_nonneg_right (QResidueMeshNorm.defect_bounds d hd).1 hdR.le)
      (mul_nonneg hdR.le (tsum_nonneg fun n => residueLawLossTerm_nonneg d n))
  · calc
      _ ≤ zetaTwo / (d : ℝ) +
          (d : ℝ) * (((harmonic d : ℝ) + 1) / (d : ℝ)^2) :=
        add_le_add
          (div_le_div_of_nonneg_right (QResidueMeshNorm.defect_bounds d hd).2 hdR.le)
          (mul_le_mul_of_nonneg_left (residueLawLossTerm_tsum_le d hd) hdR.le)
      _ = (zetaTwo + (harmonic d : ℝ) + 1) / (d : ℝ) := by
        field_simp [hdR.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [harmonic_le_one_add_log d]) hdR.le

theorem actualPrimeGenerator_scaled_norm_tendsto :
    Tendsto (fun d : ℕ => (d : ℝ) * ‖actualPrimeGenerator d‖^2) atTop
      (𝓝 (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant)) := by
  let C := Real.log (2 * Real.pi) - Real.eulerMascheroniConstant
  have hup : Tendsto
      (fun d : ℕ => (zetaTwo + 2 + Real.log (d : ℝ)) / (d : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
    have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hconst : Tendsto (fun d : ℕ => (zetaTwo + 2) / (d : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_div, add_zero, Function.comp_def, id_eq] using hconst.add hlog
  have hdef : Tendsto (fun d : ℕ => C - (d : ℝ)*‖actualPrimeGenerator d‖^2)
      atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hup
    · filter_upwards [eventually_gt_atTop 0] with d hd
      exact (by positivity : 0 ≤ 1 / (d : ℝ)).trans
        (actualPrimeGenerator_scaled_norm_bounds d hd).1
    · filter_upwards [eventually_gt_atTop 0] with d hd
      exact (actualPrimeGenerator_scaled_norm_bounds d hd).2
  have h := (tendsto_const_nhds (x := C)).sub hdef
  simpa only [sub_sub_cancel, sub_zero] using h

end RiemannResearch.RH.Pareto
