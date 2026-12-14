import RiemannResearch.RH.QMellinStrictBudget
import RiemannResearch.RH.QMellinConstrainedGram
import RiemannResearch.RH.QMellinOptimalCost
import RiemannResearch.RH.QDyadicMellinInterpolation
import RiemannResearch.RH.QRealMellinInterpolation
import RiemannResearch.RH.QMellinTransfer
import RiemannResearch.RH.QFullResidueProjection
import RiemannResearch.RH.QPeriodicRationalTail
import RiemannResearch.RH.ZetaTwoCRTReciprocalEnergy
import RiemannResearch.RH.ZetaTwoHilbertSpace
import RiemannResearch.RH.ZetaTwoProbability
import RiemannResearch.RH.QFiniteEnergyBounds
import RiemannResearch.RH.QResidueFirstNormalization
import RiemannResearch.RH.ArithmeticCumulativeBasic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# The sign change for the first real Mellin observation

Source: the user's determinant problem. The period-six synthesis has its
exact first sample at 2 after scaling. A rational progression estimate
covers the entire infinite squared Q norm. Wolfram Language was used to
simplify the two-period expression and Lean proves the rational inequality.
-/

noncomputable section
namespace RiemannResearch.RH.QRealMellinInterpolation
open QFullResidueProjection (conductor stage)
open ZetaTwoProbability ZetaTwoHilbert QFiniteEnergyBounds
open ArithmeticCumulative QMellinTransfer

theorem sample_zero_residue (d : ℕ) (hd : 0 < d) :
    sample 0 (qResidue d) = zetaTwo / 2 * (1 / (d : ℝ) - 1 / (d : ℝ)^2) := by
  have he : (node 0 : ℂ) = 2 := by norm_num [node]
  rw [sample_apply, he, qMellin_residue_zeta d hd 2 (by norm_num) (by norm_num),
    ← zetaTwo_eq_riemannZeta, Complex.cpow_neg, Complex.cpow_ofNat]
  rw [← Complex.ofReal_re (zetaTwo / 2 * (1 / (d : ℝ) - 1 / (d : ℝ)^2))]
  push_cast
  simp only [one_div]

def firstPair : QHilbert := qResidue 2 + qResidue 3

theorem firstPair_sequence (n : ℕ) :
    qSequence firstPair n = residueFraction 2 n + residueFraction 3 n := by
  change qSequenceLinear (qResidue 2 + qResidue 3) n = _
  rw [map_add, Pi.add_apply]
  change qSequence (qResidue 2) n + qSequence (qResidue 3) n = _
  rw [qSequence_qResidue, qSequence_qResidue]

theorem firstPair_complete_bound :
    ‖firstPair‖ ^ 2 ≤ (4726531 / 4802490 : ℝ) / zetaTwo := by
  have hb (n : ℕ) : |qSequence firstPair n| ≤ 2 := by
    rw [firstPair_sequence, residueFraction, residueFraction]
    have ha : ((n % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast Nat.mod_lt n (by decide : 0 < 2)
    have hc : ((n % 3 : ℕ) : ℝ) < 3 := by exact_mod_cast Nat.mod_lt n (by decide : 0 < 3)
    rw [abs_of_nonneg (by positivity)]
    norm_num
    linarith
  have hp (n : ℕ) : qSequence firstPair (n + 6) = qSequence firstPair n := by
    simp only [firstPair_sequence, residueFraction,
      show (n+6) % 2 = n % 2 by omega, show (n+6) % 3 = n % 3 by omega]
  have h := periodic_qEnergy_two_head_upper 6 (by decide) (qSequence firstPair) hb hp
  rw [← qNorm_eq_inversePowerMean] at h
  simp_rw [firstPair_sequence] at h
  norm_num [Fin.sum_univ_succ, residueFraction] at h
  exact h

def firstExact : QHilbert := (36 / (17 * zetaTwo) : ℝ) • firstPair

theorem firstExact_matches : Matches 1 firstExact := by
  intro i
  have hi : i.val = 0 := by omega
  rw [target, hi, firstExact, map_smul, smul_eq_mul, firstPair, map_add,
    sample_zero_residue _ (by decide), sample_zero_residue _ (by decide)]
  norm_num [node]
  field_simp [zetaTwo_pos.ne']
  ring

theorem firstExact_norm_lt : ‖firstExact‖ ^ 2 < 199 / 200 := by
  have hz := zetaTwo_pos
  rw [firstExact, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left firstPair_complete_bound (sq_nonneg _)) ?_
  have hc := pow_lt_pow_left₀ zetaTwo_rational_bounds.1 (by norm_num) (by decide : 3 ≠ 0)
  field_simp
  nlinarith only [hc]

theorem first_matrixCost_lt {n : ℕ} (hn : 2 ≤ n) :
    matrixCost (conductor n) 1 < 199 / 200 := by
  have h2 : qResidue 2 ∈ stage n := Submodule.subset_span ⟨⟨0,by omega⟩, rfl⟩
  have h3 : qResidue 3 ∈ stage n := Submodule.subset_span ⟨⟨1,by omega⟩, rfl⟩
  have hf : firstExact ∈ stage n := (stage n).smul_mem _ ((stage n).add_mem h2 h3)
  rw [stage_matrixCost (show 2 ^ 1 ≤ n + 1 by omega)]
  exact lt_of_le_of_lt (cost_le hf firstExact_matches) firstExact_norm_lt

theorem first_budgetDet_pos {n : ℕ} (hn : 2 ≤ n) : 0 < budgetDet n 1 :=
  (budgetDet_pos_iff (by omega)).mpr ((first_matrixCost_lt hn).trans (by norm_num))

theorem one_conductor_cost : matrixCost (conductor 1) 1 = 3 / zetaTwo ^ 2 := by
  have hd : conductor 1 = dyadic 1 := by
    funext i
    simp [conductor, dyadic]
  have hv : dyadicTrial 1 = (4 / zetaTwo : ℝ) • qResidue 2 := by
    have hc := dyadicCoeffs_unique (target 1) (fun _ => 4 / zetaTwo) (by
      intro i
      have hi : i.val = 0 := by omega
      simp only [QCovarianceInverse.qSynthesis, Fin.sum_univ_one, hi, dyadic,
        Fin.val_zero, zero_add, pow_one, map_smul, smul_eq_mul, target]
      rw [sample_zero_residue _ (by decide)]
      norm_num [node]
      field_simp [zetaTwo_pos.ne'])
    rw [dyadicTrial, ← hc]
    simp [QCovarianceInverse.qSynthesis, dyadic]
  rw [hd, dyadic_matrixCost, hv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    QResidueFirstNormalization.qResidue_two_norm_sq]
  ring

theorem first_budgetDet_iff {n : ℕ} (hn : 0 < n) :
    0 < budgetDet n 1 ↔ 2 ≤ n := by
  refine ⟨fun h => ?_, first_budgetDet_pos⟩
  by_contra! hsmall
  have he : n = 1 := by omega
  subst n
  have hc := (budgetDet_pos_iff (by decide : 2 ^ 1 ≤ 1 + 1)).mp h
  rw [one_conductor_cost, div_lt_iff₀ (sq_pos_of_pos zetaTwo_pos)] at hc
  nlinarith [zetaTwo_rational_bounds.2, zetaTwo_pos]

end RiemannResearch.RH.QRealMellinInterpolation
