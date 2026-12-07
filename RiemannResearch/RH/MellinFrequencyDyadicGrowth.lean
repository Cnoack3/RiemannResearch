import RiemannResearch.RH.MellinFrequencyEvaluation
import RiemannResearch.RH.ParetoDyadicDilationGram
import RiemannResearch.RH.CanonicalMobiusFullEnergy
import RiemannResearch.RH.MobiusResidualFirstCoordinate
import Mathlib.Data.Nat.Log

/-!
# A logarithmic lower bound for the legal Mellin diagonal

Source: the user's geometric probe argument. Rank n contains conductors
through n + 1. The probes use conductors at most 2 ^ k, including the undilated
conductor-two atom as their first member.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.RH.Pareto.MellinFrequency
open CoefficientStabilization

private theorem first_atom_physical_bound (j : ℕ) :
    |hilbertSequence (residueAtom 0) j| ≤ 1 / 2 := by
  rw [residueAtom, normalizedResidueHilbert_sequence]
  change |((j % 2 : ℕ) : ℝ) / 2| ≤ 1 / 2
  have h : j % 2 ≤ 1 := by omega
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem dyadicDilation_atom_mem {k n : ℕ} (hkn : 2 ^ k ≤ n + 1) (i : Fin k) :
    dyadicDilation (residueAtom 0) i.val ∈ finiteSpace n := by
  let m := 2 ^ i.val
  have h : m * 2 ≤ n + 1 := by
    change 2 ^ i.val * 2 ≤ n + 1
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt).trans hkn
  change (1 / Real.sqrt (m : ℝ)) • hilbertDilation m (by dsimp [m]; positivity) (residueAtom 0) ∈ _
  rw [hilbertDilation_residueAtom]
  apply Submodule.smul_mem
  apply Submodule.sub_mem <;> apply Submodule.smul_mem <;>
    apply normalizedResidueHilbert_mem_finiteSpace <;> omega

/-- Squared transform of the unnormalized physical conductor-two atom per
unit of the dyadic Bessel bound. -/
def dyadicIntensity (t : ℝ) : ℝ :=
  ‖paretoMellin (residueAtom 0) (criticalPoint t)‖ ^ 2 / dyadicGramBound (1 / 2)

theorem first_atom_gram_pos : 0 < dyadicGramBound (1 / 2) := by
  unfold dyadicGramBound
  exact div_pos (mul_pos (by norm_num) (by linarith [dyadicGramRatio_pos]))
    (sub_pos.mpr dyadicGramRatio_lt_one)

theorem dyadicIntensity_nonneg (t : ℝ) : 0 ≤ dyadicIntensity t :=
  div_nonneg (sq_nonneg _) first_atom_gram_pos.le

theorem dyadicIntensity_pos {t : ℝ} (h : riemannZeta (criticalPoint t) ≠ 0) :
    0 < dyadicIntensity t := by
  unfold dyadicIntensity
  rw [residueAtom_transform]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr
    (mul_ne_zero (div_ne_zero h (criticalPoint_ne_zero t)) (residueSymbol_zero_ne_zero t))))
    first_atom_gram_pos

theorem legal_diagonal_dyadic_lower {k n : ℕ} (hkn : 2 ^ k ≤ n + 1) (t : ℝ) :
    k * dyadicIntensity t ≤ (kernel n t t).re := by
  let f := residueAtom 0
  let v (i : Fin k) := dyadicDilation f i.val
  let z (i : Fin k) := paretoMellin (v i) (criticalPoint t)
  have part (L : ℂ →L[ℝ] ℝ) : (∑ i, (L (z i)) ^ 2) ≤
      dyadicGramBound (1 / 2) * ‖evalVector n t L‖ ^ 2 := by
    have h (i : Fin k) := evalVector_apply n t L (v i) (dyadicDilation_atom_mem hkn i)
    change (∑ i, (L (paretoMellin (v i) (criticalPoint t))) ^ 2) ≤ _
    simp_rw [h]
    exact dyadicDilation_bessel f first_atom_physical_bound k (evalVector n t L)
  have hab (i : Fin k) : (z i).re ^ 2 + (z i).im ^ 2 = ‖paretoMellin f (criticalPoint t)‖ ^ 2 := by
    rw [← paretoMellin_normalizedDilation_norm f (2 ^ i.val) (by positivity) _ (criticalPoint_re t)]
    change (z i).re ^ 2 + (z i).im ^ 2 = ‖z i‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have he : (∑ i, (Complex.reCLM (z i)) ^ 2) + (∑ i, (Complex.imCLM (z i)) ^ 2) =
      (k : ℝ) * ‖paretoMellin f (criticalPoint t)‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    change (∑ i, ((z i).re ^ 2 + (z i).im ^ 2)) = _
    simp [hab]
  have hb := add_le_add (part Complex.reCLM) (part Complex.imCLM)
  rw [he, ← mul_add, ← diagonal_eq_evalVector_norms] at hb
  unfold dyadicIntensity
  rw [← mul_div_assoc, div_le_iff₀ first_atom_gram_pos, mul_comm _ (dyadicGramBound _)]
  exact hb

theorem legal_diagonal_log_lower (n : ℕ) (t : ℝ) :
    (Nat.log 2 (n + 1) : ℝ) * dyadicIntensity t ≤ (kernel n t t).re :=
  legal_diagonal_dyadic_lower (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)) t

end RiemannResearch.RH.Pareto.MellinFrequency

/--
info: 'RiemannResearch.RH.Pareto.MellinFrequency.legal_diagonal_log_lower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Pareto.MellinFrequency.legal_diagonal_log_lower
