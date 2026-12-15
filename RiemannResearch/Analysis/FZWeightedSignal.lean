import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroTailLayerCake
import RiemannResearch.Analysis.FZExteriorMass
import RiemannResearch.Analysis.MontgomeryCauchyGram
import RiemannResearch.Analysis.MontgomeryLocalMass
import Mathlib.Tactic

/-!
# Tilted ordinate sums as functions of the frequency

The second moment below is an integral over frequency. Its saving comes
from keeping the full Cauchy row estimate after integer dilation.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate MontgomeryPoisson MontgomeryLocalMass

def markFreq (T : ℝ) (k : ℤ) (i : Copies T) : ℝ := 2 * π * k * copyOrdinate T i

def markSignal (T c : ℝ) (k : ℤ) (α : ℝ) :=
  signal (markFreq T k) (fun i => (tilt T c i : ℂ)) α

def markEnergy (T c : ℝ) (k : ℤ) (α : ℝ) :=
  Real.exp (-2 * |α|) * ‖markSignal T c k α‖^2

theorem markEnergy_integrable (T c : ℝ) (k : ℤ) : Integrable (markEnergy T c k) := by
  exact (finite_gram_integrable (markFreq T k) (fun i => (tilt T c i : ℂ))).re

theorem markFreq_weight_le {k : ℤ} (hk : k ≠ 0) (T : ℝ) (i j : Copies T) :
    cauchyWeight (markFreq T k i - markFreq T k j) ≤
      cauchyWeight (copyOrdinate T i - copyOrdinate T j) := by
  have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hp : 1 ≤ |2 * π * (k : ℝ)| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hk'
  unfold cauchyWeight markFreq
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  apply add_le_add_right
  rw [← mul_sub, ← sq_abs, ← sq_abs (2 * π * (k : ℝ) * _), abs_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) hp) _

theorem markEnergy_integral {c : ℝ} (hc : 0 ≤ c) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℤ, k ≠ 0 →
      ∫ α, markEnergy T c k α ≤ B * Real.log T ^ 2 * T * Real.exp (c * Real.log T) := by
  obtain ⟨C, hC, hrow⟩ := exists_actual_cauchy_row_bound
  refine ⟨2*C, by positivity, ?_⟩
  have hn := eventually_count_le_log_of_lt (c := 1) (by
    rw [div_lt_iff₀ (by positivity)]
    linarith [Real.pi_gt_three])
  filter_upwards [eventually_ge_atTop (3 : ℝ), hn] with T hT hN
  intro k hk
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hr : ∀ i, (∑ j, cauchyWeight (markFreq T k i - markFreq T k j)) ≤
      2 * C * Real.log T := by
    intro i
    refine (Finset.sum_le_sum (fun j _ => markFreq_weight_le hk T i j)).trans
      ((hrow T ht.le _).trans ?_)
    have hu : T + 3 ≤ T * T := by nlinarith
    have hh := Real.log_le_log (by positivity) hu
    rw [Real.log_mul ht.ne' ht.ne'] at hh
    exact (mul_le_mul_of_nonneg_left hh hC.le).trans_eq (by ring)
  refine (weighted_signal_energy_le_of_rows _ (fun i => (tilt T c i : ℂ)) _ hr).trans ?_
  have hw : (∑ i, ‖(tilt T c i : ℂ)‖^2) ≤ (1 * T * Real.log T) * Real.exp (c * Real.log T) := by
    apply le_trans (b := ∑ _ : Copies T, Real.exp (c * Real.log T))
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, tilt, sq, ← Real.exp_add, Real.exp_le_exp,
        ← mul_add]
      apply mul_le_of_le_one_right (by positivity)
      change |i.1.1.re - 1 / 2| + |i.1.1.re - 1 / 2| ≤ 1
      linarith [displacement_lt_half i.1.2]
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_copies]
      exact mul_le_mul_of_nonneg_right hN (Real.exp_nonneg _)
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)

/-- info: 'RiemannResearch.Analysis.FZInterval.markEnergy_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms markEnergy_integral

end RiemannResearch.Analysis.FZInterval
