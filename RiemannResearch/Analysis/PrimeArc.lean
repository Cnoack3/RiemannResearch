import Mathlib.Tactic.FunProp
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix control of the prime-pair spectrum near frequency zero

Source: RH edition, Periodic centering of the prime-pair spectrum, p. i.
Use angular frequency. P is the prefix sum of the centered coefficients,
possibly after translating the annulus. The prefix bound is explicit.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeArc
open OrdinateLagPhase

def signal (P : ℕ → ℂ) (n : ℕ) (u : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n, (P (k+1) - P k) * phase u k

theorem exact_parts (P : ℕ → ℂ) (n : ℕ) (u : ℝ) :
    signal P n u = P n * phase u n - P 0 * phase u 0 +
    ∑ k ∈ Finset.range n, P (k+1) * (phase u k - phase u (k+1 : ℕ)) := by
  unfold signal
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem arc_pointwise (P : ℕ → ℂ) (n : ℕ) (u : ℝ) {M : ℝ} (h₀ : P 0 = 0)
    (hp : ∀ k ≤ n, ‖P k‖ ≤ M) :
    ‖signal P n u‖ ≤ M * (1 + n * |u|) := by
  rw [exact_parts, h₀, zero_mul, sub_zero]
  refine (norm_add_le _ _).trans ?_
  have hn : ‖P n * phase u n‖ ≤ M := by rw [norm_mul, norm_phase, mul_one]; exact hp n le_rfl
  have hs : ‖∑ k ∈ Finset.range n, P (k+1) * (phase u k - phase u (k+1 : ℕ))‖ ≤
      ∑ _k ∈ Finset.range n, M * |u| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro k hk
    have h := hp (k+1) (Finset.mem_range.mp hk)
    have hM := (norm_nonneg _).trans h
    rw [norm_mul]
    apply mul_le_mul h _ (norm_nonneg _) hM
    refine (phase_norm_sub_le _ _ _).trans ?_
    rw [Nat.cast_add, Nat.cast_one, show (k : ℝ) - (k + 1) = -1 by ring]; simp
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  linarith

theorem arc_energy (P : ℕ → ℂ) (n : ℕ) {M R : ℝ} (h₀ : P 0 = 0)
    (hp : ∀ k ≤ n, ‖P k‖ ≤ M) (hr : 0 ≤ R) :
    (∫ u in -R..R, ‖signal P n u‖ ^ 2) ≤
      2 * R * (M * (1 + n * R))^2 := by
  have hc : Continuous (fun u : ℝ => ‖signal P n u‖ ^ 2) := by
    unfold signal phase
    fun_prop
  have hm : 0 ≤ M := (norm_nonneg _).trans (hp 0 (Nat.zero_le _))
  calc
    _ ≤ ∫ _u in -R..R, (M * (1 + n * R))^2 := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      intro u hu
      have ha := abs_le.mpr hu
      exact pow_le_pow_left₀ (norm_nonneg _) ((arc_pointwise P n u h₀ hp).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))) hm)) 2
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- info: 'RiemannResearch.Analysis.PrimeArc.arc_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arc_energy

end RiemannResearch.Analysis.PrimeArc
