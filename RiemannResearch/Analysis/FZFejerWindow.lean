import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FZActualPrimitive
import RiemannResearch.Analysis.FZCircleWindows
import RiemannResearch.Analysis.FZExteriorMass
import RiemannResearch.Analysis.FZMetricBand
import RiemannResearch.Analysis.FZTiltedKernel
import RiemannResearch.Analysis.FZWeightedSignal
import RiemannResearch.Analysis.MontgomeryCauchyGram
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Tactic

/-!
# A Fejér bound uniform in the center of the short arc

A square of the ordinary circle packet detects the target cell. The
tilt stays in the positive coefficients. Only the diagonal requires the
total mass, so the nonconstant modes can each cost one grid height.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate MontgomeryPoisson

theorem cell_mode_re {L x z : ℝ} {j : ℕ} (hj : 3 * (j : ℝ) ≤ L)
    (hx : L * |offset x z| ≤ 1 / 2) : 1 / 2 ≤ (mode x 0 z j).re := by
  have he : wave j (x-z) = wave j (offset x z) := by
    rw [← wave_fract _ (x-z), ← wave_fract _ (offset x z),
      show offset x z = x-z-⌊x-z+1/2⌋ by unfold offset Int.fract; ring,
      Int.fract_sub_intCast]
  have hw : mode x 0 z j = Complex.exp (↑(2 * π * (j : ℝ) * offset x z) * Complex.I) := by
    rw [mode, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, he, wave, fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [hw, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, ← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π * (j : ℝ))]
  have ht := (mul_le_mul_of_nonneg_right hj (abs_nonneg (offset x z))).trans hx
  linarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]

theorem cell_packet_bound {L w : ℝ} {n : ℕ} (hL : 3 * (n : ℝ) ≤ L)
    (hw : 0 ≤ w) (x z : ℝ) :
    (n : ℝ)^2 * cell L x z w ≤ 4 * (w * ‖packet n x 0 z‖^2) := by
  unfold cell
  split
  · rename_i hx
    have hr : (n : ℝ) * (1 / 2) ≤ ‖packet n x 0 z‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [packet, Complex.re_sum]
      calc
        _ = ∑ _j ∈ Finset.range n, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun j hj => cell_mode_re ?_ hx
          exact (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Finset.mem_range.mp hj).le) (by norm_num)).trans hL
    have hb := pow_le_pow_left₀ (by positivity) hr 2
    linarith only [mul_le_mul_of_nonneg_left hb hw]
  · rw [mul_zero]
    positivity

theorem packet_sq_modes (n : ℕ) (x z : ℝ) :
    ‖packet n x 0 z‖^2 = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (mode x 0 z ((j : ℤ) - k)).re := by
  rw [Finset.sum_comm]
  have h := congrArg Complex.re (Complex.mul_conj (packet n x 0 z)).symm
  simpa only [Complex.normSq_eq_norm_sq, Complex.ofReal_re, packet, map_sum,
    Finset.sum_mul, Finset.mul_sum, mode_conj, neg_zero, mode_add, sub_eq_add_neg,
    Complex.re_sum] using h

def markedMode (α T c z : ℝ) (k : ℤ) :=
  ∑ i : Copies T, tilt T c i * (mode (point α T i) 0 z k).re

theorem markedMode_le (α T c z : ℝ) (k : ℤ) :
    markedMode α T c z k ≤ ‖markSignal T c k α‖ := by
  have h : markedMode α T c z k = (markSignal T c k α * wave (-k) z).re := by
    rw [markedMode, markSignal, signal, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.re_ofReal_mul, mode_shift, mul_assoc]
    have hp : mode (point α T i) 0 0 k = ZeroOrdinate.phase α (markFreq T k i) := by
      rw [mode, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, sub_zero,
        point, wave_fract, wave, fourier_coe_apply, ZeroOrdinate.phase, markFreq]
      congr 1
      push_cast
      ring
    rw [hp]
  have hw : ‖wave (-k) z‖ = 1 := by
    rw [wave, fourier_coe_apply, Complex.norm_exp]
    simp
  rw [h]
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, hw, mul_one])

theorem packet_expand (n : ℕ) (α T c z : ℝ) :
    (∑ i : Copies T, tilt T c i * ‖packet n (point α T i) 0 z‖^2) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, markedMode α T c z ((j : ℤ) - k) := by
  simp_rw [packet_sq_modes, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem goodBand_cells {α c A L : ℝ} {n : ℕ} (hn : 0 < n)
    (hL : 3 * (n : ℝ) ≤ L) (hB : GoodBand α c n)
    (hA : ∑ i, tilt (gridHeight n) c i ≤ A * gridHeight n * Real.log (gridHeight n))
    (z : ℝ) :
    ∑ i : Copies (gridHeight n), cell L (point α (gridHeight n) i) z (tilt (gridHeight n) c i) ≤
      4 * (8*A+1) * gridHeight n := by
  let U := gridHeight n
  have hu : 0 < U := Real.exp_pos _
  have hl : Real.log U = 8 * n := Real.log_exp _
  have hrow (j : ℕ) (hj : j ∈ Finset.range n) :
      (∑ k ∈ Finset.range n, markedMode α U c z ((j : ℤ) - k)) ≤ (8*A+1) * n * U := by
    let M := ∑ i, tilt U c i
    have hm : M ≤ A * U * (8*n) := by rw [← hl]; exact hA
    calc
      _ ≤ ∑ k ∈ Finset.range n, ((if j = k then M else 0) + U) := by
        refine Finset.sum_le_sum fun k hk => ?_
        by_cases h : j = k
        · subst k
          rw [if_pos rfl, sub_self]
          have h0 : markedMode α U c z 0 = M := by simp only [markedMode, mode_zero,
            Complex.one_re, mul_one, M]
          rw [h0]
          exact le_add_of_nonneg_right hu.le
        · rw [if_neg h, zero_add]
          exact (markedMode_le _ _ _ _ _).trans (hB j hj k hk h)
      _ = M + (n : ℝ) * U := by
        simp [Finset.sum_add_distrib, hj]
      _ ≤ _ := by linarith only [hm]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ)^2 by positivity)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ =>
    cell_packet_bound (w := tilt (gridHeight n) c i) hL (Real.exp_nonneg _) _ _).trans ?_
  rw [← Finset.mul_sum, packet_expand]
  have hs := Finset.sum_le_card_nsmul (Finset.range n) _ _ hrow
  rw [Finset.card_range, nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by unfold U; ring)

/-- info: 'RiemannResearch.Analysis.FZInterval.goodBand_cells' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goodBand_cells

end RiemannResearch.Analysis.FZInterval
