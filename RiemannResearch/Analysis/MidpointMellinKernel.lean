import RiemannResearch.Analysis.FiniteOscillatoryKernel
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Midpoint demodulation of the finite Mellin kernel

For a cell with midpoint `c`, multiplying its frequency-`u-v` integral by
the frequency-`u` phase at `-c` leaves the frequency-`-v` integral and an
explicit, signed, even cosine integral. Its cubic cell error is uniform in
both endpoints and retains the resonant case `u = v`. The right vertical
prime sum uses `v = log n` with coefficient `Λ(n)/n²`.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.ZeroOrdinate
open OrdinateLagPhase

private theorem integral_phase (a b w : ℝ) :
    (∫ t in a..b, phase w t) = finitePhaseKernel a b w := by
  rw [← integral_phase_eq_finitePhaseKernel]
  apply intervalIntegral.integral_congr
  intro t _
  unfold phase
  congr 1
  push_cast
  ring

private theorem phase_center_add (w t c : ℝ) :
    phase w (t + c) = phase w c * phase w t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_cancel_center (u v c : ℝ) :
    phase u (-c) * phase (u - v) c = phase (-v) c := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_pair (w t : ℝ) :
    phase w t + phase w (-t) = 2 * (Real.cos (w * t) : ℂ) := by
  unfold phase
  rw [show w * -t = -(w * t) by ring]
  rw [mul_comm Complex.I, mul_comm Complex.I]
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private theorem symmetric_phase_integral (w r : ℝ) :
    (∫ t in (-r)..r, phase w t) = ((∫ t in (-r)..r, Real.cos (w * t) : ℝ) : ℂ) := by
  have hfun : Continuous (phase w) := by unfold phase; fun_prop
  have hfunneg : Continuous (fun t : ℝ => phase w (-t)) := by unfold phase; fun_prop
  have hneg : (∫ t in (-r)..r, phase w (-t)) = ∫ t in (-r)..r, phase w t := by
    simpa only [neg_neg] using
      intervalIntegral.integral_comp_neg (a := -r) (b := r) (phase w)
  have hadd : (∫ t in (-r)..r, phase w t + phase w (-t)) =
      2 * (∫ t in (-r)..r, phase w t) := by
    rw [intervalIntegral.integral_add (hfun.intervalIntegrable ..)
      (hfunneg.intervalIntegrable ..), hneg]
    ring
  have hcos : (∫ t in (-r)..r, phase w t + phase w (-t)) =
      2 * ((∫ t in (-r)..r, Real.cos (w * t) : ℝ) : ℂ) := by
    simp_rw [phase_pair]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (hadd.symm.trans hcos)

/-- Midpoint factorization, also at zero frequency and on a degenerate cell. -/
theorem finitePhaseKernel_centered (c r w : ℝ) :
    finitePhaseKernel (c - r) (c + r) w =
      phase w c * ((∫ t in (-r)..r, Real.cos (w * t) : ℝ) : ℂ) := by
  calc
    _ = ∫ t in (-r)..r, phase w (t + c) := by
      rw [intervalIntegral.integral_comp_add_right, integral_phase]
      congr 1 <;> ring
    _ = _ := by
      simp_rw [phase_center_add]
      rw [intervalIntegral.integral_const_mul, symmetric_phase_integral]

/-- The signed cell correction is real after removal of its carrier phase. -/
theorem demodulated_cell_sub_eq {a b : ℝ} (u v : ℝ) :
    let c := (a + b) / 2
    let r := (b - a) / 2
    phase u (-c) * finitePhaseKernel a b (u - v) - finitePhaseKernel a b (-v) =
      phase (-v) c * ((∫ t in (-r)..r, Real.cos ((u - v) * t) - Real.cos (v * t) : ℝ) : ℂ) := by
  dsimp only
  let c : ℝ := (a + b) / 2
  let r : ℝ := (b - a) / 2
  have ha : c - r = a := by dsimp [c,r]; ring
  have hb : c + r = b := by dsimp [c,r]; ring
  have hk (w : ℝ) := finitePhaseKernel_centered c r w
  rw [ha,hb] at hk
  change phase u (-c) * finitePhaseKernel a b (u - v) - finitePhaseKernel a b (-v) =
    phase (-v) c * ((∫ t in (-r)..r, Real.cos ((u - v) * t) - Real.cos (v * t) : ℝ) : ℂ)
  rw [hk, hk, ← mul_assoc, phase_cancel_center, ← mul_sub]
  have h₁ : Continuous (fun t : ℝ => Real.cos ((u - v) * t)) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => Real.cos (v * t)) := by fun_prop
  simp only [neg_mul, Real.cos_neg]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
    Complex.ofReal_sub]

private theorem cos_difference_bound (u v t : ℝ) :
    |Real.cos ((u - v) * t) - Real.cos (v * t)| ≤ |u * (u - 2 * v)| / 2 * t ^ 2 := by
  have h₁ : (u - v) * t + v * t = u * t := by ring
  have h₂ : (u - v) * t - v * t = (u - 2 * v) * t := by ring
  calc
    _ = 2 * |Real.sin (u * t / 2)| * |Real.sin ((u - 2 * v) * t / 2)| := by
      rw [Real.cos_sub_cos, h₁, h₂, abs_mul, abs_mul]
      norm_num
    _ ≤ 2 * |u * t / 2| * |(u - 2 * v) * t / 2| :=
      mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num))
        Real.abs_sin_le_abs (abs_nonneg _) (by positivity)
    _ = |2 * (u * t / 2) * ((u - 2 * v) * t / 2)| := by rw [abs_mul, abs_mul]; norm_num
    _ = _ := by
      rw [show 2 * (u * t / 2) * ((u - 2 * v) * t / 2) = (u * (u - 2 * v) / 2) * t ^ 2 by ring,
        abs_mul, abs_of_nonneg (sq_nonneg t), abs_div]
      norm_num

/-- The midpoint cell error is cubic in its length, including the resonance. -/
theorem norm_demodulated_cell_sub_le {a b : ℝ} (hab : a ≤ b) (u v : ℝ) :
    ‖phase u (-((a + b) / 2)) * finitePhaseKernel a b (u - v) - finitePhaseKernel a b (-v)‖ ≤
      |u * (u - 2 * v)| * (b - a) ^ 3 / 24 := by
  rw [demodulated_cell_sub_eq u v, norm_mul, norm_phase, one_mul,
    ← intervalIntegral.integral_ofReal]
  let r := (b - a) / 2
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hab) (by norm_num)
  have hg : Continuous (fun t : ℝ => |u * (u - 2 * v)| / 2 * t ^ 2) := by fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun t : ℝ => ((Real.cos ((u - v) * t) - Real.cos (v * t) : ℝ) : ℂ))
    (g := fun t : ℝ => |u * (u - 2 * v)| / 2 * t ^ 2) (show - r ≤ r by linarith)
    (Filter.Eventually.of_forall fun t _ => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using cos_difference_bound u v t)
    (hg.intervalIntegrable ..)
  refine h.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  dsimp [r]
  ring

/-- The finite kernel is exactly additive over adjacent heights. -/
theorem finitePhaseKernel_add_adjacent (a b d w : ℝ) :
    finitePhaseKernel a b w + finitePhaseKernel b d w = finitePhaseKernel a d w := by
  by_cases hw : w = 0
  · simp only [finitePhaseKernel, if_pos hw]
    push_cast
    ring
  · simp only [finitePhaseKernel, if_neg hw]
    ring

/-- Sum of frequency-`u-v` kernels with the midpoint carrier removed cellwise. -/
def demodulatedKernel (e : ℕ → ℝ) (m : ℕ) (u v : ℝ) : ℂ :=
  ∑ j ∈ Finset.range m, phase u (-((e j + e (j + 1)) / 2)) *
    finitePhaseKernel (e j) (e (j + 1)) (u - v)

theorem finitePhaseKernel_partition (e : ℕ → ℝ) (m : ℕ) (w : ℝ) :
    ∑ j ∈ Finset.range m, finitePhaseKernel (e j) (e (j + 1)) w =
      finitePhaseKernel (e 0) (e m) w := by
  induction m with
  | zero => simp [finitePhaseKernel]
  | succ m ih => rw [Finset.sum_range_succ, ih, finitePhaseKernel_add_adjacent]

/-- Exact signed recombination. No cell or off-diagonal term is discarded. -/
theorem demodulatedKernel_sub_eq (e : ℕ → ℝ) (m : ℕ) (u v : ℝ) :
    demodulatedKernel e m u v - finitePhaseKernel (e 0) (e m) (-v) =
      ∑ j ∈ Finset.range m, phase (-v) ((e j + e (j + 1)) / 2) *
        ((∫ t in (-((e (j + 1) - e j) / 2))..((e (j + 1) - e j) / 2),
          Real.cos ((u - v) * t) - Real.cos (v * t) : ℝ) : ℂ) := by
  rw [demodulatedKernel, ← finitePhaseKernel_partition e m (-v), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => demodulated_cell_sub_eq u v

/-- On cells of width at most `2h`, the recombination error is quadratic in `h`. -/
theorem norm_demodulatedKernel_sub_le (e : ℕ → ℝ) (m : ℕ) {h : ℝ}
    (hmesh : ∀ j < m, 0 ≤ e (j + 1) - e j ∧ e (j + 1) - e j ≤ 2 * h) (u v : ℝ) :
    ‖demodulatedKernel e m u v - finitePhaseKernel (e 0) (e m) (-v)‖ ≤
      |u * (u - 2 * v)| / 6 * h ^ 2 * (e m - e 0) := by
  let c := |u * (u - 2 * v)| / 6 * h ^ 2
  have hspan (k : ℕ) : ∑ j ∈ Finset.range k, (e (j + 1) - e j) = e k - e 0 := by
    induction k with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [demodulatedKernel, ← finitePhaseKernel_partition e m (-v), ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range m, c * (e (j + 1) - e j) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨h₀,h₁⟩ := hmesh j (Finset.mem_range.mp hj)
      refine (norm_demodulated_cell_sub_le (sub_nonneg.mp h₀) u v).trans ?_
      have hsq := pow_le_pow_left₀ h₀ h₁ 2
      have hcube := mul_le_mul_of_nonneg_right hsq h₀
      have hcoeff := mul_le_mul_of_nonneg_left hcube (abs_nonneg (u * (u - 2 * v)))
      dsimp [c]
      linarith only [hcoeff]
    _ = _ := by rw [← Finset.mul_sum, hspan m]
end RiemannResearch.Analysis.ZeroOrdinate
