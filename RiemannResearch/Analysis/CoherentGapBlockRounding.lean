import RiemannResearch.Analysis.InverseLogAnchoredGapTests
import RiemannResearch.Analysis.ActualPrimeGapBlocks
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.CriticalOrdinateLag
import RiemannResearch.Analysis.CriticalGapBlockRounding
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coherent rounding on top of arbitrary gap frequencies

Source: the Compact Orbit inverse-log harmonic question. Keep the signed
phase of the rounding error. A common displacement of the frequencies
multiplies each term by the character of its total span. Concentration
of that span makes the multiplier deterministic at critical length,
uniformly in the original frequencies.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.InverseLogAnchoredGapTests
open ActualZeroOrdinate ActualInfinitePrimeTorus OrdinateLagPhase

/-- Exact change of phase on each genuine block, without discarding the
phase at the original frequencies or renormalizing valid starts. -/
theorem gapBlockTransform_shift (T w a : ℝ) {d : ℕ} (u : Fin d → ℝ) :
    gapBlockTransform T (fun i => u i + a * w) =
    (∑ j ∈ Finset.range (Ncount 0 T - d),
      phase a (w * (cutoffOrdinate T (j + d) - cutoffOrdinate T j)) *
        phase 1 (∑ i, u i * cutoffGap T (j + i.val))) / (Ncount 0 T : ℂ) := by
  unfold gapBlockTransform
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_consecutive_cutoffGap]
  simp only [phase, one_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem gapBlockTransform_shift_bound (T w a b : ℝ) {d : ℕ} (u : Fin d → ℝ) :
    ‖gapBlockTransform T (fun i => u i + a * w) - phase a b * gapBlockTransform T u‖ ≤
    |a| * ((∑ j ∈ Finset.range (Ncount 0 T - d),
      |w * (cutoffOrdinate T (j + d) - cutoffOrdinate T j) - b|) / (Ncount 0 T : ℝ)) := by
  rw [gapBlockTransform_shift, gapBlockTransform, ← mul_div_assoc, Finset.mul_sum,
    ← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast,
    ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (_root_.norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← sub_mul, norm_mul, norm_phase, mul_one]
  exact phase_norm_sub_le _ _ _

/-- Even a moving common rounding error is allowed. The bound does not
depend on the original frequency vector. -/
theorem critical_shift_phase {d : ℝ → ℕ} {c : ℝ}
    (hd : Tendsto (fun T => (d T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 c))
    (u : ∀ T, Fin (d T) → ℝ) (a : ℝ → ℝ) {B : ℝ} (ha : ∀ᶠ T : ℝ in atTop, |a T| ≤ B) :
    Tendsto (fun T => gapBlockTransform T (fun i => u T i + a T * (Real.log T)⁻¹) -
      phase (a T) (2 * Real.pi * c) * gapBlockTransform T (u T)) atTop (𝓝 0) := by
  have h := (critical_span_mean_abs_tendsto hd).const_mul B
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [ha] with T ht
  apply (gapBlockTransform_shift_bound T (Real.log T)⁻¹ (a T) (2 * Real.pi * c) (u T)).trans
  exact mul_le_mul_of_nonneg_right ht (by positivity)

private theorem scaled_cost {a : ℝ → ℝ}
    (h : Tendsto (fun T => a T / (Real.log T) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun T => a T * (Real.log T)⁻¹ * (T / (Ncount 0 T : ℝ))) atTop (𝓝 0) := by
  have hh := (h.div tendsto_count_div_mainTerm one_ne_zero).mul_const (2 * Real.pi)
  simp only [zero_div, zero_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_count_pos, eventually_gt_atTop (1 : ℝ)] with T hn ht
  have hT : 0 < T := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  have hN : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  dsimp only [Pi.div_apply]
  field_simp [Real.pi_ne_zero]

/-- A small total harmonic budget only guarantees the valid fraction
when blocks can use a macroscopic share of the list. -/
theorem subcritical_sub_validFraction (d : ℝ → ℕ) (k : ∀ T, Fin (d T) → ℤ)
    (hk : Tendsto (fun T => (∑ i, |(k T i : ℝ)|) / (Real.log T) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun T => ratioBlock T (k T) - (validFraction T (d T) : ℂ))
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (scaled_cost (a := fun T => ∑ i, |(k T i : ℝ)|) hk)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  exact ratioBlock_subcritical_bound hT (k T)

/-- Rounded order minus the real target order, in units of one integer. -/
def orderResidual (T x : ℝ) : ℝ :=
  (roundedOrder (Real.log T)⁻¹ (Real.log T / (2 * Real.pi) * x) : ℝ) -
    (Real.log T / (2 * Real.pi) * x) * Real.log T

/-- The residuals may differ from a common, moving value by o(log² T)
in total absolute value. Then a single deterministic phase accounts for
the entire error, even for unbounded test frequencies. -/
theorem coherent_rounding_phase {d : ℝ → ℕ} {c : ℝ}
    (hd : Tendsto (fun T => (d T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 c))
    (ξ : ∀ T, Fin (d T) → ℝ) (a : ℝ → ℝ) {B : ℝ} (ha : ∀ᶠ T : ℝ in atTop, |a T| ≤ B)
    (he : Tendsto (fun T => (∑ i, |orderResidual T (ξ T i) - a T|) / (Real.log T) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun T => roundedRatioBlock T (ξ T) - phase (a T) (2 * Real.pi * c) *
      gapBlockTransform T (fun i => Real.log T / (2 * Real.pi) * ξ T i)) atTop (𝓝 0) := by
  let u := fun T i => Real.log T / (2 * Real.pi) * ξ T i
  have herr : Tendsto (fun T => roundedRatioBlock T (ξ T) -
      gapBlockTransform T (fun i => u T i + a T * (Real.log T)⁻¹)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (scaled_cost
      (a := fun T => ∑ i, |orderResidual T (ξ T i) - a T|) he)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    have hl := Real.log_pos ht
    rw [roundedRatioBlock, ratioBlock_eq_gapBlockTransform]
    apply (gapBlockTransform_lipschitz (zero_lt_one.trans ht).le _ _).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact le_of_eq (by
      have hmul (x : ℝ) : |x| * (Real.log T)⁻¹ = |x * (Real.log T)⁻¹| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hl)]
      rw [hmul]
      congr 1
      dsimp [orderResidual, u]
      field_simp
      ring)
  have hs := critical_shift_phase hd u a ha
  simpa only [sub_add_sub_cancel, add_zero] using herr.add hs

/-- Frequency a lattice fraction below an arbitrary integer power. -/
def cellFrequency (T a : ℝ) (k : ℤ) : ℝ :=
  (((k : ℝ) - a) * (Real.log T)⁻¹) / (Real.log T / (2 * Real.pi))

theorem cellFrequency_residual {T a : ℝ} (hT : 1 < T)
    (ha : -(1 / 2) < a) (ha' : a ≤ 1 / 2) (k : ℤ) :
    orderResidual T (cellFrequency T a k) = a := by
  have hl := Real.log_pos hT
  rw [orderResidual, cellFrequency, mul_div_cancel₀ _ (by positivity)]
  have hk : roundedOrder (Real.log T)⁻¹ (((k : ℝ) - a) * (Real.log T)⁻¹) = k := by
    rw [roundedOrder, mul_div_cancel_right₀ _ (by positivity), Int.floor_eq_iff]
    constructor <;> linarith
  rw [hk, mul_assoc, inv_mul_cancel₀ hl.ne', mul_one]
  ring

/-- At the lower boundary of every cell and critical length c = 1,
rounding reverses the sign asymptotically. The underlying integer powers
are completely arbitrary. -/
theorem critical_half_step_sign {d : ℝ → ℕ}
    (hd : Tendsto (fun T => (d T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 1))
    (k : ∀ T, Fin (d T) → ℤ) :
    Tendsto (fun T => roundedRatioBlock T (fun i => cellFrequency T (1 / 2) (k T i)) +
      gapBlockTransform T (fun i => Real.log T / (2 * Real.pi) *
        cellFrequency T (1 / 2) (k T i))) atTop (𝓝 0) := by
  have h := coherent_rounding_phase hd (fun T i => cellFrequency T (1 / 2) (k T i))
    (fun _ => 1 / 2) (B := 1) (Eventually.of_forall fun _ => by norm_num) (by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
      simp only [cellFrequency_residual ht (by norm_num : -(1 / 2 : ℝ) < 1 / 2) le_rfl,
        sub_self, abs_zero, Finset.sum_const_zero, zero_div])
  have hp : phase (1 / 2) (2 * Real.pi * 1) = -1 := by
    unfold phase
    rw [show (1 : ℝ) / 2 * (2 * Real.pi * 1) = Real.pi by ring,
      mul_comm Complex.I, Complex.exp_pi_mul_I]
  simpa only [hp, neg_one_mul, sub_neg_eq_add] using h

/--
info: 'RiemannResearch.Analysis.InverseLogAnchoredGapTests.gapBlockTransform_shift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gapBlockTransform_shift

/--
info: 'RiemannResearch.Analysis.InverseLogAnchoredGapTests.critical_shift_phase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms critical_shift_phase

/--
info: 'RiemannResearch.Analysis.InverseLogAnchoredGapTests.subcritical_sub_validFraction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subcritical_sub_validFraction

/--
info: 'RiemannResearch.Analysis.InverseLogAnchoredGapTests.coherent_rounding_phase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coherent_rounding_phase

/--
info: 'RiemannResearch.Analysis.InverseLogAnchoredGapTests.critical_half_step_sign'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms critical_half_step_sign

end RiemannResearch.Analysis.InverseLogAnchoredGapTests
