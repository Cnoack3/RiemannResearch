/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotFullProductGram
import RiemannResearch.Analysis.ConreyBaluyotFirstDepth
import RiemannResearch.Analysis.ConreyBaluyotCRTDiscrepancy
import RiemannResearch.Analysis.ConreyBaluyotLambertL1
import RiemannResearch.Analysis.ConreyBaluyotPrincipalBound
import RiemannResearch.Analysis.ConreyBaluyotMovingEulerTail
import RiemannResearch.Analysis.ConreyBaluyotMovingEnergy
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotProductTail
import RiemannResearch.Analysis.ConreyBaluyotProductHead

/-!
# The square root scale at every moving strike

The Mellin scale y satisfies y² = T. The clipped polynomial has length
at most ⌈10 y log T⌉. At σ = 1/2 + k/log T the pole costs exp(-k)
while the absolute CRT remainder costs at most 12288 k exp(-2k)/log T.
The strike is free to range up to any fixed multiple of log log T.

Source: Baluyot, *On the zeros of Riemann's zeta-function* (2017),
Theorem 1.2.1 and Chapter 3 for the Mellin mollifier. The finite
Haar argument here uses only the imported signed identities and bounds.
-/
noncomputable section
open Complex Filter Set MeasureTheory
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

theorem squareRoot_calibration {T : ℝ} (ht : 1 < T) (k : ℕ) :
    movingScale T 2 ^ (-2 * ((k : ℝ) / Real.log T)) = Real.exp (-(k : ℝ)) := by
  have hl := Real.log_pos ht
  unfold movingScale
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  push_cast
  field_simp
  <;> ring

private theorem twice_le {k : ℕ} :
    Real.exp (-2 * (k : ℝ)) ≤ Real.exp (-(k : ℝ)) :=
  Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k])

theorem squareRoot_residue_bound {T : ℝ} (ht : 1 < T) {k : ℕ}
    (hs : 1 / 2 < movingSigma T k) (hs1 : movingSigma T k ≤ 1)
    (hw : 1 / 2 ≤ (weight (movingSigma T k) (movingScale T 2)).re) (N J X : ℕ) :
    |residueRows T (movingSigma T k) (movingScale T 2) N J X| ≤
      12288 * Real.exp (-2 * (k : ℝ)) * ((k : ℝ) / Real.log T) := by
  have ht0 := zero_lt_one.trans ht
  have hy : 0 < movingScale T 2 := Real.exp_pos _
  apply (residueRows_l1 ht0 hs hs1 hy hw N J X).trans_eq
  rw [movingScale_two_sq ht0, mul_assoc 6144, moving_exponential_power ht]
  unfold movingSigma
  ring

private theorem squareRoot_head_bound {T : ℝ} (ht : 8 ≤ T) {k N X : ℕ}
    (hs : 1 / 2 < movingSigma T k) (hs1 : movingSigma T k < 1)
    (hn : 1 ≤ N) (hnt : (N : ℝ) ≤ T) (hx : N * N ≤ X)
    (hlo : T * (N : ℝ) ≤ X) (hhi : (X : ℝ) ≤ T * ((9 * N : ℕ) : ℝ))
    (hw : 1 / 2 ≤ (weight (movingSigma T k) (movingScale T 2)).re)
    (hf : firstPoleFactor (movingSigma T k) (movingScale T 2) N - 1 ≤
      16 * Real.exp (-(k : ℝ))) :
    (∫ t in T / 2..T, ‖productHead (movingSigma T k) (movingScale T 2) N X t‖ ^ 2) ≤
      (128 * Real.pi * 64000) * T * Real.exp (-(k : ℝ)) := by
  have ht0 : 0 < T := by linarith
  have ht1 : 1 < T := by linarith
  have hy : 0 < movingScale T 2 := Real.exp_pos _
  have hp := principalRows_at_strike ht1 hs hs1 hy hn hx hlo hhi
  have hr := (le_abs_self _).trans (squareRoot_residue_bound ht1 hs hs1.le hw N (9*N) X)
  have hr' : (k : ℝ) / Real.log T ≤ 1 / 2 := by unfold movingSigma at hs1; linarith
  have hb := mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ 12288 * Real.exp (-2 * (k : ℝ)))
  have hj : 176 * ((9 * N : ℕ) : ℝ) / T ≤ 1584 := by
    rw [div_le_iff₀ ht0]
    push_cast
    linarith only [hnt]
  have hf0 := sub_nonneg.mpr (firstPoleFactor_lower hs hy hn)
  have herr := mul_le_mul_of_nonneg_right hj hf0
  apply (productHead_haar ht hs hs1.le hy hn hhi).trans
  rw [divisorShifts_decomp (by linarith : 2 ≤ T) _ _ _ hhi,
    show 128 * Real.pi * 64000 * T * Real.exp (-(k : ℝ)) =
      128 * Real.pi * T * (64000 * Real.exp (-(k : ℝ))) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hp, hr, hb, herr, hf, twice_le (k := k), Real.exp_pos (-(k : ℝ))]

/-- Actual centered zeta energy at an arbitrary Mellin scale and integer length. -/
def cutoffEnergy (T : ℝ) (k : ℕ) (y : ℝ) (N : ℕ) : ℝ :=
  ∫ t in T / 2..T, ‖riemannZeta (((movingSigma T k : ℝ) : ℂ) + (t : ℂ) * I) *
    integerMollifier (movingSigma T k) y N (((movingSigma T k : ℝ) : ℂ) + (t : ℂ) * I) - 1‖ ^ 2

theorem cutoffEnergy_le_head {T y : ℝ} (ht : 0 < T) {k N : ℕ}
    (hs : 1 / 2 < movingSigma T k) (hy : 1 < y) (hn : 1 ≤ N)
    (hx : 1 ≤ eulerProductCut T N) {E : ℝ}
    (hR : ∀ t ∈ Icc (T / 2) T,
      ‖weightedZetaTail (movingSigma T k) y N (eulerProductCut T N) t‖ ^ 2 ≤ E) :
    cutoffEnergy T k y N ≤ 2 * (∫ t in T / 2..T,
      ‖productHead (movingSigma T k) y N (eulerProductCut T N) t‖ ^ 2) + T * E := by
  let P := fun t : ℝ =>
    let z := ((movingSigma T k : ℝ) : ℂ) + (t : ℂ) * I
    riemannZeta z * integerMollifier (movingSigma T k) y N z - 1
  let H := productHead (movingSigma T k) y N (eulerProductCut T N)
  let R := weightedZetaTail (movingSigma T k) y N (eulerProductCut T N)
  have hid (t : ℝ) : P t = H t + R t := productHead_add_tail hs hy hn hx t
  have hP : ContinuousOn P (uIcc (T / 2) T) := by
    let z := fun t : ℝ => ((movingSigma T k : ℝ) : ℂ) + (t : ℂ) * I
    have hz : Continuous z := by unfold z; fun_prop
    apply ContinuousOn.sub _ continuousOn_const
    intro t ht'
    rw [uIcc_of_le (by linarith : T / 2 ≤ T)] at ht'
    have hn : z t ≠ 1 := by
      intro heq
      have hi := congrArg Complex.im heq
      simp [z] at hi
      linarith only [ht,ht'.1,hi]
    exact (((analyticAt_riemannZeta hn).mul (analyticAt_integerMollifier (movingSigma T k)
      y N (z t))).continuousAt.comp hz.continuousAt).continuousWithinAt
  have hH : ContinuousOn H (uIcc (T / 2) T) := by
    unfold H productHead
    fun_prop
  have hH2 : IntervalIntegrable (fun t => 2 * ‖H t‖ ^ 2) volume (T / 2) T :=
    (continuousOn_const.mul (hH.norm.pow 2)).intervalIntegrable
  trans ∫ t in T / 2..T, (2 * ‖H t‖ ^ 2 + 2 * E)
  · apply intervalIntegral.integral_mono_on (by linarith)
      ((hP.norm.pow 2).intervalIntegrable) (hH2.add intervalIntegrable_const)
    intro t h
    change ‖P t‖ ^ 2 ≤ _
    rw [hid]
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (H t) (R t)) 2
    have he : ‖R t‖ ^ 2 ≤ E := hR t h
    linarith only [hh, he, sq_nonneg (‖H t‖ - ‖R t‖)]
  · rw [intervalIntegral.integral_add hH2 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    unfold H
    exact le_of_eq (by ring)

/-- Uniform centered energy at every fixed width on the square root row. -/
theorem squareRoot_energy {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      gridEnergy T k 2 ≤ (2 * (128 * Real.pi * 64000) + 2704) * T * Real.exp (-(k : ℝ)) := by
  filter_upwards [eventually_ge_atTop (8 : ℝ), grid_firstPole_bound hB, movingLength_bounds hB,
    movingSharp_lengths hB, gridRemote_sq_log_saving hB 0] with T ht hp hl hs hr
  intro k hk hb
  have ht1 : 1 < T := by linarith
  have ht0 := zero_lt_one.trans ht1
  have hb2 := ((Nat.cast_le (α := ℝ)).mpr hk).trans hb
  obtain ⟨hσ, hσ1, _⟩ := hs k hk hb
  obtain ⟨_, _, hn, _, hx, hlo, hhi⟩ := hs 2 le_rfl hb2
  obtain ⟨hy, _, _, hnt⟩ := hl 2 le_rfl hb2
  obtain ⟨hw, hf⟩ := hp k 2 le_rfl hk hb
  rw [squareRoot_calibration ht1] at hf
  have he := twice_le (k := k)
  have hh := squareRoot_head_bound ht hσ hσ1 hn hnt hx hlo hhi hw (by linarith only [hf, he])
  have hX := (show 1 ≤ movingLength T 2 * movingLength T 2 by exact Nat.mul_pos hn hn).trans hx
  have hR (t : ℝ) (hi : t ∈ Icc (T / 2) T) :
      ‖gridRemote T k 2 t‖ ^ 2 ≤ 2704 * Real.exp (-2 * (k : ℝ)) := by
    simpa only [Real.rpow_zero, mul_one] using hr k 2 le_rfl hk hb t hi
  apply (cutoffEnergy_le_head (y := movingScale T 2) ht0 hσ (by linarith only [hy]) hn hX hR).trans
  linarith only [hh, mul_le_mul_of_nonneg_left he ht0.le]

/-- The excess bound is on every sufficiently large real dyadic interval,
with one constant for all the integer strikes. -/
theorem squareRoot_excess {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      rightLogExcessWindow (T / 2) T (movingSigma T k) ≤ C * T * Real.exp (-(k : ℝ)) := by
  obtain ⟨C,hC,h⟩ := eventually_gridMoment_detector hB
  obtain ⟨D,hD,h'⟩ := grid_energy_comparison hB
  let A := 2 * (128 * Real.pi * 64000) + 2704
  refine ⟨(A + D + 2 * C) / (4 * Real.pi), by unfold A; positivity, ?_⟩
  filter_upwards [h, h', squareRoot_energy hB, eventually_gt_atTop (1 : ℝ),
    (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)]
    with T hd hc he ht hcap
  intro k hk hb
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  rw [← mul_div_assoc] at hcap
  have hq := (div_le_div_of_nonneg_right hb hl.le).trans hcap
  have hlog := moving_log_cost ht
    (show 1 / 2 + (k : ℝ) / Real.log T ≤ 3 / 4 by linarith only [hq])
  rw [moving_power_eq ht0, add_sub_cancel_left, div_mul_cancel₀ _ hl.ne'] at hlog
  have hc' := (abs_le.mp (hc k 2 le_rfl hk hb)).2
  have hle := mul_le_mul_of_nonneg_left (twice_le (k := k)) ht0.le
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * Real.pi)).mp
  rw [show 4 * Real.pi * ((A + D + 2 * C) / (4 * Real.pi) * T * Real.exp (-(k : ℝ))) =
     (A + D + 2 * C) * T * Real.exp (-(k : ℝ)) by field_simp [Real.pi_ne_zero]]
  unfold movingSigma A
  linarith only [hd k 2 le_rfl hk hb, hc', he k hk hb, mul_le_mul_of_nonneg_left hlog hC,
    mul_le_mul_of_nonneg_left hle hD.le, mul_le_mul_of_nonneg_left hle hC]

end RiemannResearch.Analysis.ConreyBaluyot
