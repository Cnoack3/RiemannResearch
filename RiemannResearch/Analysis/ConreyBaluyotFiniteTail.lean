/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotMovingEulerTail
import RiemannResearch.Analysis.FiniteTwistedMoment
import RiemannResearch.Analysis.FiniteOscillatoryKernel

/-!
# Removing the zeta tails from the moving tail criterion

The surviving polynomial uses only the product indices in (T, ⌈8T⌉ N].
The error is kept in the exact splitting and estimated uniformly. Its
diagonal is handled separately by the full centered square sum. The final
equivalence leaves a one-sided signed off-diagonal bound on finite sums.
-/

noncomputable section
open Complex Filter Set MeasureTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

def movingBandSet (T : ℝ) (k : ℕ) : Finset ℕ :=
  Finset.Ioc ⌊T⌋₊ (eulerProductCut T (movingLength T k))

def movingBandCoeff (T : ℝ) (k : ℕ) : ℕ → ℂ :=
  centeredProductCoeff (movingSigma T k) (movingScale T k) (movingLength T k)

def movingBand (T : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ movingBandSet T k, movingBandCoeff T k n * exp (I * t * (-Real.log n))

def movingBandEnergy (T : ℝ) (k : ℕ) : ℝ :=
  ∫ t in T / 2..T, ‖movingBand T k t‖ ^ 2

theorem movingTail_split {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      ∀ t : ℝ, movingTail T k t = movingBand T k t + movingRemote T k t := by
  filter_upwards [movingLength_bounds hB, eventually_gt_atTop (1 : ℝ)] with T hlen ht
  intro k hk hbk t
  obtain ⟨hy, hn, _, _⟩ := hlen k hk hbk
  have hy1 : 1 < movingScale T k := by linarith only [hy]
  have hl := Real.log_pos ht
  have hk0 : 0 < k := by omega
  have ha : 1 / 2 < movingSigma T k :=
    lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T)
  let X := eulerProductCut T (movingLength T k)
  have hX : ⌊T⌋₊ ≤ X := by
    have h : ⌊T⌋₊ ≤ ⌈8 * T⌉₊ := by
      apply (Nat.cast_le (α := ℝ)).mp
      exact (Nat.floor_le (by linarith : 0 ≤ T)).trans
        (le_trans (by linarith : T ≤ 8 * T) (Nat.le_ceil _))
    exact h.trans (Nat.le_mul_of_pos_right _ hn)
  have hf : 1 ≤ ⌊T⌋₊ := Nat.floor_pos.mpr ht.le
  have he := (productHead_add_tail ha hy1 hn hf t).symm.trans
    (productHead_add_tail ha hy1 hn (hf.trans hX) t)
  have hs (Y : ℕ) : Finset.Icc 1 Y = Finset.Ioc 0 Y := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hsum := Finset.sum_Ioc_consecutive
    (fun n => movingBandCoeff T k n * exp (I * (t : ℂ) * (-Real.log n)))
    (Nat.zero_le ⌊T⌋₊) hX
  unfold productHead at he
  rw [hs, hs] at he
  unfold movingBandCoeff at hsum
  rw [← hsum, add_assoc] at he
  exact add_left_cancel he

theorem continuousOn_movingTail {T : ℝ} (ht : 0 < T) (k : ℕ) :
    ContinuousOn (movingTail T k) (uIcc (T / 2) T) := by
  let z := fun t : ℝ => ((movingSigma T k : ℝ) : ℂ) + (t : ℂ) * I
  have hz : Continuous z := by unfold z; fun_prop
  have hZ : ContinuousOn (fun t => riemannZeta (z t)) (uIcc (T / 2) T) := by
    intro t ht'
    rw [uIcc_of_le (by linarith : T / 2 ≤ T)] at ht'
    have hn : z t ≠ 1 := by
      intro heq
      have hi := congrArg Complex.im heq
      simp [z] at hi
      linarith only [ht, ht'.1, hi]
    exact ((analyticAt_riemannZeta hn).continuousAt.comp hz.continuousAt).continuousWithinAt
  unfold movingTail weightedZetaTail
  apply continuousOn_finsetSum
  intro d _
  exact ContinuousOn.mul (by unfold dirichletWave; fun_prop)
    (hZ.sub (by unfold dirichletWave; fun_prop))

private theorem compare_band_integrals {T r D : ℝ} (ht : 0 < T) (hr : 1 ≤ r)
    (f g : ℝ → ℂ) (hf : ContinuousOn f (uIcc (T / 2) T)) (hg : ContinuousOn g (uIcc (T / 2) T))
    (h : ∀ t ∈ Icc (T / 2) T, ‖f t - g t‖ ^ 2 * r ^ 2 ≤ D) :
    r * (∫ t in T / 2..T, ‖f t‖ ^ 2) ≤
      (r + 1) * (∫ t in T / 2..T, ‖g t‖ ^ 2) + T * D := by
  have hF : IntervalIntegrable (fun t => r * ‖f t‖ ^ 2) volume (T / 2) T :=
    (continuousOn_const.mul (hf.norm.pow 2)).intervalIntegrable
  have hG : IntervalIntegrable (fun t => (r + 1) * ‖g t‖ ^ 2) volume (T / 2) T :=
    (continuousOn_const.mul (hg.norm.pow 2)).intervalIntegrable
  have he : T * D = ∫ _t in T / 2..T, 2 * D := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [he, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hG intervalIntegrable_const]
  apply intervalIntegral.integral_mono_on (by linarith) hF (hG.add intervalIntegrable_const)
  intro t hti
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (f t) (g t)) 2
  have hr0 : 0 ≤ r := by linarith
  have hrr : r ≤ r ^ 2 := by nlinarith
  change r * ‖f t‖ ^ 2 ≤ (r + 1) * ‖g t‖ ^ 2 + 2 * D
  linarith only [mul_le_mul_of_nonneg_left hn hr0, h t hti,
    sq_nonneg (r * ‖f t - g t‖ - ‖g t‖), mul_le_mul_of_nonneg_left hrr (sq_nonneg ‖f t - g t‖)]

/-- A two-sided comparison at arbitrary logarithmic precision. Divide by
r to make the leading factor 1 + 1/r on either side. -/
theorem movingBand_comparison {B : ℝ} (hB : 0 < B) {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      let r := (Real.log T) ^ A
      r * movingTailEnergy T k ≤ (r + 1) * movingBandEnergy T k +
        2704 * T * Real.exp (-2 * (k : ℝ)) ∧
      r * movingBandEnergy T k ≤ (r + 1) * movingTailEnergy T k +
        2704 * T * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    movingTail_split hB, movingRemote_sq_log_saving hB (A + A)] with T ht hl hs he
  intro k hk hb
  let r := (Real.log T) ^ A
  have hr : 1 ≤ r := Real.one_le_rpow hl hA
  have hf := continuousOn_movingTail ht k
  have hg : ContinuousOn (movingBand T k) (uIcc (T / 2) T) := by unfold movingBand; fun_prop
  have h (t : ℝ) (hi : t ∈ Icc (T / 2) T) :
      ‖movingTail T k t - movingBand T k t‖ ^ 2 * r ^ 2 ≤ 2704 * Real.exp (-2 * (k : ℝ)) := by
    rw [hs k hk hb t, add_sub_cancel_left, sq r]
    have h' := he k hk hb t hi
    rw [Real.rpow_add (by linarith : 0 < Real.log T)] at h'
    exact h'
  have h₁ := compare_band_integrals ht hr _ _ hf hg h
  have h₂ := compare_band_integrals ht hr _ _ hg hf (D := 2704 * Real.exp (-2 * (k : ℝ)))
    (by intro t hi; rw [norm_sub_rev]; exact h t hi)
  rw [show 2704 * T * Real.exp (-2 * (k : ℝ)) = T * (2704 * Real.exp (-2 * (k : ℝ))) by ring]
  exact ⟨h₁, h₂⟩

def movingBandDiagonal (T : ℝ) (k : ℕ) : ℝ :=
  T / 2 * ∑ n ∈ movingBandSet T k, ‖movingBandCoeff T k n‖ ^ 2

def movingBandOffDiagonal (T : ℝ) (k : ℕ) : ℝ :=
  (finiteTwistedOffDiagonal (movingBandSet T k) (movingBandCoeff T k)
    (fun n => -Real.log n) (fun _ => 1) (T / 2) T).re

/-- Exact signed square on the sharp block. -/
theorem movingBandEnergy_eq (T : ℝ) (k : ℕ) :
    movingBandEnergy T k = movingBandDiagonal T k + movingBandOffDiagonal T k := by
  have h := congrArg Complex.re (integral_finite_sum_norm_sq_diagonal
    (movingBandSet T k) (movingBandCoeff T k) (fun n => -Real.log n)
    (fun _ => 1) (T / 2) T continuousOn_const)
  simpa only [movingBandEnergy, movingBand, movingBandDiagonal, movingBandOffDiagonal,
    one_mul, ofReal_neg, ofReal_re, add_re, norm_one, one_pow, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, show T - T / 2 = T / 2 by ring, mul_comm (T / 2)] using h

theorem movingBandDiagonal_bound {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      0 ≤ movingBandDiagonal T k ∧
      movingBandDiagonal T k ≤ (4 * Real.exp 2 + 4) * T * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [movingLength_bounds hB, moving_firstPole_bound hB, eventually_gt_atTop (1 : ℝ)]
    with T hlen hp ht
  intro k hk hb
  obtain ⟨hy, hn, _, _⟩ := hlen k hk hb
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hy0 : 0 < movingScale T k := by linarith only [hy]
  have hk0 : 0 < k := by omega
  have hσ : 1 / 2 < movingSigma T k :=
    lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T)
  have h := centeredProductCoeff_hasSum hσ hy0 hn
  have hs := (h.summable.sum_le_tsum (movingBandSet T k)
    (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq
  unfold movingBandDiagonal movingBandCoeff
  refine ⟨by positivity, ?_⟩
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ T / 2)).trans
  rw [mul_sub, mul_one]
  exact hp k hk hb

/-- A finite expression involving just the two endpoint phases and the
real arithmetic coefficients. The oriented frequency is log n - log m. -/
theorem movingBandOffDiagonal_eq (T : ℝ) (k : ℕ) :
    movingBandOffDiagonal T k =
      (∑ m ∈ movingBandSet T k, ∑ n ∈ movingBandSet T k, if m = n then (0 : ℂ) else
        movingBandCoeff T k m * star (movingBandCoeff T k n) *
          ZeroOrdinate.finitePhaseKernel (T / 2) T (Real.log n - Real.log m)).re := by
  unfold movingBandOffDiagonal finiteTwistedOffDiagonal
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  split_ifs
  · rfl
  rw [← ZeroOrdinate.integral_phase_eq_finitePhaseKernel, finiteTwistedMoment]
  simp only [norm_one, one_pow, ofReal_one, one_mul]
  congr 2
  funext t
  congr 1
  push_cast
  ring

/-- A bound only from above. No absolute values are placed inside the sum. -/
def MovingBandOffDiagonalUpper (B : ℝ) : Prop :=
  ∃ K H : ℝ, 0 ≤ K ∧ ∀ T : ℝ, H ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingBandOffDiagonal T k ≤ K * T * Real.exp (-2 * (k : ℝ))

theorem moving_tail_iff_band_offDiagonal {B : ℝ} (hB : 0 < B) :
    MovingTailUpper B ↔ MovingBandOffDiagonalUpper B := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp (movingBand_comparison hB (le_refl (0 : ℝ)))
  obtain ⟨V, hV⟩ := eventually_atTop.mp (movingBandDiagonal_bound hB)
  constructor
  · rintro ⟨K, H, hK, he⟩
    refine ⟨2 * K + 2704, max H (max U V), by positivity, ?_⟩
    intro T ht hd k hk hb
    obtain ⟨hh, hu, hv⟩ := (max_le_iff.mp ht).imp id max_le_iff.mp
    have hc := (hU T hu k hk hb).2
    rw [Real.rpow_zero, movingBandEnergy_eq] at hc
    linarith only [hc, (hV T hv k hk hb).1, he T hh hd k hk hb]
  · rintro ⟨K, H, hK, he⟩
    refine ⟨2 * (K + (4 * Real.exp 2 + 4)) + 2704, max H (max U V), by positivity, ?_⟩
    intro T ht hd k hk hb
    obtain ⟨hh, hu, hv⟩ := (max_le_iff.mp ht).imp id max_le_iff.mp
    have hc := (hU T hu k hk hb).1
    rw [Real.rpow_zero, movingBandEnergy_eq] at hc
    linarith only [hc, (hV T hv k hk hb).2, he T hh hd k hk hb]

theorem moving_energy_iff_band_offDiagonal {B : ℝ} (hB : 0 < B) :
    MovingEnergyUpper B ↔ MovingBandOffDiagonalUpper B :=
  (moving_energy_iff_tail hB).trans (moving_tail_iff_band_offDiagonal hB)

end RiemannResearch.Analysis.ConreyBaluyot
