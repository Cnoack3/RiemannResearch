import RiemannResearch.Analysis.ConreyBaluyotSquareRootEnergy
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotMovingEulerTail
import RiemannResearch.Analysis.ConreyBaluyotPrincipalBound
import RiemannResearch.Analysis.ConreyBaluyotFullProductGram
import RiemannResearch.Analysis.ConreyBaluyotCRTDiscrepancy
import Mathlib.Tactic

/-!
# The centered square-root moment up to a fixed abscissa

Keep the polynomial on row 2 while moving the real part through 3/4.
The cutoff absorbs exp(k) even at the last strike. The CRT residue
retains its k/log T factor until after multiplication by exp(−k).
The finite product, its exact signed shift decomposition and the
Mellin normalization are those of ConreyBaluyotSquareRootEnergy.
-/

noncomputable section
open Filter Set MeasureTheory
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

theorem squareRoot_length_reserve :
    ∀ᶠ T : ℝ in atTop,
      (movingLength T 2 : ℝ) * (Real.log T)^2 * Real.exp (Real.log T / 4) ≤ T := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 100,
    (moving_ratio_tendsto_zero 3).eventually_le_const (by norm_num : (0:ℝ) < 1/8)]
      with T ht hl hq
  have ht0 := zero_lt_one.trans ht
  have hl0 := Real.log_pos ht
  have hy : 1 ≤ movingScale T 2 := by
    rw [movingScale, Real.one_le_exp_iff]
    push_cast
    linarith
  have hn : (movingLength T 2 : ℝ) ≤ 11 * movingScale T 2 * Real.log T := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 10 * movingScale T 2 * Real.log T by positivity)
    refine (Nat.cast_le.mpr (show movingLength T 2 ≤ movingClip T 2 from min_le_right _ _)).trans ?_
    unfold movingClip
    linarith only [h, one_le_mul_of_one_le_of_one_le hy (by linarith : 1 ≤ Real.log T)]
  have hc : (11:ℝ) ≤ Real.exp 11 := by linarith [Real.add_one_le_exp 11]
  have hs := hn.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ movingScale T 2)) hl0.le)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    (Real.exp_pos _).le).trans
  rw [show Real.exp 11 * movingScale T 2 * Real.log T * (Real.log T)^2 *
      Real.exp (Real.log T / 4) =
      Real.exp (11 + (Real.log T - Real.log T / 2) + 3 * Real.log (Real.log T) +
        Real.log T / 4) by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, show (3:ℝ) = ↑(3:ℕ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hl0, movingScale]
      push_cast
      ring]
  apply le_trans _ (Real.exp_log ht0).le
  rw [Real.exp_le_exp]
  rw [← mul_div_assoc, div_le_iff₀ hl0] at hq
  linarith

theorem squareRoot_strip_head {T : ℝ} (ht : 8 ≤ T) (hl : 100 ≤ Real.log T)
    {k N X : ℕ} (hs : 1 / 2 < movingSigma T k) (hs1 : movingSigma T k < 1)
    (hn : 1 ≤ N) (hshort : 1584 * (N : ℝ) ≤ T) (hx : N * N ≤ X)
    (hlo : T * (N : ℝ) ≤ X) (hhi : (X : ℝ) ≤ T * ((9 * N : ℕ) : ℝ))
    (hw : 1 / 2 ≤ (weight (movingSigma T k) (movingScale T 2)).re)
    (hf : firstPoleFactor (movingSigma T k) (movingScale T 2) N - 1 ≤
      16 * Real.exp (-(k : ℝ))) :
    (∫ t in T / 2..T, ‖productHead (movingSigma T k) (movingScale T 2) N X t‖ ^ 2) ≤
      (128 * Real.pi * 512) * T * Real.exp (-(k : ℝ)) := by
  have ht0 : 0 < T := by linarith
  have ht1 : 1 < T := by linarith
  have hy : 0 < movingScale T 2 := Real.exp_pos _
  have hp := principalRows_at_strike ht1 hs hs1 hy hn hx hlo hhi
  have hr := (le_abs_self _).trans (squareRoot_residue_bound ht1 hs hs1.le hw N (9*N) X)
  have he : Real.exp (-2 * (k : ℝ)) ≤ Real.exp (-(k : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hke : Real.exp (-2 * (k : ℝ)) * k ≤ Real.exp (-(k : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left
      (show (k:ℝ) ≤ Real.exp k by linarith [Real.add_one_le_exp k])
      (Real.exp_pos (-2 * (k:ℝ))).le
    rwa [← Real.exp_add, show -2 * (k:ℝ) + k = -(k:ℝ) by ring] at h
  have hres : 12288 * Real.exp (-2 * (k:ℝ)) * ((k:ℝ) / Real.log T) ≤
      128 * Real.exp (-(k:ℝ)) := by
    rw [← mul_div_assoc, div_le_iff₀ (Real.log_pos ht1)]
    linarith only [hke, Real.exp_pos (-(k:ℝ)), mul_le_mul_of_nonneg_left hl
      (Real.exp_pos (-(k:ℝ))).le]
  have hj : 176 * ((9 * N : ℕ) : ℝ) / T ≤ 1 := by
    rw [div_le_one ht0]
    push_cast
    linarith
  have herr := mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr (firstPoleFactor_lower hs hy hn))
  apply (productHead_haar ht hs hs1.le hy hn hhi).trans
  rw [divisorShifts_decomp (by linarith : 2 ≤ T) _ _ _ hhi,
    show 128 * Real.pi * 512 * T * Real.exp (-(k : ℝ)) =
     128 * Real.pi * T * (512 * Real.exp (-(k : ℝ))) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hp, hr, hres, herr, hf, he, Real.exp_pos (-(k : ℝ))]

/-- One height threshold covers every integer strike through log T / 4. -/
theorem squareRoot_strip_energy :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k:ℝ) ≤ Real.log T / 4 →
      gridEnergy T k 2 ≤ (2 * (128 * Real.pi * 512) + 2704) * T * Real.exp (-(k:ℝ)) := by
  filter_upwards [eventually_ge_atTop (8:ℝ), squareRoot_length_reserve,
      Real.tendsto_log_atTop.eventually_ge_atTop 100,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2,
      movingLength_bounds (B:=1) one_pos, movingSharp_lengths (B:=1) one_pos]
    with T ht hres hl hll hlen hs
  intro k hk hb
  have ht1 : 1 < T := by linarith
  have ht0 := zero_lt_one.trans ht1
  have hl0 := Real.log_pos ht1
  have hb2 : ((2:ℕ):ℝ) ≤ 1 * Real.log (Real.log T) := by simpa using hll
  obtain ⟨_, _, hn, _, hx, hlo, hhi⟩ := hs 2 le_rfl hb2
  obtain ⟨hy, _, hlow, hnt⟩ := hlen 2 le_rfl hb2
  have hu := (movingScale_calibration ht1 (k:=2) le_rfl).2.1.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) hl0.le)
  have hq : (k:ℝ)/Real.log T ≤ 1/4 := (div_le_iff₀ hl0).mpr (by linarith)
  obtain ⟨hw, hf⟩ := firstPole_at_scale ht1 hk hy hu hq hnt hlow
  rw [squareRoot_calibration ht1] at hf
  have he : Real.exp (-2 * (k : ℝ)) ≤ Real.exp (-(k : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hσ : 1/2 < movingSigma T k := lt_add_of_pos_right _ (by
    have : 0 < k := by omega
    positivity)
  have hσ1 : movingSigma T k < 1 := by unfold movingSigma; linarith
  have hshort : 1584 * (movingLength T 2 : ℝ) ≤ T := by
    apply le_trans _ hres
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity : 0 ≤ Real.log T / 4)))
    rw [mul_comm 1584]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
  have hh := squareRoot_strip_head ht hl hσ hσ1 hn hshort hx hlo hhi hw (by linarith only [hf,he])
  have hX := (show 1 ≤ movingLength T 2 * movingLength T 2 by exact Nat.mul_pos hn hn).trans hx
  have hR (t : ℝ) (hi : t ∈ Icc (T/2) T) :
      ‖gridRemote T k 2 t‖ ^ 2 ≤ 2704 * Real.exp (-(k:ℝ)) := by
    apply (weightedZetaTail_sq_above_height (by linarith : 2 ≤ T) (by linarith)
      hσ hσ1.le hi.1 hi.2 (by linarith only [hy] : 0 < movingScale T 2) hn hnt).trans
    have hc := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb)
      (by positivity : 0 ≤ (movingLength T 2:ℝ) * (Real.log T)^2)).trans hres
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ ht0 (Real.exp_pos _)]
    linarith only [hc]
  apply (cutoffEnergy_le_head (y := movingScale T 2) ht0 hσ (by linarith only [hy]) hn hX hR).trans
  linarith only [hh]

#print axioms squareRoot_strip_energy

end RiemannResearch.Analysis.ConreyBaluyot
