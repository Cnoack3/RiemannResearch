/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotFullProductGram
import RiemannResearch.Analysis.ConreyBaluyotFirstDepth
import RiemannResearch.Analysis.ConreyBaluyotCRTDiscrepancy
import RiemannResearch.Analysis.ConreyBaluyotLambertL1
import RiemannResearch.Analysis.ConreyBaluyotLambertMain
import RiemannResearch.Analysis.ConreyBaluyotLambertNormalization
import RiemannResearch.Analysis.ConreyBaluyotPrincipalBound
import RiemannResearch.Analysis.ConreyBaluyotMovingEulerTail
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotMovingFirstMoment
import RiemannResearch.Analysis.ConreyBaluyotEffectiveCutoff
import RiemannResearch.Analysis.ConreyBaluyotVariableMoment
import RiemannResearch.Analysis.ConreyBaluyotSharpTwists
import RiemannResearch.Analysis.ConreyBaluyotProductTail
import RiemannResearch.Analysis.ConreyBaluyotProductHead
import RiemannResearch.Analysis.ActualMovingExcessGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving excess at a freely chosen Mellin scale

The Littlewood estimate, centering, Haar bound and complete residue rows
are uniform over a continuum of scales for each integer strike. Only the
signed incomplete progressions retain a scale-dependent arithmetic cost.
Source: Baluyot, On the Zeros of Riemann's Zeta-function (2017), Chapter 3,
for the Mellin mollifier. The estimates below use the project's finite
product and residue decompositions.
-/
noncomputable section
open Filter Set MeasureTheory Complex
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

def scaleLength (T y : ℝ) : ℕ := ⌈10 * y * Real.log T⌉₊

def scaleRows (T : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  let N := scaleLength T y
  residueRows T (movingSigma T k) y N (9*N) (eulerProductCut T N)

def scaleEnergy (T : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  ∫ t in T / 2..T,
    let z := ((movingSigma T k : ℝ) : ℂ) + (t : ℂ) * Complex.I
    ‖riemannZeta z * integerMollifier (movingSigma T k) y (scaleLength T y) z - 1‖ ^ 2

/-- The size conditions used by both the power range and the longer moving
scales. The last bound pays for both the linear integral and the Euler tail. -/
structure ScaleFits (T : ℝ) (k : ℕ) (y : ℝ) : Prop where
  height : 8 ≤ T
  log_large : 4 ≤ Real.log T
  depth : 2 ≤ k
  cap : (k : ℝ) / Real.log T ≤ 1 / 4
  large : 11 * Real.log T ≤ y
  strike : 1 / Real.log y ≤ (k : ℝ) / Real.log T
  short : (scaleLength T y : ℝ) * (Real.log T)^2 * Real.exp (4 * k) ≤ T

namespace ScaleFits
variable {T y : ℝ} {k : ℕ} (h : ScaleFits T k y)
include h

theorem sizes :
    36 ≤ y ∧ y ≤ T / 2 ∧ 1 ≤ scaleLength T y ∧ (scaleLength T y : ℝ) ≤ T ∧
      scaleLength T y ≤ ⌊y ^ (1 + (1 : ℝ))⌋₊ ∧
      1 / 2 < movingSigma T k ∧ movingSigma T k ≤ 3 / 4 := by
  have hl := h.log_large
  have hy : 36 ≤ y := by linarith only [h.large,hl]
  have hy0 : 0 < y := by linarith
  have hl0 : 0 < Real.log T := by linarith
  have hk : 0 < k := by have := h.depth; omega
  have hn : 10 * y * Real.log T ≤ (scaleLength T y : ℝ) := Nat.le_ceil _
  have ha : 40 * y ≤ (scaleLength T y : ℝ) := by
    linarith only [hn,mul_le_mul_of_nonneg_left hl hy0.le]
  have hb : 1 ≤ (Real.log T)^2 * Real.exp (4 * k) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith only [hl])
      (Real.one_le_exp_iff.mpr (by positivity))
  have ht : (scaleLength T y : ℝ) ≤ T := by
    have hc := h.short
    rw [mul_assoc] at hc
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hb).trans hc
  refine ⟨hy, by linarith, Nat.one_le_cast.mp (by linarith : (1 : ℝ) ≤ scaleLength T y),
    ht, Nat.le_floor ?_, lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T),
    by unfold movingSigma; linarith only [h.cap]⟩
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  unfold scaleLength
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * y * Real.log T), hy,
    mul_le_mul_of_nonneg_left h.large hy0.le, mul_le_mul_of_nonneg_left hl hy0.le]

theorem weight_lower : 1 / 2 ≤ (weight (movingSigma T k) y).re := by
  obtain ⟨hy,_,_,hnt,_⟩ := h.sizes
  exact (firstPole_at_scale (by linarith only [h.height] : 1 < T)
    h.depth hy h.strike h.cap hnt (Nat.le_ceil _)).1

theorem head_bound :
    let N := scaleLength T y
    let X := eulerProductCut T N
    (∫ t in T / 2..T, ‖productHead (movingSigma T k) y N X t‖ ^ 2) ≤
      128 * Real.pi * T * (25600 * (y ^ (-2 * ((k : ℝ) / Real.log T)) +
        Real.exp (-2 * (k : ℝ))) + 2 * scaleRows T k y) := by
  intro N X
  have ht := h.height
  have ht1 : 1 < T := by linarith
  have ht0 := zero_lt_one.trans ht1
  obtain ⟨hy,_,hn,hnt,_,hs,hs1⟩ := h.sizes
  have hy0 : 0 < y := by linarith
  have hs' : movingSigma T k < 1 := by linarith
  have hNT : (N : ℝ) ≤ T := hnt
  have hu : T ≤ (⌈8 * T⌉₊ : ℝ) := (show T ≤ 8 * T by linarith).trans (Nat.le_ceil _)
  have hX : N * N ≤ X := Nat.mul_le_mul_right _ (Nat.cast_le.mp (hNT.trans hu))
  have hlo : T * (N : ℝ) ≤ X := by
    rw [show X = ⌈8*T⌉₊ * N by rfl, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)
  have hhi : (X : ℝ) ≤ T * ((9 * N : ℕ) : ℝ) := by
    have hv : (⌈8*T⌉₊ : ℝ) ≤ 9*T := by
      linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*T), ht]
    rw [show X = ⌈8*T⌉₊ * N by rfl, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hp := principalRows_at_strike ht1 hs hs' hy0 hn hX hlo hhi
  have hf := (firstPole_at_scale ht1 h.depth hy h.strike h.cap hNT (Nat.le_ceil _)).2
  have hj : 176 * ((9 * N : ℕ) : ℝ) / T ≤ 1584 := by
    rw [div_le_iff₀ ht0]
    push_cast
    linarith only [hNT]
  have herr := mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr (firstPoleFactor_lower hs hy0 hn))
  apply (productHead_haar ht hs hs'.le hy0 hn hhi).trans
  rw [divisorShifts_decomp (by linarith : 2 ≤ T) _ _ _ hhi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change principalRows T (movingSigma T k) y N (9*N) X ≤
    firstPoleFactor (movingSigma T k) y N - 1 + _ at hp
  change firstPoleFactor (movingSigma T k) y N - 1 ≤ _ at hf
  unfold scaleRows
  dsimp only
  unfold X N at *
  linarith only [hp,herr,hf,Real.exp_pos (-2 * (k : ℝ)),
    show 0 ≤ y ^ (-2 * ((k : ℝ) / Real.log T)) by positivity]

private theorem tail_bound (t : ℝ) (hi : t ∈ Icc (T / 2) T) :
    ‖weightedZetaTail (movingSigma T k) y (scaleLength T y)
      (eulerProductCut T (scaleLength T y)) t‖ ^ 2 ≤ 2704 * Real.exp (-2 * (k : ℝ)) := by
  obtain ⟨hy,_,hn,hnt,_,hs,hs1⟩ := h.sizes
  have ht := h.height
  have ht0 : 0 < T := by linarith
  have he := weightedZetaTail_sq_above_height (by linarith : 2 ≤ T)
    (by linarith only [h.log_large]) hs (by linarith) hi.1 hi.2 (by linarith : 0 < y) hn hnt
  apply he.trans
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ ht0 (Real.exp_pos _)]
  have hm := Real.exp_le_exp.mpr (show 2 * (k : ℝ) ≤ 4 * k by
    linarith only [Nat.cast_nonneg (α := ℝ) k])
  linarith only [h.short, mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (scaleLength T y : ℝ) * (Real.log T)^2 by positivity)]

/-- Only the signed residue sum remains after the centered diagonal. -/
theorem energy :
    scaleEnergy T k y ≤ (256 * Real.pi * 25600 + 2704) * T *
      (y ^ (-2 * ((k : ℝ) / Real.log T)) + Real.exp (-2 * (k : ℝ))) +
      512 * Real.pi * T * scaleRows T k y := by
  obtain ⟨hy,_,hn,_,_,hs,_⟩ := h.sizes
  have ht : 0 < T := by linarith only [h.height]
  have hy1 : 1 < y := by linarith
  let N := scaleLength T y
  let X := eulerProductCut T N
  have hx : 1 ≤ X := Nat.mul_pos (Nat.ceil_pos.mpr (by positivity : 0 < 8 * T)) hn
  let P := fun t : ℝ => riemannZeta ((movingSigma T k : ℂ) + (t : ℂ) * I) *
    integerMollifier (movingSigma T k) y N ((movingSigma T k : ℂ) + (t : ℂ) * I) - 1
  let H := productHead (movingSigma T k) y N X
  let R := weightedZetaTail (movingSigma T k) y N X
  let E := 2704 * Real.exp (-2 * (k : ℝ))
  have hid (t : ℝ) : P t = H t + R t := productHead_add_tail hs hy1 hn hx t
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
  have hb : (∫ t in T / 2..T, ‖P t‖ ^ 2) ≤ 2 * (∫ t in T / 2..T, ‖H t‖ ^ 2) + T * E := by
    trans ∫ t in T / 2..T, (2 * ‖H t‖ ^ 2 + 2 * E)
    · apply intervalIntegral.integral_mono_on (by linarith)
        ((hP.norm.pow 2).intervalIntegrable) (hH2.add intervalIntegrable_const)
      intro t hi
      change ‖P t‖ ^ 2 ≤ _
      rw [hid]
      have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (H t) (R t)) 2
      have he : ‖R t‖ ^ 2 ≤ E := tail_bound h t hi
      linarith only [hh, he, sq_nonneg (‖H t‖ - ‖R t‖)]
    · rw [intervalIntegral.integral_add hH2 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      exact le_of_eq (by ring)
  have hp := h.head_bound
  apply hb.trans
  unfold H X N E
  dsimp only at hp
  have hy0 : 0 < y := by linarith
  linarith only [hp, show 0 ≤ T * y ^ (-2 * ((k : ℝ) / Real.log T)) by positivity]

/-- Centering keeps the real part of the full first moment. -/
theorem center :
    sharpBlockMoment (movingSigma T k) y T (scaleLength T y) - T / 2 - scaleEnergy T k y =
      2 * (∫ t in T / 2..T, riemannZeta ((movingSigma T k : ℂ) + (t : ℂ) * I) *
        integerMollifier (movingSigma T k) y (scaleLength T y)
          ((movingSigma T k : ℂ) + (t : ℂ) * I) - 1).re := by
  have ht : 0 < T := by linarith only [h.height]
  let σ := movingSigma T k
  let f := fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * I) *
    integerMollifier σ y (scaleLength T y) ((σ : ℂ) + (t : ℂ) * I)
  let g := fun t => f t - 1
  have hst : T / 2 ≤ T := by linarith
  have hc : ContinuousOn f (uIcc (T / 2) T) := by
    let z := fun t : ℝ => (σ : ℂ) + (t : ℂ) * I
    have hz : Continuous z := by unfold z; fun_prop
    intro t h
    rw [uIcc_of_le hst] at h
    have hn : z t ≠ 1 := by
      intro he
      have hi := congrArg Complex.im he
      simp [z] at hi
      linarith only [ht,h.1,hi]
    exact (((analyticAt_riemannZeta hn).mul (analyticAt_integerMollifier σ y
      (scaleLength T y) (z t))).continuousAt.comp hz.continuousAt).continuousWithinAt
  have hg : ContinuousOn g (uIcc (T / 2) T) := hc.sub continuousOn_const
  have hi : IntervalIntegrable g volume (T / 2) T := hg.intervalIntegrable
  have hre : (∫ t in T / 2..T, (g t).re) = (∫ t in T / 2..T, g t).re :=
    Complex.reCLM.intervalIntegral_comp_comm hi
  have hr : IntervalIntegrable (fun t => 2 * (g t).re) volume (T / 2) T :=
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hg)).intervalIntegrable
  have hq : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume (T / 2) T :=
    (hg.norm.pow 2).intervalIntegrable
  have hM : sharpBlockMoment σ y T (scaleLength T y) = ∫ t in T / 2..T, ‖f t‖ ^ 2 := by
    rfl
  have hid : (∫ t in T / 2..T, ‖f t‖ ^ 2) =
      ∫ t in T / 2..T, (‖g t‖ ^ 2 + 2 * (g t).re + 1) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [g,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.one_re,
      Complex.sub_im,Complex.one_im]
    ring
  rw [hM,hid,intervalIntegral.integral_add (hq.add hr) intervalIntegrable_const,
    intervalIntegral.integral_add hq hr, intervalIntegral.integral_const_mul,
    hre,intervalIntegral.integral_const, smul_eq_mul]
  change (∫ t in T / 2..T, ‖g t‖ ^ 2) + 2 * (∫ t in T / 2..T, g t).re +
    (T - T / 2) * 1 - T / 2 - (∫ t in T / 2..T, ‖g t‖ ^ 2) = 2 * (∫ t in T / 2..T, g t).re
  ring

private theorem linear_bound :
    Real.sqrt T * Real.sqrt (scaleLength T y) ≤ T * Real.exp (-2 * (k : ℝ)) := by
  have ht : 0 < T := by linarith only [h.height]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt (Nat.cast_nonneg _),
    sq (Real.exp _), ← Real.exp_add,show -2 * (k : ℝ) + -2 * k = -(4*k) by ring,
    Real.exp_neg, ← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  have hl : 1 ≤ (Real.log T)^2 := by nlinarith only [h.log_large]
  have hp := le_mul_of_one_le_right (Nat.cast_nonneg (scaleLength T y) : (0:ℝ) ≤ _) hl
  have hq := (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans h.short
  linarith only [mul_le_mul_of_nonneg_left hq ht.le]

end ScaleFits

/-- All analytic errors between the true excess and the centered energy
are of order T exp(-2k), uniformly in the auxiliary Mellin scale. -/
theorem excess_le_scaleEnergy :
    ∃ η Y U C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ T : ℝ, U ≤ T → ∀ k : ℕ, (k : ℝ) / Real.log T ≤ η →
      ∀ y : ℝ, Y ≤ y → ScaleFits T k y →
      4 * Real.pi * rightLogExcessWindow (T / 2) T (movingSigma T k) ≤
        scaleEnergy T k y + C * T * Real.exp (-2 * (k : ℝ)) := by
  obtain ⟨η,Y,D,H,hη,_,hY,hD,hH,hw⟩ :=
    exists_uniform_dyadic_logExcess_le_actual_variable_moment (ε := 1) zero_le_one
  obtain ⟨A,hA,hfirst⟩ := moving_firstMoment_bound
  refine ⟨η,Y,2 * H,2 * A + 2916 + 8 * Real.pi * D,hη,by positivity,?_⟩
  intro T ht k hq y hy h
  obtain ⟨_,hys,hn,_,hmin,hs,hs1⟩ := h.sizes
  have ht1 : 1 < T := by linarith
  have ht0 := zero_lt_one.trans ht1
  have hl := Real.log_pos ht1
  have hl1 : 1 ≤ Real.log T := by linarith only [h.log_large]
  have hy1 := hY.trans_le hy
  have hy0 := zero_lt_one.trans hy1
  let S := T / 2
  let σ := movingSigma T k
  let N := scaleLength T y
  have hS : H ≤ S := by unfold S; linarith
  have hs0 : 0 < S := by linarith only [hH,hS]
  have hst : S ≤ T := by unfold S; linarith
  have h2s : 2 * S = T := by unfold S; ring
  have he := hw S y σ hS hy (add_le_add le_rfl h.strike) (add_le_add le_rfl hq)
  rw [max_eq_left hys] at he
  have hn' : 10 * y * Real.log S ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log hs0 hst)
      (by positivity : 0 ≤ 10 * y)).trans (Nat.le_ceil _)
  have htr := mollifiedSecondMoment_effectiveCutoff_error_le_const hs hy1.le hys hs.le 1 N hn'
  have hj := dyadicJensenExcess_le (E := mollifiedSecondMoment σ y 1 σ S (2 * S) - S) hs0
  have he' := (le_div_iff₀ (by positivity : 0 < 4 * Real.pi)).mp (sub_le_iff_le_add.mpr he)
  rw [h2s] at he' hj htr
  have heq : effectiveCutoffMoment σ y 1 σ S N = sharpBlockMoment σ y T N := by
    unfold effectiveCutoffMoment
    rw [h2s,min_eq_right hmin]
    rfl
  rw [heq] at htr
  have hlin := ((Complex.abs_re_le_norm _).trans
    (hfirst T σ y (by linarith) hs (by unfold σ; linarith) hy1 N hn)).trans
      (mul_le_mul_of_nonneg_left h.linear_bound hA.le)
  have hlog := moving_log_cost ht1 hs1
  rw [moving_power_eq ht0, movingSigma, add_sub_cancel_left, div_mul_cancel₀ _ hl.ne'] at hlog
  have hm := mul_le_mul_of_nonneg_left ((Real.log_le_log hs0 hst).trans hlog)
    (by positivity : 0 ≤ Real.pi * D)
  have hcenter := h.center
  change 4 * Real.pi * rightLogExcessWindow S T σ ≤ _
  unfold σ S N at *
  linarith only [he',hj,(abs_le.mp htr).2,hcenter,(abs_le.mp hlin).2,hm,hl1,hlog]

/-- The full signed residue term has coefficient 128 after division by
the Littlewood factor. No absolute values are taken on that sum. -/
theorem excess_le_scaleRows :
    ∃ η Y U C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ T : ℝ, U ≤ T → ∀ k : ℕ, (k : ℝ) / Real.log T ≤ η →
      ∀ y : ℝ, Y ≤ y → ScaleFits T k y →
      rightLogExcessWindow (T / 2) T (movingSigma T k) ≤
        C * T * (y ^ (-2 * ((k : ℝ) / Real.log T)) + Real.exp (-2 * (k : ℝ))) +
          128 * T * scaleRows T k y := by
  obtain ⟨η,Y,U,A,hη,hA,h⟩ := excess_le_scaleEnergy
  refine ⟨η,Y,U,(256 * Real.pi * 25600 + 2704 + A) / (4 * Real.pi),hη,by positivity,?_⟩
  intro T ht k hk y hy hf
  have ht0 : 0 < T := by linarith only [hf.height]
  have hy0 : 0 < y := by linarith only [hf.sizes.1]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * Real.pi)).mp
  rw [mul_add (4 * Real.pi), show 4 * Real.pi * ((256 * Real.pi * 25600 + 2704 + A) /
      (4 * Real.pi) * T * (y ^ (-2 * ((k : ℝ) / Real.log T)) + Real.exp (-2 * (k : ℝ)))) =
      (256 * Real.pi * 25600 + 2704 + A) * T *
        (y ^ (-2 * ((k : ℝ) / Real.log T)) + Real.exp (-2 * (k : ℝ))) by
          field_simp [Real.pi_ne_zero]]
  linarith only [h T ht k hk y hy hf,hf.energy,
    show 0 ≤ A * T * y ^ (-2 * ((k : ℝ) / Real.log T)) by positivity]

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.excess_le_scaleRows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms excess_le_scaleRows

end RiemannResearch.Analysis.ConreyBaluyot
