/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotTaperedProduct
import RiemannResearch.Analysis.ConreyBaluyotMovingEnergy
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotProductTail

/-!
# Remove the analytic zeta tails from the moving energy problem

Source: the moving energy question, the Euler and averaging estimates of
ConreyBaluyotTaperedProduct, and the shortness of movingClip. The cutoff
X = T³N balances the integrated pole with the Euler errors. Its pointwise
approximation error saves every prescribed power of the logarithm.
-/
noncomputable section
open Complex Filter Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

def balancedLength (T : ℝ) (N : ℕ) : ℝ := T ^ 2 * (T * N)

theorem balancedLength_large {T : ℝ} (ht : 2 ≤ T) (N : ℕ) :
    2 * N ≤ balancedLength T N := by
  have h : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg N)).trans
    (le_mul_of_one_le_left (mul_nonneg (by linarith) (Nat.cast_nonneg _)) h)

theorem balancedLength_error {T : ℝ} (ht : 2 ≤ T) (hl : 1 ≤ Real.log T)
    {N : ℕ} (hn : 1 ≤ N) (hnt : (N : ℝ) ≤ T) :
    N * (12 * T / Real.sqrt (balancedLength T N)) +
      (1 + Real.log N) * (20 * Real.sqrt (balancedLength T N) / T ^ 2) ≤
      52 * (Real.sqrt N / Real.sqrt T * Real.log T) := by
  have ht0 : 0 < T := by linarith
  have hn0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hr := Real.sqrt_pos.mpr ht0
  have hn' := Real.sqrt_pos.mpr hn0
  have he : Real.sqrt (balancedLength T N) = T * (Real.sqrt T * Real.sqrt N) := by
    rw [balancedLength, Real.sqrt_mul (by positivity), Real.sqrt_sq ht0.le,
      Real.sqrt_mul ht0.le]
  rw [he]
  have hc : N * (12 * T / (T * (Real.sqrt T * Real.sqrt N))) =
      12 * (Real.sqrt N / Real.sqrt T) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
  have hd : 20 * (T * (Real.sqrt T * Real.sqrt N)) / T ^ 2 =
      20 * (Real.sqrt N / Real.sqrt T) := by
    field_simp
    rw [Real.sq_sqrt ht0.le]
  rw [hc, hd]
  have h0 : 0 ≤ Real.sqrt N / Real.sqrt T := by positivity
  linarith only [mul_le_mul_of_nonneg_right hl h0,
    mul_le_mul_of_nonneg_right (Real.log_le_log hn0 hnt) h0]

def movingTaper (T : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  taperedProduct (movingSigma T k) (movingScale T k) (movingLength T k)
    (balancedLength T (movingLength T k)) t

theorem movingTaper_error {B : ℝ} (hB : 0 < B) (A : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
    ∀ t ∈ Icc (T / 2) T,
      ‖movingProduct T k t - 1 - movingTaper T k t‖ * (Real.log T) ^ A ≤ 52 := by
  filter_upwards [movingLength_bounds hB, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_movingClip_short hB ((1 + A) + (1 + A))] with T hlen ht hl hcap hclip
  intro k hk hb t hit
  let N := movingLength T k
  obtain ⟨hy,hn,_,hnt⟩ := hlen k hk hb
  have ht0 : 0 < T := by linarith
  have hl0 : 0 < Real.log T := by linarith
  have hk0 : 0 < k := by omega
  have hs : 1 / 2 < movingSigma T k := lt_add_of_pos_right _
    (by positivity : 0 < (k : ℝ) / Real.log T)
  rw [← mul_div_assoc] at hcap
  have hs' : movingSigma T k ≤ 1 := by
    unfold movingSigma
    linarith only [(div_le_div_of_nonneg_right hb hl0.le).trans hcap]
  have h := (taperedProduct_error hs hs' (by linarith only [hy] : 1 < movingScale T k)
    hn (balancedLength_large ht N) ht hit.1 hit.2).trans (balancedLength_error ht hl hn hnt)
  have hN : (N : ℝ) ≤ movingClip T k := by
    exact_mod_cast (show N ≤ movingClip T k from min_le_right _ _)
  have hpow := (mul_le_mul_of_nonneg_right hN
    (Real.rpow_nonneg hl0.le ((1+A)+(1+A)))).trans (hclip k hk hb)
  rw [Real.rpow_add hl0, Real.rpow_add hl0 1, Real.rpow_one] at hpow
  have haux : Real.sqrt N * (Real.log T * (Real.log T) ^ A) ≤ Real.sqrt T := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt ht0.le, sq]
    exact hpow
  apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hl0.le A)).trans
  calc
    _ = 52 * ((Real.sqrt N * (Real.log T * Real.log T ^ A)) / Real.sqrt T) := by ring
    _ ≤ 52 := mul_le_of_le_one_right (by norm_num)
      ((div_le_one (Real.sqrt_pos.mpr ht0)).mpr haux)

theorem movingTaper_sq_error {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
    ∀ t ∈ Icc (T / 2) T,
      ‖movingProduct T k t - 1 - movingTaper T k t‖ ^ 2 ≤
        2704 * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [movingTaper_error hB B, eventually_gt_atTop (1 : ℝ)] with T h ht
  intro k hk hb t hit
  have hh := h k hk hb t hit
  rw [Real.rpow_def_of_pos (Real.log_pos ht)] at hh
  have ha := (le_div_iff₀ (Real.exp_pos _)).mpr hh
  rw [div_eq_mul_inv, ← Real.exp_neg] at ha
  have he := ha.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show -(Real.log (Real.log T) * B) ≤ -(k : ℝ) by linarith only [hb]))
    (by norm_num : (0 : ℝ) ≤ 52))
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show -(k : ℝ) + -(k : ℝ) = -2 * k by ring]
  norm_num

/-- Remove the already controlled frequencies through the upper height. -/
def movingHigh (T : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  movingTaper T k t - movingHead T k t

def movingHighEnergy (T : ℝ) (k : ℕ) : ℝ :=
  ∫ t in T / 2..T, ‖movingHigh T k t‖ ^ 2

private theorem compare_mean {T D : ℝ} (ht : 0 < T) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (uIcc (T / 2) T)) (hg : ContinuousOn g (uIcc (T / 2) T))
    (h : ∀ t ∈ Icc (T / 2) T, ‖f t - g t‖ ^ 2 ≤ D) :
    (∫ t in T / 2..T, ‖f t‖ ^ 2) ≤ 2 * (∫ t in T / 2..T, ‖g t‖ ^ 2) + T * D := by
  have hi : IntervalIntegrable (fun t => 2 * ‖g t‖ ^ 2) volume (T / 2) T :=
    (continuousOn_const.mul (hg.norm.pow 2)).intervalIntegrable
  have hc : IntervalIntegrable (fun _ : ℝ => 2 * D) volume (T / 2) T := intervalIntegrable_const
  calc
    _ ≤ ∫ t in T / 2..T, (2 * ‖g t‖ ^ 2 + 2 * D) := by
      apply intervalIntegral.integral_mono_on (by linarith) (hf.norm.pow 2).intervalIntegrable
        (hi.add hc)
      intro t hit
      have ht' := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (f t) (g t)) 2
      change ‖f t‖ ^ 2 ≤ 2 * ‖g t‖ ^ 2 + 2 * D
      linarith only [ht', h t hit, sq_nonneg (‖f t - g t‖ - ‖g t‖)]
    _ = _ := by
      rw [intervalIntegral.integral_add hi hc, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      ring

theorem movingTail_compare_high {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingTailEnergy T k ≤ 2 * movingHighEnergy T k + 2704 * T * Real.exp (-2 * (k : ℝ)) ∧
      movingHighEnergy T k ≤ 2 * movingTailEnergy T k + 2704 * T * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [movingTaper_sq_error hB, movingProduct_split hB, eventually_gt_atTop (0 : ℝ)]
    with T hh he ht
  intro k hk hb
  let P := fun t => movingProduct T k t - 1
  let H := movingHead T k
  let R := movingTail T k
  have hid (t : ℝ) : P t = H t + R t := he k hk hb t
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
      (movingScale T k) (movingLength T k) (z t))).continuousAt.comp
        hz.continuousAt).continuousWithinAt
  have hH : ContinuousOn H (uIcc (T / 2) T) := by
    unfold H movingHead productHead
    fun_prop
  have heR : R = fun t => P t + -H t := by
    funext t
    rw [hid]
    ring
  have hR : ContinuousOn R (uIcc (T / 2) T) := heR.symm ▸ hP.add hH.neg
  have hG : ContinuousOn (movingHigh T k) (uIcc (T / 2) T) := by
    apply ContinuousOn.sub _ hH
    unfold movingTaper taperedProduct
    fun_prop
  have heq (t : ℝ) : R t - movingHigh T k t = P t - movingTaper T k t := by
    change R t - (movingTaper T k t - H t) = _
    rw [hid]
    ring
  have hdiff (t : ℝ) (hit : t ∈ Icc (T / 2) T) :
      ‖R t - movingHigh T k t‖ ^ 2 ≤ 2704 * Real.exp (-2 * (k : ℝ)) := by
    rw [heq]
    exact hh k hk hb t hit
  have h₁ := compare_mean ht hR hG hdiff
  have h₂ := compare_mean ht hG hR (D := 2704 * Real.exp (-2 * (k : ℝ))) (by
    intro t hit
    rw [norm_sub_rev]
    exact hdiff t hit)
  rw [show 2704 * T * Real.exp (-2 * (k : ℝ)) = T * (2704 * Real.exp (-2 * (k : ℝ))) by ring]
  exact ⟨h₁,h₂⟩

def MovingHighUpper (B : ℝ) : Prop :=
  ∃ K H : ℝ, 0 ≤ K ∧ ∀ T : ℝ, H ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingHighEnergy T k ≤ K * T * Real.exp (-2 * (k : ℝ))

theorem moving_energy_iff_high {B : ℝ} (hB : 0 < B) :
    MovingEnergyUpper B ↔ MovingHighUpper B := by
  rw [moving_energy_iff_tail hB]
  have h := movingTail_compare_high hB
  obtain ⟨U,hU⟩ := eventually_atTop.mp h
  constructor
  · rintro ⟨K,H,hK,he⟩
    refine ⟨2*K+2704,max H U,by positivity,?_⟩
    intro T ht hd k hk hb
    have hr := (hU T ((le_max_right _ _).trans ht) k hk hb).2
    linarith only [hr,he T ((le_max_left _ _).trans ht) hd k hk hb]
  · rintro ⟨K,H,hK,he⟩
    refine ⟨2*K+2704,max H U,by positivity,?_⟩
    intro T ht hd k hk hb
    have hr := (hU T ((le_max_right _ _).trans ht) k hk hb).1
    linarith only [hr,he T ((le_max_left _ _).trans ht) hd k hk hb]

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.movingTaper_error' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms movingTaper_error

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.moving_energy_iff_high' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_energy_iff_high

end RiemannResearch.Analysis.ConreyBaluyot
