/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotProductHead
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotMovingEnergy
import RiemannResearch.Analysis.ConreyBaluyotSharpTwists
import RiemannResearch.Analysis.ConreyBaluyotTwistedMoment
import RiemannResearch.Analysis.ConreyBaluyotEffectiveCutoff
import RiemannResearch.Analysis.ConreyBaluyotLambertMain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The remaining weighted zeta tails

Source: the user-provided moving-energy problem. Cut the product at the
upper height, before estimating. What remains is a sum of actual analytic
zeta remainders at the complementary lengths floor(T/d). No infinite
Dirichlet series for zeta on the evaluation line is used.
-/
noncomputable section
open Complex Filter Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot

def dirichletWave (σ t : ℝ) (n : ℕ) : ℂ :=
  ((n : ℝ) ^ (-σ) : ℝ) * exp (I * t * (-Real.log n))

theorem dirichletWave_mul (σ t : ℝ) {d j : ℕ} (hd : 0 < d) (hj : 0 < j) :
    dirichletWave σ t (j*d) = dirichletWave σ t d * dirichletWave σ t j := by
  unfold dirichletWave
  rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Real.log_mul (by positivity) (by positivity),Complex.ofReal_mul,
    Complex.ofReal_add,neg_add,mul_add,Complex.exp_add]
  ring

private theorem multiple_wave (σ t : ℝ) (X : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ m ∈ Finset.Icc 1 X, if d ∣ m then dirichletWave σ t m else 0) =
      dirichletWave σ t d * ∑ j ∈ Finset.Icc 1 (X / d), dirichletWave σ t j := by
  rw [← Finset.sum_filter,Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun j _ => j * d)
  · intro j hj
    obtain ⟨hj1,hjX⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hj1 hd,(Nat.le_div_iff_mul_le hd).mp hjX⟩,dvd_mul_left d j⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right hd h
  · intro n hn
    obtain ⟨h,hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp h
    exact ⟨n / d,Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hdiv) hd,
      Nat.div_le_div_right h₂⟩,Nat.div_mul_cancel hdiv⟩
  · intro j hj
    exact (dirichletWave_mul σ t hd (Finset.mem_Icc.mp hj).1).symm

def weightedZetaTail (σ y : ℝ) (N X : ℕ) (t : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 N, (mellinRealCoeff σ y d : ℂ) * dirichletWave σ t d *
    (riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
      ∑ j ∈ Finset.Icc 1 (X / d), dirichletWave σ t j)

theorem productHead_expand {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    {N X : ℕ} (hN : 1 ≤ N) (hX : 1 ≤ X) (t : ℝ) :
    productHead σ y N X t + 1 =
      ∑ d ∈ Finset.Icc 1 N, (mellinRealCoeff σ y d : ℂ) * dirichletWave σ t d *
        ∑ j ∈ Finset.Icc 1 (X / d), dirichletWave σ t j := by
  have hc : productDivisorCoeff σ y N 1 = 1 := by
    simp [productDivisorCoeff,Nat.dvd_one,mellinRealCoeff,hN,(weight_re_pos_of_pos hσ hy).ne']
  trans ∑ m ∈ Finset.Icc 1 X, (productDivisorCoeff σ y N m : ℂ) * dirichletWave σ t m
  · have he : (1 : ℂ) = ∑ m ∈ Finset.Icc 1 X, if m = 1 then (1 : ℂ) else 0 := by simp [hX]
    unfold productHead
    conv_lhs => rhs; rw [he]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m = 1
    · subst m
      simp [centeredProductCoeff,dirichletWave,hc]
    · simp [centeredProductCoeff,dirichletWave,hm,mul_assoc]
  · unfold productDivisorCoeff
    simp_rw [Complex.ofReal_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    rw [mul_assoc,← multiple_wave σ t X (Finset.mem_Icc.mp hd).1,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : d ∣ m <;> simp [h]

theorem productHead_add_tail {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 1 < y)
    {N X : ℕ} (hN : 1 ≤ N) (hX : 1 ≤ X) (t : ℝ) :
    let z := (σ : ℂ) + (t : ℂ) * I
    riemannZeta z * integerMollifier σ y N z - 1 =
      productHead σ y N X t + weightedZetaTail σ y N X t := by
  let z := (σ : ℂ) + (t : ℂ) * I
  have hm : integerMollifier σ y N z = ∑ d ∈ Finset.Icc 1 N,
      (mellinRealCoeff σ y d : ℂ) * dirichletWave σ t d := by
    have he := nonstandardMollifier_vertical_eq_sum σ y (sharpExponent y N) σ t
    rw [nonstandardMollifier_eq_integerMollifier,sharpExponent_length hy hN] at he
    rw [show integerMollifier σ y N z = _ from he]
    apply Finset.sum_congr rfl
    intro d hd
    rw [dirichletWave,mellinRealCoeff_eq (zero_lt_one.trans hy) (Finset.mem_Icc.mp hd).1,
      mollifierAmplitude,mul_assoc]
  change riemannZeta z * integerMollifier σ y N z - 1 = _
  have hh := productHead_expand hσ (zero_lt_one.trans hy) hN hX t
  rw [hm,weightedZetaTail]
  simp_rw [mul_sub, Finset.sum_sub_distrib,← Finset.sum_mul,← hh]
  unfold z
  ring

def movingTail (T : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  weightedZetaTail (movingSigma T k) (movingScale T k) (movingLength T k) ⌊T⌋₊ t

def movingTailEnergy (T : ℝ) (k : ℕ) : ℝ :=
  ∫ t in T / 2..T, ‖movingTail T k t‖ ^ 2

theorem movingProduct_split {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      ∀ t : ℝ, movingProduct T k t - 1 = movingHead T k t + movingTail T k t := by
  filter_upwards [movingLength_bounds hB,eventually_gt_atTop (1 : ℝ)] with T hlen ht
  intro k hk hb t
  obtain ⟨hy,hN,_,_⟩ := hlen k hk hb
  have hk0 : 0 < k := by omega
  have hl := Real.log_pos ht
  have hσ : 1 / 2 < movingSigma T k :=
    lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T)
  exact productHead_add_tail hσ (by linarith only [hy] : 1 < movingScale T k)
    hN (Nat.floor_pos.mpr ht.le) t

private theorem integral_sq_add_le {T : ℝ} (ht : 0 < T) (f g : ℝ → ℂ)
    (hf : ContinuousOn f (uIcc (T / 2) T)) (hg : ContinuousOn g (uIcc (T / 2) T)) :
    (∫ t in T / 2..T, ‖f t + g t‖ ^ 2) ≤
      2 * (∫ t in T / 2..T, ‖f t‖ ^ 2) + 2 * (∫ t in T / 2..T, ‖g t‖ ^ 2) := by
  have hF : IntervalIntegrable (fun t => 2 * ‖f t‖ ^ 2) volume (T / 2) T :=
    (continuousOn_const.mul (hf.norm.pow 2)).intervalIntegrable
  have hG : IntervalIntegrable (fun t => 2 * ‖g t‖ ^ 2) volume (T / 2) T :=
    (continuousOn_const.mul (hg.norm.pow 2)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hF hG]
  apply intervalIntegral.integral_mono_on (by linarith)
    (((hf.add hg).norm.pow 2).intervalIntegrable) (hF.add hG)
  intro t _
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f t) (g t)) 2
  change ‖f t + g t‖ ^ 2 ≤ 2 * ‖f t‖ ^ 2 + 2 * ‖g t‖ ^ 2
  linarith only [hh,sq_nonneg (‖f t‖ - ‖g t‖)]

/-- Two inequalities with the same constant, preserving the full remainder. -/
theorem moving_tail_comparison {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingEnergy T k ≤ 2 * movingTailEnergy T k + C * T * Real.exp (-2 * (k : ℝ)) ∧
      movingTailEnergy T k ≤ 2 * movingEnergy T k + C * T * Real.exp (-2 * (k : ℝ)) := by
  obtain ⟨C,hC,h⟩ := moving_head_bound hB
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,movingProduct_split hB,eventually_gt_atTop (0 : ℝ)] with T hh he ht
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
      (movingScale T k) (movingLength T k) (z t))).continuousAt.comp hz.continuousAt).continuousWithinAt
  have hH : ContinuousOn H (uIcc (T / 2) T) := by
    unfold H movingHead productHead
    fun_prop
  have heR : R = fun t => P t + -H t := by
    funext t
    rw [hid]
    ring
  have hR : ContinuousOn R (uIcc (T / 2) T) := heR.symm ▸ hP.add hH.neg
  have h₁ := integral_sq_add_le ht H R hH hR
  have h₂ := integral_sq_add_le ht P (fun t => -H t) hP hH.neg
  have hsub (t : ℝ) : P t + -H t = R t := congrFun heR.symm t
  simp only [← hid] at h₁
  simp only [hsub,norm_neg] at h₂
  have hhead : (∫ t in T / 2..T, ‖H t‖ ^ 2) ≤ C * T * Real.exp (-2 * (k : ℝ)) := hh k hk hb
  change (∫ t in T / 2..T, ‖P t‖ ^ 2) ≤ 2 * (∫ t in T / 2..T, ‖R t‖ ^ 2) + _ ∧
    (∫ t in T / 2..T, ‖R t‖ ^ 2) ≤ 2 * (∫ t in T / 2..T, ‖P t‖ ^ 2) + _
  constructor <;> linarith only [h₁,h₂,hhead]

def MovingTailUpper (B : ℝ) : Prop :=
  ∃ K H : ℝ, 0 ≤ K ∧ ∀ T : ℝ, H ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingTailEnergy T k ≤ K * T * Real.exp (-2 * (k : ℝ))

theorem moving_energy_iff_tail {B : ℝ} (hB : 0 < B) :
    MovingEnergyUpper B ↔ MovingTailUpper B := by
  obtain ⟨C,hC,h⟩ := moving_tail_comparison hB
  obtain ⟨U,hU⟩ := eventually_atTop.mp h
  constructor
  · rintro ⟨K,H,hK,he⟩
    refine ⟨2*K+C,max H U,by positivity,?_⟩
    intro T ht hd k hk hb
    have hr := (hU T ((le_max_right _ _).trans ht) k hk hb).2
    linarith only [hr,he T ((le_max_left _ _).trans ht) hd k hk hb]
  · rintro ⟨K,H,hK,he⟩
    refine ⟨2*K+C,max H U,by positivity,?_⟩
    intro T ht hd k hk hb
    have hr := (hU T ((le_max_right _ _).trans ht) k hk hb).1
    linarith only [hr,he T ((le_max_left _ _).trans ht) hd k hk hb]

end RiemannResearch.Analysis.ConreyBaluyot
