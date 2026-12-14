/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotFlexibleScale
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotMovingCutoff
import RiemannResearch.Analysis.ConreyBaluyotLambertL1
import RiemannResearch.Analysis.ActualMovingSlopeTwoDetector
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing the diagonal and absolute residue bound

Source: the moving Selberg excess problem. In the two terms of the
finite estimate, write L = log T and y = T^((1+b)/2). Equating
exp(-(1+b)k) and (k/L) exp(bL-2k) gives b = (k+log(L/k))/(L+k).
The resulting gain is substantial for k much larger than sqrt L.
At k of order log L it tends to a factor of one and gives no
improvement by a fixed positive increment of the slope.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

def balanceGain (T : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + Real.log (Real.log T / k)) / (Real.log T + k)

def powerScale (T a : ℝ) : ℝ := Real.exp ((a / 2) * Real.log T)

/-- The two dimensionless costs agree exactly, including the factor k/L. -/
theorem balance_identity {T : ℝ} (ht : 1 < T) {k : ℕ} (hk : 0 < k) :
    let a := 1 + balanceGain T k
    let y := powerScale T a
    y ^ (-2 * ((k : ℝ) / Real.log T)) = Real.exp (-a * (k : ℝ)) ∧
    T ^ (-(2 * movingSigma T k)) * y ^ 2 * (2 * movingSigma T k - 1) =
      2 * Real.exp (-a * (k : ℝ)) := by
  intro a y
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hk0 : 0 < (k : ℝ) := by positivity
  have hy : 0 < y := Real.exp_pos _
  have hf : balanceGain T k * (Real.log T + k) = k + Real.log (Real.log T / k) :=
    div_mul_cancel₀ _ (by positivity)
  have hg : Real.log T * (-(2 * movingSigma T k)) + (a / 2 * Real.log T + a / 2 * Real.log T) =
      -a * (k : ℝ) + Real.log (Real.log T / k) := by
    unfold a movingSigma
    have hs : Real.log T * ((k : ℝ) / Real.log T) = k := by field_simp
    linarith only [hf,hs]
  constructor
  · rw [Real.rpow_def_of_pos hy,show Real.log y = a / 2 * Real.log T by
      unfold y powerScale; rw [Real.log_exp]]
    congr 1
    field_simp
  · rw [Real.rpow_def_of_pos ht0,show y = Real.exp (a / 2 * Real.log T) by rfl,
      sq, ← Real.exp_add, ← Real.exp_add, hg, Real.exp_add,
      Real.exp_log (by positivity : 0 < Real.log T / k)]
    unfold movingSigma
    field_simp
    ring

private theorem eventually_log_cube :
    ∀ᶠ T : ℝ in atTop, 12 * (Real.log T)^3 ≤ Real.exp (Real.log T * (1 / 12)) := by
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
    (Real.tendsto_log_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 12))
  filter_upwards [hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 20736)] with T h
  change (Real.log T * (1 / 12)) ^ 3 * Real.exp (-(Real.log T * (1 / 12))) ≤ 1 / 20736 at h
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at h
  linarith only [h]

/-- Every scale in this continuum is admissible on a range of fixed
positive width in the real part. -/
theorem eventually_powerScale_fits :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ Real.log T / 16 →
      ∀ a ∈ Icc (1 : ℝ) (4 / 3), ScaleFits T k (powerScale T a) := by
  filter_upwards [eventually_ge_atTop (8 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 16,
    eventually_log_cube] with T ht hl hc k hk hcap a ha
  have ht0 : 0 < T := by linarith
  have hl0 : 0 < Real.log T := by linarith
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let y := powerScale T a
  have hy : 0 < y := Real.exp_pos _
  have hlow : Real.log T / 2 ≤ a / 2 * Real.log T := by
    linarith only [mul_le_mul_of_nonneg_right ha.1 hl0.le]
  have hyL : 11 * Real.log T ≤ y := by
    apply le_trans _ (Real.exp_le_exp.mpr (show Real.log T * (1/12) ≤
      a / 2 * Real.log T by linarith))
    apply le_trans _ hc
    have hsq : 1 ≤ (Real.log T)^2 := by nlinarith only [hl]
    linarith only [mul_le_mul_of_nonneg_left hsq hl0.le,hl0]
  refine ⟨ht,by linarith,hk,(div_le_iff₀ hl0).mpr (by linarith),hyL,?_,?_⟩
  · rw [powerScale,Real.log_exp, div_le_div_iff₀ (by linarith : 0 < a / 2 * Real.log T) hl0]
    linarith only [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_right hk2 hl0.le]
  have hn : (scaleLength T y : ℝ) ≤ 12 * y * Real.log T := by
    have he := Nat.ceil_lt_add_one (show 0 ≤ 10 * y * Real.log T by positivity)
    have h1 : 1 ≤ y * Real.log T := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    unfold scaleLength
    linarith only [he,h1]
  calc
    _ ≤ 12 * y * Real.log T * (Real.log T)^2 * Real.exp (4 * k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) (Real.exp_pos _).le
    _ = 12 * (Real.log T)^3 * y * Real.exp (4 * k) := by ring
    _ ≤ Real.exp (Real.log T * (1 / 12)) * y * Real.exp (4 * k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hy.le) (Real.exp_pos _).le
    _ ≤ T := by
      unfold y powerScale
      rw [← Real.exp_add,← Real.exp_add]
      exact (Real.exp_le_exp.mpr (show _ ≤ Real.log T by
        linarith only [mul_le_mul_of_nonneg_right ha.2 hl0.le,hcap])).trans_eq (Real.exp_log ht0)

theorem balanceGain_range {T : ℝ} (hl : 16 ≤ Real.log T)
    {k : ℕ} (hk : 2 ≤ k) (hc : (k : ℝ) ≤ Real.log T / 16) :
    0 < balanceGain T k ∧ 1 + balanceGain T k ≤ 4 / 3 := by
  have hl0 : 0 < Real.log T := by linarith
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hh := Real.log_nonneg ((one_le_div hk0).mpr (by linarith : (k : ℝ) ≤ Real.log T))
  have hh' := Real.log_le_sub_one_of_pos (show 0 < Real.log T / k / 2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hh'
  have hu : Real.log T / k ≤ Real.log T / 2 :=
    div_le_div_of_nonneg_left hl0.le (by norm_num) hk'
  have he : Real.log (Real.log T / k) ≤ Real.log T / 4 := by
    linarith only [hh',hu,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold balanceGain
  refine ⟨by positivity,?_⟩
  have hd : 0 < Real.log T + k := by positivity
  rw [← le_sub_iff_add_le', div_le_iff₀ hd]
  linarith only [he,hc,hl0]

/-- Uniform energy on a power range of strikes. No hypothesis on signed
residue cancellation occurs here. -/
theorem balanced_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ Real.log T / 16 →
      let a := 1 + balanceGain T k
      scaleEnergy T k (powerScale T a) ≤ C * T * Real.exp (-a * (k : ℝ)) := by
  let D := 256 * Real.pi * 25600 + 2704
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2 * D + 512 * Real.pi * 12288, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 16,
    eventually_powerScale_fits] with T ht hl hfit k hk hc a
  have ht0 := zero_lt_one.trans ht
  obtain ⟨hb,ha⟩ := balanceGain_range hl hk hc
  have hf := hfit k hk hc a ⟨le_add_of_nonneg_right hb.le,ha⟩
  obtain ⟨_,_,_,_,_,hs,hs1⟩ := hf.sizes
  have hy : 0 < powerScale T a := Real.exp_pos _
  obtain ⟨hp,hr⟩ := balance_identity ht (show 0 < k by omega)
  have hu : scaleRows T k (powerScale T a) ≤ 12288 * Real.exp (-a * (k : ℝ)) := by
    unfold scaleRows
    dsimp only
    apply (le_abs_self _).trans
    apply (residueRows_l1 ht0 hs (by linarith only [hs1]) hy hf.weight_lower _ _ _).trans_eq
    change T ^ (-(2 * movingSigma T k)) * powerScale T a ^ 2 * (2 * movingSigma T k - 1) =
      2 * Real.exp (-a * (k : ℝ)) at hr
    linarith only [hr]
  have he : Real.exp (-2 * (k : ℝ)) ≤ Real.exp (-a * (k : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold a; linarith only [ha])
      (Nat.cast_nonneg (α := ℝ) k))
  apply hf.energy.trans
  change powerScale T a ^ (-2 * ((k : ℝ) / Real.log T)) = Real.exp (-a * (k : ℝ)) at hp
  rw [hp]
  change D * T * _ + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos hD ht0).le,
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ Real.pi * T)]

/-- Quantitative excess on an interval proportional to log T. The width
is fixed by the uniform Littlewood estimate, and may be chosen positive. -/
theorem balanced_excess :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ η * Real.log T →
      rightLogExcessWindow (T / 2) T (movingSigma T k) ≤
        C * T * Real.exp (-(1 + balanceGain T k) * (k : ℝ)) := by
  obtain ⟨η,Y,U,A,hη,hA,h⟩ := excess_le_scaleEnergy
  obtain ⟨D,hD,hd⟩ := balanced_energy
  refine ⟨min η (1/16), (A+D)/(4 * Real.pi), by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop U, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 16 Y),eventually_powerScale_fits,hd]
    with T hu ht hL hfit he k hk hc
  have hl := (le_max_left _ _).trans hL
  have hl0 := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  have hq := (div_le_iff₀ hl0).mpr hc
  have h16 : (k : ℝ) ≤ Real.log T / 16 := by
    linarith only [(div_le_iff₀ hl0).mp (hq.trans (min_le_right _ _))]
  obtain ⟨hb,ha⟩ := balanceGain_range hl hk h16
  let a := 1 + balanceGain T k
  have hf := hfit k hk h16 a ⟨le_add_of_nonneg_right hb.le,ha⟩
  have hy : Y ≤ powerScale T a := by linarith only [hf.large, (le_max_right _ _).trans hL, hl0]
  have hw := h T hu k (hq.trans (min_le_left _ _)) _ hy hf
  have hex : Real.exp (-2 * (k : ℝ)) ≤ Real.exp (-(1 + balanceGain T k) * (k : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [ha])
      (Nat.cast_nonneg (α := ℝ) k))
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * Real.pi)).mp
  rw [show 4 * Real.pi * ((A+D)/(4 * Real.pi) * T *
      Real.exp (-(1 + balanceGain T k) * (k : ℝ))) =
      (A+D) * T * Real.exp (-(1 + balanceGain T k) * (k : ℝ)) by field_simp [Real.pi_ne_zero]]
  unfold a at hw
  linarith only [hw, he k hk h16, mul_le_mul_of_nonneg_left hex (mul_pos hA ht0).le]

theorem balanced_excess_moving (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      rightLogExcessWindow (T / 2) T (movingSigma T k) ≤
        C * T * Real.exp (-(1 + balanceGain T k) * (k : ℝ)) := by
  obtain ⟨η,C,hη,hC,h⟩ := balanced_excess
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ),
    (moving_ratio_tendsto_zero B).eventually_le_const hη] with T hh ht hb k hk hkb
  rw [← mul_div_assoc] at hb
  exact hh k hk (hkb.trans ((div_le_iff₀ (Real.log_pos ht)).mp hb))

/-- This lower bound is for the two *majorants*. It gives no lower bound
on the actual signed remainder or on the excess of the zeros. -/
theorem balance_minimax {T : ℝ} (ht : 1 < T) {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 < y) :
    Real.exp (-(1 + balanceGain T k) * (k : ℝ)) ≤
      max (y ^ (-2 * ((k : ℝ) / Real.log T)))
        (T ^ (-(2 * movingSigma T k)) * y ^ 2 * (2 * movingSigma T k - 1) / 2) := by
  let z := powerScale T (1 + balanceGain T k)
  have hz : 0 < z := Real.exp_pos _
  have hl := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  obtain ⟨hp,hr⟩ := balance_identity ht hk
  rcases le_total y z with h|h
  · apply le_max_of_le_left
    rw [← hp]
    exact Real.rpow_le_rpow_of_nonpos hy h
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  · apply le_max_of_le_right
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2),mul_comm,← hr]
    have hs : 0 ≤ 2 * movingSigma T k - 1 := by
      unfold movingSigma
      linarith only [show 0 ≤ (k : ℝ) / Real.log T by positivity]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le h 2) (by positivity)) hs

/-- Uniformly on any fixed log-log grid the extra amount in the exponent
is eventually below any prescribed positive number. -/
theorem balanceGain_moving_small {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      balanceGain T k * k ≤ ε := by
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hlim.eventually_le_const (show 0 < ε / ((B + 1) * B) by positivity)]
    with T hl h k hk hb
  have hl0 := zero_lt_one.trans_le hl
  have hj := Real.log_nonneg hl
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 := zero_lt_one.trans_le hk1
  have hu := Real.log_le_log (div_pos hl0 hk0) (div_le_self hl0.le hk1)
  change (Real.log (Real.log T)) ^ 2 * Real.exp (-Real.log (Real.log T)) ≤
    ε / ((B + 1) * B) at h
  rw [Real.exp_neg,Real.exp_log hl0,← div_eq_mul_inv,
    div_le_div_iff₀ hl0 (by positivity)] at h
  have hnum := mul_le_mul (add_le_add hb hu) hb hk0.le
    (by positivity : 0 ≤ B * Real.log (Real.log T) + Real.log (Real.log T))
  rw [balanceGain,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < Real.log T + k)]
  linarith only [h,hnum,mul_nonneg hε.le hk0.le]

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.balanced_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms balanced_energy

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.balanced_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms balanced_excess

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.balanced_excess_moving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms balanced_excess_moving

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.balance_minimax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms balance_minimax

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.balanceGain_moving_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms balanceGain_moving_small

end RiemannResearch.Analysis.ConreyBaluyot
