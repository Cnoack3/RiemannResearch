/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotScaleCorner
import RiemannResearch.Analysis.ConreyBaluyotBalancedScale
import RiemannResearch.Analysis.ConreyBaluyotFlexibleScale
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotProductHead
import RiemannResearch.Analysis.ActualSelbergNearExcessCriterion
import RiemannResearch.Analysis.ActualMovingExcessGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import RiemannResearch.Analysis.ConreyBaluyotPowerDepth
import Mathlib.Tactic.LinearCombination

/-!
# The signed sum at Mellin length T^(9/16)

The negative side is on the 9 / 8 scale by positivity of the head energy.
On the upper side the product prefix costs O(H) in units of that scale,
apart from a fourth power of log T. Balancing against the weighted tail
gives a height cost T^(1 / 16) instead of T^(1/8). The shorter sufficient
test at the end still requires cancellation inside the remaining square.

Source: the user's signed-sum problem and the project's moving-depth
split (ConreyBaluyotWeightedMoving). Here k and the length exponent
are independent, including k = 2.
-/
noncomputable section
open Filter Set
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

/-- Exact target normalization for the diagonal at the fixed power. -/
theorem nine_eighths_diagonal {T : ℝ} (ht : 1 < T) (k : ℕ) :
    powerScale T (9 / 8) ^ (-2 * ((k : ℝ) / Real.log T)) = Real.exp (-(9 / 8) * k) := by
  have hl := Real.log_pos ht
  rw [Real.rpow_def_of_pos (show 0 < powerScale T (9 / 8) from Real.exp_pos _),
    powerScale, Real.log_exp]
  congr 1
  field_simp

/-- The entire negative side is on the desired scale. Keep the nonnegative
head integral until the final inequality. -/
theorem nine_eighths_corner_lower {T : ℝ} {k : ℕ}
    (h : ScaleFits T k (powerScale T (9 / 8))) :
    -26768 * Real.exp (-(9 / 8) * k) ≤ cornerPrefix T k (powerScale T (9 / 8)) (9 / 8) := by
  have ht : 1 < T := by linarith only [h.height]
  have he : Real.exp (-2 * (k : ℝ)) ≤ Real.exp (-(9 / 8) * k) :=
    Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  have hp := h.head_bound
  dsimp only at hp
  rw [nine_eighths_diagonal ht] at hp
  have hi := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
    (show T / 2 ≤ T by linarith)
    (fun t _ => sq_nonneg ‖productHead (movingSigma T k) (powerScale T (9 / 8))
      (scaleLength T (powerScale T (9 / 8)))
      (eulerProductCut T (scaleLength T (powerScale T (9 / 8)))) t‖)
  have hx := nonneg_of_mul_nonneg_right (hi.trans hp)
    (show 0 < 128 * Real.pi * T by positivity)
  linarith only [he, hx, (abs_le.mp (h.corner_approx (9 / 8))).2]

/-- Balancing the signed prefix against the Fourier tail costs one
sixteenth of a height power. The exponential tilt below retains the
extra H^(-2k/L) coming from the actual abscissa. -/
def splitNine (T : ℝ) (k : ℕ) : ℝ :=
  Real.exp (Real.log T / 16 - k / 2) * Real.sqrt k * Real.log T

theorem splitNine_normalization {T : ℝ} (ht : 1 < T) (k : ℕ) :
    splitNine T k * Real.exp (-(9 / 8) * k) =
    T ^ (1 / 16 : ℝ) * Real.sqrt k * Real.log T * Real.exp (-(13 / 8) * k) := by
  rw [splitNine, Real.rpow_def_of_pos (zero_lt_one.trans ht)]
  rw [show Real.log T * (1 / 16) = Real.log T / 16 by ring]
  have he : Real.exp (Real.log T / 16 - k / 2) * Real.exp (-(9 / 8) * k) =
      Real.exp (Real.log T / 16) * Real.exp (-(13 / 8) * k) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  linear_combination (Real.sqrt k * Real.log T) * he

private theorem cost_nine {T : ℝ} {k : ℕ} (h : ScaleFits T k (powerScale T (9 / 8))) :
    cornerCost T k (powerScale T (9 / 8)) (9 / 8) ≤
      7744 * splitNine T k ^ 2 * Real.exp (k / 8 : ℝ) := by
  let y := powerScale T (9 / 8)
  have ht : 1 < T := by linarith only [h.height]
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hy : 36 ≤ y := h.sizes.1
  have hy0 : 0 < y := by linarith
  have hn : (scaleLength T y : ℝ) ≤ 11 * y * Real.log T := by
    have h1 : 1 ≤ y * Real.log T :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith only [h.log_large])
    unfold scaleLength
    linarith only [h1, Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * y * Real.log T)]
  unfold cornerCost
  rw [div_le_iff₀ (by positivity)]
  trans 64 * (11 * y * Real.log T) ^ 2 * k
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2) (by norm_num)) (by positivity)
  have hid : y ^ 2 = Real.exp (Real.log T / 16 - k / 2)^2 *
      Real.exp (k / 8 : ℝ) * (T * Real.exp ((2 - 9 / 8) * k)) := by
    unfold y powerScale
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      show T * Real.exp ((2 - 9 / 8) * k) = Real.exp (Real.log T + (2 - 9 / 8) * k) by
        rw [Real.exp_add, Real.exp_log ht0], ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, mul_pow, hid, splitNine, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  exact le_of_eq (by ring)

private theorem cost_nine_balanced {T : ℝ} {k : ℕ}
    (h : ScaleFits T k (powerScale T (9 / 8))) (hk : (k : ℝ) ^ 2 ≤ Real.log T) :
    cornerCost T k (powerScale T (9 / 8)) (9 / 8) ≤
      7744 * Real.exp 1 * splitNine T k * splitNine T k ^ (2 * movingSigma T k) := by
  have ht : 1 < T := by linarith only [h.height]
  have hl := Real.log_pos ht
  have hk1 : 1 ≤ Real.sqrt k := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ k by
      exact_mod_cast (show 1 ≤ k by have := h.depth; omega))
  have hv : Real.exp (Real.log T / 16 - k / 2) ≤ splitNine T k :=
    (le_mul_of_one_le_right (Real.exp_pos _).le hk1).trans
      (le_mul_of_one_le_right (by positivity) (by linarith only [h.log_large]))
  have hv0 := (Real.exp_pos _).trans_le hv
  have he : Real.exp (k / 8 : ℝ) ≤
      Real.exp 1 * splitNine T k ^ (2 * movingSigma T k - 1) := by
    have hs : 0 ≤ 2 * movingSigma T k - 1 := by linarith only [h.sizes.2.2.2.2.2.1]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.exp_pos _).le hv hs)
      (Real.exp_pos 1).le)
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add, Real.exp_le_exp]
    rw [show (Real.log T / 16 - k / 2) * (2 * movingSigma T k - 1) =
        (k : ℝ) / 8 - (k : ℝ) ^ 2 / Real.log T by unfold movingSigma; field_simp; ring]
    linarith only [(div_le_one hl).mpr hk]
  apply (cost_nine h).trans
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 7744 * splitNine T k ^ 2)).trans_eq
  rw [Real.rpow_sub hv0, Real.rpow_one]
  field_simp

/-- Nonasymptotic upper bound with all parameters and constants exposed. -/
theorem nine_eighths_split_bound {T : ℝ} {k : ℕ}
    (h : ScaleFits T k (powerScale T (9 / 8))) (hk : (k : ℝ) ^ 2 ≤ Real.log T)
    (hv : 1 ≤ splitNine T k) :
    |cornerPrefix T k (powerScale T (9 / 8)) (9 / 8)| ≤
      (1296 + 400 * 7744 * Real.exp 1) * splitNine T k * Real.exp (-(9 / 8) * k) +
        32 * Real.log T ^ 4 := by
  let V := splitNine T k
  let H := ⌈V⌉₊
  let y := powerScale T (9 / 8)
  let z := Real.exp (-(9 / 8) * k)
  have ht : 1 < T := by linarith only [h.height]
  have hv0 : 0 < V := zero_lt_one.trans_le hv
  have hz : 0 < z := Real.exp_pos _
  have hH : V ≤ (H : ℝ) := Nat.le_ceil _
  have hH1 := Nat.one_le_cast.mp (hv.trans hH)
  have hH2 : (H : ℝ) ≤ 2 * V := by
    change 1 ≤ V at hv
    unfold H
    linarith only [hv, Nat.ceil_lt_add_one hv0.le]
  have hp : |scalePrefix T k y H| ≤ 128 * V * z + 32 * Real.log T ^ 4 := by
    have he : Real.exp (-2 * (k : ℝ)) ≤ z :=
      Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k])
    have hh := h.prefix_bound H
    rw [nine_eighths_diagonal ht] at hh
    apply hh.trans
    change 4 * (H : ℝ) * (8*z + 8 * Real.exp (-2 * (k : ℝ))) + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg H),
      mul_le_mul_of_nonneg_right hH2 hz.le]
  have hs : 0 < 2 * movingSigma T k := by linarith only [h.sizes.2.2.2.2.2.1]
  have hq : |scaleRows T k y - scalePrefix T k y H| ≤ 400 * 7744 * Real.exp 1 * V * z := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < V ^ (2 * movingSigma T k))
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv0.le hH hs.le) (abs_nonneg _)).trans
    apply (h.prefix_tail_power (9 / 8) hH1).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cost_nine_balanced h hk)
      (by norm_num : (0:ℝ) ≤ 400)) hz.le).trans_eq
    unfold V z
    ring
  have hr : |cornerPrefix T k y (9 / 8) - scaleRows T k y| ≤ 1168 * z := by
    rw [abs_sub_comm]
    exact h.corner_approx _
  have hu (a b : ℝ) : |a| ≤ |a-b| + |b| := by simpa using abs_add_le (a-b) b
  apply (hu _ (scaleRows T k y)).trans
  have hi := hu (scaleRows T k y) (scalePrefix T k y H)
  change 1 ≤ V at hv
  change _ ≤ (1296 + 400 * 7744 * Real.exp 1) * V * z + _
  linarith only [hr,hq,hp,hi,mul_le_mul_of_nonneg_right hv hz.le]

private theorem square_strike_nine {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, (k : ℝ) ≤ B * Real.log (Real.log T) →
      (k : ℝ) ^ 2 ≤ Real.log T := by
  have hl := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hl.eventually_le_const
    (by positivity : (0 : ℝ) < 1 / B ^ 2)] with T ht h
  intro k hb
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans
  simp only [Function.comp_apply] at h
  rw [Real.exp_neg, Real.exp_log (Real.log_pos ht), ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.log_pos ht) (by positivity)] at h
  linarith only [h]

private theorem splitNine_large (B : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      Real.log T ^ 4 ≤ splitNine T k * Real.exp (-(9 / 8) * k) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (moving_ratio_tendsto_zero (4 + 13 / 8 * B)).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 16)] with T ht hl1 h
  intro k hk hb
  have hl := Real.log_pos ht
  rw [← mul_div_assoc, div_le_iff₀ hl] at h
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 1 ≤ Real.sqrt k := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ k by linarith only [hk'])
  have he : Real.log T ^ 4 = Real.exp (4 * Real.log (Real.log T)) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hl]
  unfold splitNine
  trans Real.exp (Real.log T / 16 - k / 2) * 1 * 1 * Real.exp (-(9 / 8) * k)
  · rw [mul_one, mul_one, he, ← Real.exp_add, Real.exp_le_exp]
    linarith only [h, hb]
  · gcongr

theorem nine_eighths_fits (B : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      ScaleFits T k (powerScale T (9 / 8)) := by
  filter_upwards [eventually_powerScale_fits, eventually_gt_atTop (1 : ℝ),
    (moving_ratio_tendsto_zero B).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 16)] with T hf ht hb
  intro k hk hkb
  rw [← mul_div_assoc, div_le_iff₀ (Real.log_pos ht)] at hb
  exact hf k hk (by linarith) (9 / 8) (by constructor <;> norm_num)

/-- The actual signed sum on the entire transition grid. Only the
upper estimate still carries a power of T. -/
theorem nine_eighths_corner_bounds {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      let r := cornerPrefix T k (powerScale T (9 / 8)) (9 / 8)
      (-26768) * Real.exp (-(9 / 8) * k) ≤ r ∧
      |r| ≤ (1328 + 400 * 7744 * Real.exp 1) *
        (T ^ (1 / 16 : ℝ) * Real.sqrt k * Real.log T * Real.exp (-(13 / 8) * k)) := by
  filter_upwards [nine_eighths_fits B, square_strike_nine hB, splitNine_large B]
    with T hf hs hv k hk hb
  have h := hf k hk hb
  have ht : 1 < T := by linarith only [h.height]
  have hl : 1 ≤ Real.log T := by linarith only [h.log_large]
  have hz := hv k hk hb
  have he : Real.exp (-(9 / 8) * k) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  have hv1 := (show 1 ≤ Real.log T ^ 4 from one_le_pow₀ hl).trans hz
  have hv0 := nonneg_of_mul_nonneg_left (zero_le_one.trans hv1) (Real.exp_pos _)
  have hv' := hv1.trans (mul_le_of_le_one_right hv0 he)
  dsimp only
  refine ⟨nine_eighths_corner_lower h, ?_⟩
  rw [← splitNine_normalization ht]
  linarith only [nine_eighths_split_bound h (hs k hb) hv',hz]

/-- Changing the product cutoff changes the signed test by a bounded
amount on its own natural scale. -/
theorem ScaleFits.short_sub_corner {T y : ℝ} {k : ℕ} (h : ScaleFits T k y) (a : ℝ) :
    |shortCorner T k y a - cornerPrefix T k y a| ≤ 2336 * Real.exp (-a * k) := by
  apply (abs_sub_le _ (scaleRows T k y) _).trans
  rw [abs_sub_comm (shortCorner T k y a)]
  linarith only [h.short_approx a, h.corner_approx a]

/-- The original one-sided test is equivalent to an absolute bound on
the *signed total* at the shorter depth. Neither side is assumed here. -/
theorem nine_eighths_corner_iff :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) < 48 / 5 * Real.log (Real.log T) →
      cornerPrefix T k (powerScale T (9 / 8)) (9 / 8) ≤ C * Real.exp (-(9 / 8) * k)) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) < 48 / 5 * Real.log (Real.log T) →
      |shortCorner T k (powerScale T (9 / 8)) (9 / 8)| ≤ C * Real.exp (-(9 / 8) * k)) := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C + 29104, by positivity, ?_⟩
    filter_upwards [nine_eighths_fits (48 / 5), h] with T hf ht k hk hb
    have hs := hf k hk hb.le
    obtain ⟨hl, hu⟩ := abs_le.mp (hs.short_sub_corner (9 / 8))
    have hz := Real.exp_pos (-(9 / 8) * k)
    apply abs_le.mpr
    constructor
    · linarith only [hl, nine_eighths_corner_lower hs, mul_nonneg hC hz.le]
    · linarith only [hu, ht k hk hb, hz]
  · rintro ⟨C, hC, h⟩
    refine ⟨C + 2336, by positivity, ?_⟩
    filter_upwards [nine_eighths_fits (48 / 5), h] with T hf ht k hk hb
    have hs := hf k hk hb.le
    linarith only [(abs_le.mp (ht k hk hb)).2, (abs_le.mp (hs.short_sub_corner (9 / 8))).1]

/-- The density implication only needs one successful strike in each
fixed-width interval after any fixed starting point. The scale can be
chosen separately at each successful strike. The premise remains open. -/
theorem uniformSelbergDensity_nine_eighths_of_blocks
    (h : ∃ K M : ℕ, ∃ A C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, K ≤ k → (k : ℝ) < 48 / 5 * Real.log (Real.log T) →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ k ∧ k ≤ j + M ∧
        ∃ c ∈ Icc (1 : ℝ) (4 / 3), (9 / 8 - c) * j ≤ A ∧
          shortCorner T j (powerScale T c) (9 / 8) ≤ C * Real.exp (-(9 / 8) * j)) :
    UniformSelbergDensity (9 / 8) := by
  obtain ⟨K, M, A, C, hC, hu⟩ := h
  obtain ⟨D, hD, hw⟩ := excess_le_cornerPrefix (48 / 5) A
  have hr := (moving_ratio_tendsto_zero (48 / 5)).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨H, hH⟩ := eventually_atTop.mp
    (hu.and (hw.and (eventually_powerScale_fits.and (hr.and (eventually_gt_atTop (1 : ℝ))))))
  have hH1 := (hH H le_rfl).2.2.2.2
  apply (uniformSelbergDensity_iff_dyadic_transition_logExcess (K : ℝ)
    (by positivity) (by norm_num) (by norm_num)).mpr
  let E := D + 128 * (C + 2336)
  have he : 0 < E := by unfold E; positivity
  refine ⟨E * Real.exp (9 / 8 * ((M : ℝ) + 1)), H, by positivity, hH1, ?_⟩
  intro T ht v _ hlo hhi
  obtain ⟨hb, hd, hf, hl, ht1⟩ := hH T (by linarith)
  have ht0 := zero_lt_one.trans ht1
  have hlog := Real.log_pos ht1
  let x := (v - 1 / 2) * Real.log T
  let k := ⌊x⌋₊
  have hk : K ≤ k := Nat.le_floor hlo.le
  have hkx : (k : ℝ) ≤ x := Nat.floor_le ((Nat.cast_nonneg K).trans hlo.le)
  have hkr : (k : ℝ) < 48 / 5 * Real.log (Real.log T) := by
    unfold x at hkx
    linarith only [hkx, hhi]
  obtain ⟨j, hj, hjk, hm, c, hc, hcost, hp⟩ := hb k hk hkr
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hjr := hjk'.trans hkr.le
  rw [← mul_div_assoc, div_le_iff₀ hlog] at hl
  have hs := hf j hj (by linarith only [hjr, hl]) c hc
  have hc' : cornerPrefix T j (powerScale T c) (9 / 8) ≤
      (C + 2336) * Real.exp (-(9 / 8) * j) := by
    linarith only [hp, (abs_le.mp (hs.short_sub_corner (9 / 8))).1]
  have hv : movingSigma T j ≤ v := by
    unfold movingSigma
    linarith only [(div_le_iff₀ hlog).mpr (hjk'.trans hkx)]
  have hm' : (k : ℝ) ≤ (j : ℝ) + M := by exact_mod_cast hm
  have hx : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hexp : Real.exp (-(9 / 8) * j) ≤ Real.exp (9 / 8 * ((M : ℝ) + 1)) *
      Real.exp (-(9 / 8 * Real.log T) * (v - 1 / 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    unfold x at hx
    linarith only [hx, hm']
  apply (moving_excess_antitone _ _ hv).trans
  have hd' := hd j hj hjr (9 / 8) (by norm_num) c hc hcost
  trans E * T * Real.exp (-(9 / 8) * j)
  · unfold E
    linarith only [hd', mul_le_mul_of_nonneg_left hc' ht0.le]
  · linarith only [mul_le_mul_of_nonneg_left hexp (mul_pos he ht0).le]

/-- Transfer the shorter two-divisor test, with no change in the
strike range or the number of logarithms. The one-sided input is open. -/
theorem uniformSelbergDensity_nine_eighths_of_shortCorner
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) < 48 / 5 * Real.log (Real.log T) →
      shortCorner T k (powerScale T (9 / 8)) (9 / 8) ≤ C * Real.exp (-(9 / 8) * k)) :
    UniformSelbergDensity (9 / 8) := by
  obtain ⟨C,hC,h⟩ := h
  apply uniformSelbergDensity_nine_eighths_of_corner
  refine ⟨C + 2336, by positivity, ?_⟩
  filter_upwards [nine_eighths_fits (48 / 5),h] with T hf ht k hk hb
  have hs := hf k hk hb.le
  linarith only [ht k hk hb,(abs_le.mp (hs.short_approx (9 / 8))).2,
    (abs_le.mp (hs.corner_approx (9 / 8))).1]

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.nine_eighths_corner_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nine_eighths_corner_iff

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformSelbergDensity_nine_eighths_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_nine_eighths_of_blocks

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.nine_eighths_corner_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nine_eighths_corner_bounds

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformSelbergDensity_nine_eighths_of_shortCorner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_nine_eighths_of_shortCorner

end RiemannResearch.Analysis.ConreyBaluyot
