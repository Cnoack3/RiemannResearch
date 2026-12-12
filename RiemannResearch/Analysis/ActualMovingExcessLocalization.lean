/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualMovingExcessGrid
import RiemannResearch.Analysis.ActualSelbergExcessProfiles
import RiemannResearch.Analysis.ActualBGSTBExcessIncrements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual exterior contribution to the moving excess

Source: the request to prove MovingSlopeTwoExcess (75 / 14).
At the outer abscissa with coefficient c = 3(B+1)/2 the proved Ingham
excess pays the complete price at every strike. A further shift to m > c
also controls the plateau from all zeros at or beyond m, including ties.
No density input is assumed for either exterior estimate.
-/

noncomputable section
open Set Filter
namespace RiemannResearch.Analysis.ActualZeroOrdinate

def movingEdge (T b : ℝ) : ℝ :=
  1 / 2 + b * Real.log (Real.log T) / Real.log T

theorem movingEdge_gap {T : ℝ} (hT : 1 < T) (b : ℝ) :
    (movingEdge T b - 1 / 2) * Real.log T = b * Real.log (Real.log T) := by
  have hl := Real.log_pos hT
  unfold movingEdge
  field_simp
  ring

theorem eventually_movingEdge_mem {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ T : ℝ in atTop, movingEdge T b ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
  filter_upwards [(moving_ratio_tendsto_zero b).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 4), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T ht hl
  have hp := zero_lt_one.trans_le hl
  have hll := Real.log_nonneg hl
  rw [← mul_div_assoc] at ht
  unfold movingEdge
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith only [ht]⟩

/-- The Ingham tangent integrated from the exterior edge. This holds
for every lower height H and the exact inclusive convention at T. -/
theorem eventually_moving_excess_exterior {B c : ℝ} (hc : 0 ≤ c)
    (hpay : 2 + 2 * B ≤ 4 / 3 * c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ H : ℝ, H ≤ T →
      rightLogExcessWindow H T (movingEdge T c) ≤
        D * T * Real.exp (-2 * (B * Real.log (Real.log T))) := by
  obtain ⟨D,hD,hh⟩ := exists_split_ingham_logExcess
  refine ⟨D,hD,?_⟩
  filter_upwards [hh, eventually_movingEdge_mem hc, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h hmem ht hl
  intro H hH
  have hT := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  have hll := Real.log_nonneg hl
  have hs := h H hH _ _ hmem.1 le_rfl (hmem.2.trans (by norm_num))
  simp only [sub_self, zero_mul, zero_add] at hs
  apply hs.trans
  rw [← Real.rpow_natCast _ 2, Real.rpow_def_of_pos hL, ← Real.exp_add]
  simp only [mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ hD
  apply mul_le_mul_of_nonneg_left _ hT.le
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [movingEdge_gap ht c, mul_le_mul_of_nonneg_right hpay hll]

/-- Clipping the entire excess at m and dropping the clipped plateau
costs a factor at most m/(m-c) times the excess starting at c. -/
theorem moving_exterior_plateau {T v c m : ℝ}
    (hT : 1 < T) (hl : 1 ≤ Real.log T) (hv : 1 / 2 ≤ v) (hc : 0 ≤ c)
    (hm : c < m) (hvm : v ≤ movingEdge T m) (H : ℝ) :
    rightLogExcessWindow H T v ≤ rightLogExcessBandWindow H T v (movingEdge T m) +
      (m / (m - c)) * rightLogExcessWindow H T (movingEdge T c) := by
  let s := movingEdge T m
  let w := movingEdge T c
  have hL := Real.log_pos hT
  have hll := Real.log_nonneg hl
  have hws : w ≤ s := by
    unfold w s movingEdge
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm.le hll) hL.le) _
  have hgap : (m - c) * (s - v) ≤ m * (s - w) := by
    have he : (m - c) * (s - 1 / 2) = m * (s - w) := by
      unfold s w movingEdge
      ring
    linarith only [he, mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hv)]
  have hcount := rightInclusiveWindow_nonneg H T s
  have hx := (rightLogExcessWindow_sub_bounds H T w s hws).1
  have hp := rightLogExcessWindow_nonneg H T s
  have hm0 := hc.trans hm.le
  have hmc := sub_pos.mpr hm
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hmc]
  change (rightLogExcessWindow H T v - rightLogExcessBandWindow H T v s) * (m - c) ≤
    m * rightLogExcessWindow H T w
  have he := rightLogExcessWindow_sub_exact H T v s hvm
  have he' := congrArg (fun x : ℝ => x * (m - c)) he
  linarith only [mul_le_mul_of_nonneg_right hgap hcount,
    mul_le_mul_of_nonneg_left hx hm0, mul_nonneg hc hp, he']

/-- Only actual zero copies strictly between the two abscissae occur
in the sum. Ties at the right abscissa are covered by the exterior theorem. -/
def MovingInnerGrid (B m : ℝ) : Prop :=
  ∃ D H : ℝ, 0 ≤ D ∧ ∀ T : ℝ, H ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      rightLogExcessBandWindow 0 T (1 / 2 + k / Real.log T) (movingEdge T m) ≤
        D * T * Real.exp (-2 * (k : ℝ))

theorem moving_excess_iff_inner_grid {B c m : ℝ} (hB : 0 < B)
    (hBc : B ≤ c) (hpay : 2 + 2 * B ≤ 4 / 3 * c) (hm : c < m) :
    MovingSlopeTwoExcess B ↔ MovingInnerGrid B m := by
  rw [moving_excess_iff_grid hB]
  have hc := hB.le.trans hBc
  have hm0 := hc.trans hm.le
  have hmc := sub_pos.mpr hm
  constructor
  · rintro ⟨D,H,hD,hd⟩
    refine ⟨D,max H (Real.exp 1),hD,?_⟩
    intro T ht hpow k hk hk'
    have hl : 1 ≤ Real.log T := by
      simpa using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans ht)
    have hL := zero_lt_one.trans_le hl
    have hvs : 1 / 2 + (k : ℝ) / Real.log T ≤ movingEdge T m :=
      add_le_add_right (div_le_div_of_nonneg_right (hk'.trans
        (mul_le_mul_of_nonneg_right (hBc.trans hm.le) (Real.log_nonneg hl))) hL.le) _
    apply le_trans _ (hd T ((le_max_left _ _).trans ht) hpow k hk hk')
    linarith only [rightLogExcessWindow_sub_exact 0 T _ _ hvs,
      rightLogExcessWindow_nonneg 0 T (movingEdge T m),
      mul_nonneg (sub_nonneg.mpr hvs) (rightInclusiveWindow_nonneg 0 T (movingEdge T m))]
  · rintro ⟨D,H,hD,hd⟩
    obtain ⟨F,hF,hf⟩ := eventually_moving_excess_exterior hc hpay
    obtain ⟨X,hX⟩ := eventually_atTop.1 (hf.and ((eventually_gt_atTop (1 : ℝ)).and
      (Real.tendsto_log_atTop.eventually_ge_atTop 1)))
    refine ⟨D + m / (m - c) * F, max H X, by positivity, ?_⟩
    intro T ht hpow k hk hk'
    obtain ⟨hfar,hT,hl⟩ := hX T ((le_max_right _ _).trans ht)
    have ht0 := zero_lt_one.trans hT
    have hL := Real.log_pos hT
    have hvs : 1 / 2 + (k : ℝ) / Real.log T ≤ movingEdge T m :=
      add_le_add_right (div_le_div_of_nonneg_right (hk'.trans
        (mul_le_mul_of_nonneg_right (hBc.trans hm.le) (Real.log_nonneg hl))) hL.le) _
    apply (moving_exterior_plateau hT hl (le_add_of_nonneg_right (by positivity))
      hc hm hvs 0).trans
    have he := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hk' (by norm_num : (-2 : ℝ) ≤ 0))
    have hh := (hfar 0 ht0.le).trans (mul_le_mul_of_nonneg_left he (mul_nonneg hF ht0.le))
    apply (add_le_add (hd T ((le_max_left _ _).trans ht) hpow k hk hk')
      (mul_le_mul_of_nonneg_left hh (div_nonneg hm0 hmc.le))).trans_eq
    ring

/-- At the requested width all copies on or beyond 10 log log T / log T
are discharged with the intermediate abscissa 267/28. -/
theorem moving_75_14_iff_inner_ten :
    MovingSlopeTwoExcess (75 / 14) ↔ MovingInnerGrid (75 / 14) 10 :=
  moving_excess_iff_inner_grid (c := 267 / 28)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem moving_13_7_iff_inner_five :
    MovingSlopeTwoExcess (13 / 7) ↔ MovingInnerGrid (13 / 7) 5 :=
  moving_excess_iff_inner_grid (c := 30 / 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms eventually_moving_excess_exterior
#print axioms moving_75_14_iff_inner_ten

end RiemannResearch.Analysis.ActualZeroOrdinate
