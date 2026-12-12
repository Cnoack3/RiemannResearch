/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualMovingExcessLocalization
import RiemannResearch.Analysis.ActualMovingDetectorFMZ
import RiemannResearch.Analysis.ActualBGSTBDyadicSignedLog
import RiemannResearch.Analysis.ActualBGSTBVerticalLog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed log-integral criterion for the moving detector

Source: the request to prove MovingSlopeTwoExcess (75 / 14).
All far zeros and the horizontal cap errors are paid unconditionally.
The only open test below is one signed upper estimate at integer depths
and power-of-two heights. There is no absolute-value hypothesis on
either vertical integral and no zero count in that test.
-/

noncomputable section
open Set Filter
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The two vertical lines use a common height interval. The lower height
is fixed before all tests. One choice of regular lines per test suffices. -/
def MovingSignedGrid (B c : ℝ) : Prop :=
  ∃ H D X : ℝ, H ∈ Ioo 4 5 ∧ 0 ≤ D ∧ ∀ T : ℝ, X ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      let a := 1 / 2 + (k : ℝ) / Real.log T
      let s := movingEdge T c
      ∃ U l r : ℝ, U ∈ Ioo T (T + 1) ∧ l ∈ Icc (1 / 2) a ∧ r ∈ Icc s 2 ∧
        r - l ≤ 3 * (s - a) ∧ zetaRegularRectangle H U l ∧ zetaRegularRectangle H U r ∧
        zetaVerticalLog H U l - zetaVerticalLog H U r ≤ D * T * Real.exp (-2 * (k : ℝ))

private theorem moving_increment_mono {T U l a s r : ℝ}
    (hTU : T ≤ U) (hla : l ≤ a) (has : a ≤ s) (hsr : s ≤ r) :
    rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s ≤
      rightLogExcessWindow 0 U l - rightLogExcessWindow 0 U r := by
  have h := (mul_nonneg (sub_nonneg.mpr has)
    (rightInclusiveWindow_nonneg T U s)).trans (rightLogExcessWindow_sub_bounds T U a s has).1
  apply le_trans _ (sub_le_sub (moving_excess_antitone 0 U hla)
    (moving_excess_antitone 0 U hsr))
  rw [rightLogExcessWindow_split_height hTU a, rightLogExcessWindow_split_height hTU s]
  linarith only [h]

/-- Uniform room for the signed horizontal cap errors. -/
private theorem moving_grid_room {T B c : ℝ} {k : ℕ} (hT : 5 ≤ T)
    (hl : 1 < Real.log T) (hc : B < c) (hs : movingEdge T c ≤ 3 / 4)
    (hk : 1 ≤ k) (hk' : (k : ℝ) ≤ B * Real.log (Real.log T)) :
    let a := 1 / 2 + (k : ℝ) / Real.log T
    1 / 2 < a ∧ a < movingEdge T c ∧
      1 + Real.log (T + 1) ≤ 6 * (T * Real.exp (-2 * (k : ℝ))) := by
  intro a
  have ht : 1 < T := by linarith only [hT]
  have ht0 := zero_lt_one.trans ht
  have hlog := Real.log_pos ht
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ha : 1 / 2 < a := lt_add_of_pos_right _ (div_pos hk0 hlog)
  have has : a < movingEdge T c := by
    unfold a movingEdge
    exact add_lt_add_right
      (div_lt_div_of_pos_right (hk'.trans_lt (mul_lt_mul_of_pos_right hc (Real.log_pos hl)))
        hlog) _
  have he : (a - 1 / 2) * Real.log T = k := by
    unfold a
    field_simp
    <;> ring
  have hpay := moving_log_cost ht (has.le.trans hs)
  rw [moving_power_eq ht0, he] at hpay
  have hlog2 : Real.log (T + 1) ≤ 2 * Real.log T := by
    apply (Real.log_le_log (by positivity : 0 < T + 1)
      (show T + 1 ≤ T * T by nlinarith only [hT])).trans_eq
    rw [Real.log_mul ht0.ne' ht0.ne', two_mul]
  exact ⟨ha,has,by linarith only [hpay,hl,hlog2]⟩

theorem moving_excess_iff_signed {B c : ℝ} (hB : 0 < B)
    (hc : B < c) (hpay : 2 + 2 * B ≤ 4 / 3 * c) :
    MovingSlopeTwoExcess B ↔ MovingSignedGrid B c := by
  rw [moving_excess_iff_grid hB]
  have hcp := hB.trans hc
  have hbase := (eventually_ge_atTop (5 : ℝ)).and
    ((Real.tendsto_log_atTop.eventually_gt_atTop 1).and (eventually_movingEdge_mem hcp.le))
  have hπ : 0 < 2 * Real.pi := by positivity
  constructor
  · rintro ⟨D,X,hD,hd⟩
    obtain ⟨H,C,hH,hC,hr⟩ := exists_regular_zeta_vertical_approximation
    obtain ⟨Y,hY⟩ := eventually_atTop.1 hbase
    refine ⟨H,2 * Real.pi * D + 6 * C,max X Y,hH,by positivity,?_⟩
    intro T ht hpow k hk hk' a s
    obtain ⟨hT,hL,hmem⟩ := hY T ((le_max_right _ _).trans ht)
    have hs : s ≤ 3 / 4 := hmem.2
    obtain ⟨ha,has,hroom⟩ := moving_grid_room hT hL hc hs hk hk'
    change 1 / 2 < a at ha
    change a < s at has
    obtain ⟨U,l,r,hU,_,hl,hr',hRl,hRr,hw,he⟩ :=
      hr T a s hT ha has (by linarith only [hs])
    refine ⟨U,l,r,hU,hl,hr',hw,hRl,hRr,?_⟩
    have hcap : (s - a) * (C * (1 + Real.log (T + 1))) ≤
        6 * C * (T * Real.exp (-2 * (k : ℝ))) := by
      have hbound : s - a ≤ 1 := by linarith only [ha,hs]
      have hz : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith only [hT])
      linarith only [mul_le_mul_of_nonneg_left hroom hC.le,
        mul_le_mul_of_nonneg_right hbound
          (show 0 ≤ C * (1 + Real.log (T + 1)) by positivity)]
    have hg : rightLogExcessWindow 0 T a ≤ D * T * Real.exp (-2 * (k : ℝ)) :=
      hd T ((le_max_left _ _).trans ht) hpow k hk hk'
    linarith only [(abs_le.mp he).1,hcap,mul_le_mul_of_nonneg_left hg hπ.le,
      mul_nonneg hπ.le (rightLogExcessWindow_nonneg 0 T s)]
  · rintro ⟨H,D,X,hH,hD,hd⟩
    obtain ⟨C,hC,hr⟩ := exists_zeta_cumulative_adjacent_log_error H hH.1.le
    obtain ⟨F,hF,hf⟩ := eventually_moving_excess_exterior hcp.le hpay
    obtain ⟨Y,hY⟩ := eventually_atTop.1 (hbase.and hf)
    refine ⟨(D + 12 * C) / (2 * Real.pi) + F, max X Y, by positivity, ?_⟩
    intro T ht hpow k hk hk'
    obtain ⟨⟨hT,hL,hmem⟩,hfar⟩ := hY T ((le_max_right _ _).trans ht)
    let a := 1 / 2 + (k : ℝ) / Real.log T
    let s := movingEdge T c
    obtain ⟨ha,has,hroom⟩ := moving_grid_room hT hL hc hmem.2 hk hk'
    change a < s at has
    obtain ⟨U,l,r,hU,hl,hr',_,hRl,hRr,hu⟩ :=
      hd T ((le_max_left _ _).trans ht) hpow k hk hk'
    have hlr := hl.2.trans (has.le.trans hr'.1)
    have he := (abs_le.mp (hr U l r (by linarith only [hH.2,hU.1,hT])
      hl.1 hlr hr'.2 hRl hRr)).2
    have hcap : (r-l) * (C * (1 + Real.log U)) ≤
        12 * C * (T * Real.exp (-2 * (k : ℝ))) := by
      have hU1 : 1 ≤ U := by linarith only [hT,hU.1]
      have hz := Real.log_nonneg hU1
      have hm := Real.log_le_log (zero_lt_one.trans_le hU1) hU.2.le
      have hw : r-l ≤ 2 := by linarith only [hl.1,hr'.2]
      linarith only [mul_le_mul_of_nonneg_right hw
        (show 0 ≤ C * (1 + Real.log U) by positivity),
        mul_le_mul_of_nonneg_left (show 1 + Real.log U ≤
          6 * (T * Real.exp (-2 * (k : ℝ))) by linarith only [hm,hroom]) hC.le]
    have hinc := moving_increment_mono hU.1.le hl.2 has.le hr'.1
    have hdiff : rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s ≤
        ((D + 12 * C) / (2 * Real.pi)) * T * Real.exp (-2 * (k : ℝ)) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply (le_div_iff₀ hπ).mpr
      linarith only [he,hu,hcap,mul_le_mul_of_nonneg_left hinc hπ.le]
    have hT0 : 0 ≤ T := by linarith only [hT]
    have htail : rightLogExcessWindow 0 T s ≤ F * T * Real.exp (-2 * (k : ℝ)) :=
      (hfar 0 hT0).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hk' (by norm_num : (-2 : ℝ) ≤ 0)))
        (mul_nonneg hF hT0))
    change rightLogExcessWindow 0 T a ≤ _
    linarith only [hdiff,htail]

theorem moving_75_14_iff_signed :
    MovingSlopeTwoExcess (75 / 14) ↔ MovingSignedGrid (75 / 14) (267 / 28) :=
  moving_excess_iff_signed (by norm_num) (by norm_num) (by norm_num)

theorem moving_13_7_iff_signed :
    MovingSlopeTwoExcess (13 / 7) ↔ MovingSignedGrid (13 / 7) (30 / 7) :=
  moving_excess_iff_signed (by norm_num) (by norm_num) (by norm_num)

#print axioms moving_75_14_iff_signed
#print axioms moving_13_7_iff_signed

end RiemannResearch.Analysis.ActualZeroOrdinate
