/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualBGSTBExcessIncrements
import RiemannResearch.Analysis.ActualInghamLittlewoodDensity
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localizing the two strong-density excess differences

The Ingham profile of Chourasiya and Simonič, Theorem 1,
<https://arxiv.org/abs/2507.15184>, is inverted at a target smaller by one
logarithm than the BGSTB density power. BGSTB's Theorem 3 supplies the target,
<https://arxiv.org/abs/2306.04799>. The distant summands obey the resulting
little-o estimates unconditionally. The near summands retain full multiplicity.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Abscissa at which the Ingham majorant equals the target power divided by log T. -/
def bgstbInghamCutoff (T a : ℝ) : ℝ :=
  let L := Real.log T
  let l := Real.log L
  let p := (2 * (1 - a) * L - 3 * l) / (L + l)
  (3 - 2 * p) / (3 - p)

private theorem count_zero_to_right {T v : ℝ} (hv : 1 ≤ v) : rightInclusiveCount T v = 0 := by
  unfold rightInclusiveCount realSum
  apply Finset.sum_eq_zero
  intro ρ hρ
  have hz := (mem_cutoff.mp hρ).1.2.2.trans_le hv
  simp [not_le.mpr hz]

/-- All zeros at or beyond the inverse-profile cutoff gain a full logarithm,
uniformly in the target abscissa. A cutoff above one gives an empty count. -/
theorem exists_bgstb_ingham_cutoff_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → 1 ≤ Real.log T → ∀ a : ℝ, 1 / 2 ≤ a →
      rightInclusiveCount T (bgstbInghamCutoff T a) ≤
        C * (T ^ (2 * (1 - a)) / Real.log T) := by
  obtain ⟨C, hC, hI⟩ := exists_ingham_littlewood_density_all_heights
  refine ⟨C, hC, ?_⟩
  intro T ht hlog a ha
  let L := Real.log T
  let l := Real.log L
  let p := (2 * (1 - a) * L - 3 * l) / (L + l)
  let v := (3 - 2 * p) / (3 - p)
  change rightInclusiveCount T v ≤ C * (T ^ (2 * (1 - a)) / L)
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hl : 0 ≤ l := Real.log_nonneg hlog
  have hsum : 0 < L + l := add_pos_of_pos_of_nonneg hL hl
  have hp : p ≤ 1 := (div_le_iff₀ hsum).mpr (by
    nlinarith only [hl, mul_nonneg (show 0 ≤ 2 * a - 1 by linarith) hL.le])
  have hden : 0 < 3 - p := by linarith
  have hv : 1 / 2 ≤ v := (le_div_iff₀ hden).mpr (by linarith)
  have ht0 : 0 < T := by linarith
  by_cases hv1 : v ≤ 1
  · have hq : 3 * (1 - v) / (2 - v) = p := by
      apply (div_eq_iff (show 2 - v ≠ 0 by linarith)).mpr
      dsimp only [v]
      field_simp [hden.ne']
      ring
    have hprice : p * (L + l) = 2 * (1 - a) * L - 3 * l := by
      dsimp only [p]
      field_simp
    have hpow : T ^ p * L ^ (2 + p) = T ^ (2 * (1 - a)) / L := by
      rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos hL,
        Real.rpow_def_of_pos ht0, ← Real.exp_add]
      conv_rhs => rw [← Real.exp_log hL, ← Real.exp_sub]
      congr 1
      change L * p + l * (2 + p) = L * (2 * (1 - a)) - l
      linarith only [hprice]
    have hc := hI T ht v ⟨hv, hv1⟩
    dsimp only at hc
    rw [hq] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hpow.le) hC.le)
  · rw [count_zero_to_right (lt_of_not_ge hv1).le]
    exact mul_nonneg hC.le (div_nonneg (Real.rpow_nonneg ht0.le _) hL.le)

/-- The sum below the upper cutoff, with the exact two-line Littlewood weight. -/
def bgstbNearIncrement (T a s c : ℝ) : ℝ :=
  realSum T (fun ρ => if ρ.re < c then
    max 0 (ρ.re - a) - max 0 (ρ.re - s) else 0)

/-- At the upper cutoff a tied zero contributes its full width to the far count. -/
theorem bgstb_increment_near_add_far (T a s c : ℝ) (has : a ≤ s) (hsc : s ≤ c) :
    rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s =
      bgstbNearIncrement T a s c + (s - a) * rightInclusiveCount T c := by
  unfold rightLogExcessWindow bgstbNearIncrement rightInclusiveCount realSum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hi := (mem_cutoff.mp hρ).2.1
  by_cases hc : c ≤ ρ.re
  · simp only [if_pos hi, if_pos hc, if_neg (not_lt.mpr hc), mul_one,
      max_eq_right (sub_nonneg.mpr (has.trans (hsc.trans hc))),
      max_eq_right (sub_nonneg.mpr (hsc.trans hc))]
    ring
  · simp [hi, hc, lt_of_not_ge hc, mul_sub]

theorem bgstbNearIncrement_nonneg (T a s c : ℝ) (has : a ≤ s) :
    0 ≤ bgstbNearIncrement T a s c := by
  apply realSum_nonneg
  intro ρ _
  split_ifs
  · exact sub_nonneg.mpr (max_le_max_left _ (sub_le_sub_left has _))
  · rfl

/-- At the edge the comparison target is the first power of the doubled height. -/
theorem bgstbInghamCutoff_half {T : ℝ} (hL : 1 ≤ Real.log T) :
    bgstbInghamCutoff T (1 / 2) = 1 / 2 +
      3 * Real.log (Real.log T) / (Real.log T + 3 * Real.log (Real.log T)) := by
  let L := Real.log T
  let l := Real.log L
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hl : 0 ≤ l := Real.log_nonneg hL
  have h1 : 0 < L + l := by linarith
  have h3 : 0 < L + 3 * l := by linarith
  change (3 - 2 * ((2 * (1 - 1 / 2) * L - 3 * l) / (L + l))) /
      (3 - (2 * (1 - 1 / 2) * L - 3 * l) / (L + l)) = 1 / 2 + 3 * l / (L + 3 * l)
  have hd : 3 - (2 * (1 - 1 / 2) * L - 3 * l) / (L + l) ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    apply (div_lt_iff₀ h1).mpr
    linarith
  apply (div_eq_iff hd).mpr
  field_simp [h1.ne', h3.ne']
  ring

/-- The far contribution to D_T is little-o on the requested scale. -/
theorem bgstb_edge_far_isLittleO :
    (fun T : ℝ => (bgstbLeftEndpoint T - bgstbLeftEndpoint (2 * T)) *
      rightInclusiveCount (2 * T) (max (bgstbLeftEndpoint T) (bgstbInghamCutoff (2 * T) (1 / 2))))
      =o[atTop] (fun T : ℝ => T / (Real.log T) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_bgstb_ingham_cutoff_bound
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (C * Real.log 2 / ε)),
    eventually_gt_atTop (2 : ℝ)] with T hl ht
  have ht0 : 0 < T := by linarith
  have ht1 : 1 < T := by linarith
  have hL : 1 ≤ Real.log T := (le_max_left _ _).trans hl
  have hLp := Real.log_pos ht1
  have hD : Real.log T ≤ Real.log (2 * T) := Real.log_le_log ht0 (by linarith)
  have hDp := hLp.trans_le hD
  have hg := bgstbLeftEndpoint_sub_double ht1
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hw : 0 ≤ bgstbLeftEndpoint T - bgstbLeftEndpoint (2 * T) := by rw [hg]; positivity
  have hM := hbound (2 * T) (by linarith) (hL.trans hD) (1 / 2) le_rfl
  rw [show 2 * (1 - 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hM
  have hmono := rightInclusiveCount_antitone (2 * T)
    (le_max_right (bgstbLeftEndpoint T) (bgstbInghamCutoff (2 * T) (1 / 2)))
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (rightInclusiveCount_nonneg _ _)),
    abs_of_nonneg (div_nonneg ht0.le (sq_nonneg _))]
  calc
    _ ≤ (bgstbLeftEndpoint T - bgstbLeftEndpoint (2 * T)) * (C * (2 * T / Real.log (2 * T))) :=
      mul_le_mul_of_nonneg_left (hmono.trans hM) hw
    _ = (C * Real.log 2 / Real.log (2 * T)) * (T / (Real.log T * Real.log (2 * T))) := by
      rw [hg]; ring
    _ ≤ ε * (T / (Real.log T) ^ 2) := by
      apply mul_le_mul
      · apply (div_le_iff₀ hDp).mpr
        have hprice := (div_le_iff₀ hε).mp ((le_max_right _ _).trans (hl.trans hD))
        simpa only [mul_comm] using hprice
      · apply div_le_div_of_nonneg_left ht0.le (sq_pos_of_pos hLp)
        simpa [pow_two] using mul_le_mul_of_nonneg_left hD hLp.le
      · positivity
      · exact hε.le

/-- The distant summands in every grid cell satisfy the desired little-o
jointly, with a single height threshold even for arbitrary cell widths. -/
theorem bgstb_grid_far_uniform :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ a s : ℝ, 1 / 2 ≤ a → a ≤ s →
      (s - a) * rightInclusiveCount T (max s (bgstbInghamCutoff T a)) ≤
        (s - a) * (ε * T ^ (2 * (1 - a))) := by
  obtain ⟨C, hC, hbound⟩ := exists_bgstb_ingham_cutoff_bound
  intro ε hε
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (C / ε)),
    eventually_ge_atTop (2 : ℝ)] with T hl ht a s ha has
  have hL := (le_max_left _ _).trans hl
  have hLp := zero_lt_one.trans_le hL
  have hc := (rightInclusiveCount_antitone T (le_max_right s (bgstbInghamCutoff T a))).trans
    (hbound T ht hL a ha)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr has)
  refine hc.trans ?_
  rw [show C * (T ^ (2 * (1 - a)) / Real.log T) =
    (C / Real.log T) * T ^ (2 * (1 - a)) by ring]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
  apply (div_le_iff₀ hLp).mpr
  simpa only [mul_comm] using (div_le_iff₀ hε).mp ((le_max_right _ _).trans hl)


/-- Removing the distant zeros preserves the edge little-o in both directions. -/
theorem bgstb_edge_isLittleO_iff_near :
    let c := fun T : ℝ => max (bgstbLeftEndpoint T) (bgstbInghamCutoff (2 * T) (1 / 2))
    ((fun T : ℝ => rightLogExcessWindow 0 (2 * T) (bgstbLeftEndpoint (2 * T)) -
      rightLogExcessWindow 0 (2 * T) (bgstbLeftEndpoint T)) =o[atTop]
      (fun T : ℝ => T / (Real.log T) ^ 2)) ↔
    ((fun T : ℝ => bgstbNearIncrement (2 * T) (bgstbLeftEndpoint (2 * T)) (bgstbLeftEndpoint T)
      (c T)) =o[atTop] (fun T : ℝ => T / (Real.log T) ^ 2)) := by
  intro c
  let far := fun T : ℝ => (bgstbLeftEndpoint T - bgstbLeftEndpoint (2 * T)) *
    rightInclusiveCount (2 * T) (c T)
  let near := fun T : ℝ => bgstbNearIncrement (2 * T) (bgstbLeftEndpoint (2 * T))
    (bgstbLeftEndpoint T) (c T)
  let total := fun T : ℝ => rightLogExcessWindow 0 (2 * T) (bgstbLeftEndpoint (2 * T)) -
    rightLogExcessWindow 0 (2 * T) (bgstbLeftEndpoint T)
  have hf : far =o[atTop] (fun T : ℝ => T / (Real.log T) ^ 2) := bgstb_edge_far_isLittleO
  have he : total =ᶠ[atTop] near + far := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    have hd : 1 < 2 * T := by linarith
    have hg : bgstbLeftEndpoint (2 * T) ≤ bgstbLeftEndpoint T := by
      apply sub_nonneg.mp
      rw [bgstbLeftEndpoint_sub_double ht]
      exact div_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg
        (mul_nonneg (by norm_num) (Real.log_pos ht).le) (Real.log_pos hd).le)
    exact bgstb_increment_near_add_far _ _ _ _ hg (le_max_left _ _)
  constructor
  · intro h
    apply (h.sub hf).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [he] with T hT
    change total T - far T = near T
    change total T = near T + far T at hT
    linarith
  · intro h
    exact (h.add hf).congr' he.symm Filter.EventuallyEq.rfl

/-- The grid obligation equivalently involves just the zeros below each cell's
cutoff. The height threshold on each side of the equivalence is uniform in k. -/
theorem bgstb_grid_iff_near (b : ℝ) :
    BGSTBGridExcess b ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℕ,
      let a := bgstbLeftEndpoint T + (k : ℝ) * bgstbHalfWidth T
      let s := a + bgstbHalfWidth T
      s ≤ b → bgstbNearIncrement T a s (max s (bgstbInghamCutoff T a)) ≤
        bgstbHalfWidth T * (ε * T ^ (2 * (1 - a))) := by
  constructor
  · intro h ε hε
    filter_upwards [h ε hε, eventually_gt_atTop (1 : ℝ)] with T hgrid ht
    intro k a s hs
    have hw : 0 ≤ bgstbHalfWidth T := div_nonneg zero_le_one (by linarith [Real.log_pos ht])
    have he := bgstb_increment_near_add_far T a s _ (le_add_of_nonneg_right hw)
      (le_max_left s (bgstbInghamCutoff T a))
    have hn := hgrid k hs
    have hf := mul_nonneg (show 0 ≤ s - a by dsimp only [s]; linarith)
      (rightInclusiveCount_nonneg T (max s (bgstbInghamCutoff T a)))
    change rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s ≤ _ at hn
    linarith only [he, hn, hf]
  · intro h ε hε
    have hε' : 0 < ε / 2 := by linarith
    filter_upwards [h _ hε', bgstb_grid_far_uniform _ hε', eventually_gt_atTop (1 : ℝ)] with T hn hf ht
    intro k a ha
    let s := a + bgstbHalfWidth T
    have hw : 0 ≤ bgstbHalfWidth T := div_nonneg zero_le_one (by linarith [Real.log_pos ht])
    have hleft : 1 / 2 ≤ a := by
      change 1 / 2 ≤ 1 / 2 + bgstbHalfWidth T + (k : ℝ) * bgstbHalfWidth T
      linarith only [hw, mul_nonneg (Nat.cast_nonneg k) hw]
    have hsa : a ≤ s := le_add_of_nonneg_right hw
    have hnear := hn k ha
    have hfar := hf a s hleft hsa
    rw [show s - a = bgstbHalfWidth T by dsimp [s]; ring] at hfar
    change bgstbNearIncrement T a s (max s (bgstbInghamCutoff T a)) ≤ _ at hnear
    change rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s ≤ _
    rw [bgstb_increment_near_add_far T a s _ hsa (le_max_left s (bgstbInghamCutoff T a))]
    rw [show s - a = bgstbHalfWidth T by dsimp only [s]; ring]
    linarith only [hnear, hfar]

/-- The edge bound alone closes every fixed finite initial portion of the grid. -/
theorem bgstb_fixed_cells_of_edge (h : BGSTBEdgeExcess) (K : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, k ≤ K →
      let a := bgstbLeftEndpoint T + (k : ℝ) * bgstbHalfWidth T
      rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T (a + bgstbHalfWidth T) ≤
        bgstbHalfWidth T * (ε * T ^ (2 * (1 - a))) := by
  intro ε hε
  have hpos := div_pos hε (Real.exp_pos (K : ℝ))
  have he := Asymptotics.isLittleO_iff.mp (bgstb_endpoint_iff_edge_excess.mpr h) hpos
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T hn ht
  intro k hk a
  have ht0 := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  have hw : 0 ≤ bgstbHalfWidth T := div_nonneg zero_le_one (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg (rightInclusiveCount_nonneg _ _),
    abs_of_pos (div_pos ht0 (Real.exp_pos 1))] at hn
  have hpow : T ^ (2 * (1 - a)) = (T / Real.exp 1) / Real.exp (k : ℝ) := by
    rw [Real.rpow_def_of_pos ht0]
    conv_rhs => rw [← Real.exp_log ht0, ← Real.exp_sub, ← Real.exp_sub]
    congr 1
    dsimp only [a, bgstbLeftEndpoint, bgstbHalfWidth]
    field_simp [hL.ne']
    <;> ring
  have hcount : rightInclusiveCount T a ≤ ε * T ^ (2 * (1 - a)) := by
    refine ((rightInclusiveCount_antitone T
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hw))).trans hn).trans ?_
    rw [hpow, show ε * ((T / Real.exp 1) / Real.exp (k : ℝ)) =
      (ε / Real.exp (k : ℝ)) * (T / Real.exp 1) by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hε.le (Real.exp_pos _)
      (Real.exp_le_exp.mpr (by exact_mod_cast hk))) (div_nonneg ht0.le (Real.exp_pos 1).le)
  have hu := (rightLogExcessWindow_sub_bounds 0 T a (a + bgstbHalfWidth T)
    (le_add_of_nonneg_right hw)).2
  have hc : rightInclusiveWindow 0 T a = rightInclusiveCount T a := by
    unfold rightInclusiveWindow rightInclusiveCount realSum
    apply Finset.sum_congr rfl
    intro ρ hρ
    simp [(mem_cutoff.mp hρ).2.1]
  rw [hc, add_sub_cancel_left] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hcount hw)


/-- The one-log Selberg profile reaches the same inverse-log budget at this line. -/
def bgstbSelbergCutoff (A T a : ℝ) : ℝ :=
  1 / 2 + (2 * (a - 1 / 2) + 2 * Real.log (Real.log T) / Real.log T) / A

/-- A Selberg density provider lets one retain the smaller of the two cutoffs.
Uniformity in the target line holds with the same constant for every large height. -/
theorem exists_bgstb_joint_cutoff_bound {A : ℝ} (hA : 0 < A) (hS : UniformSelbergDensity A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 1 / 2 ≤ a →
      rightInclusiveCount T (min (bgstbInghamCutoff T a) (bgstbSelbergCutoff A T a)) ≤
        C * (T ^ (2 * (1 - a)) / Real.log T) := by
  obtain ⟨I, hI, hi⟩ := exists_bgstb_ingham_cutoff_bound
  obtain ⟨S, H, hS₀, _, hs⟩ := hS
  refine ⟨max I S, hI.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop H, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T htH ht hl
  intro a ha
  have hL := zero_lt_one.trans_le hl
  have ht0 : 0 < T := by linarith
  have hscale := div_nonneg (Real.rpow_nonneg ht0.le (2 * (1 - a))) hL.le
  by_cases huv : bgstbInghamCutoff T a ≤ bgstbSelbergCutoff A T a
  · rw [min_eq_left huv]
    exact (hi T ht hl a ha).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hscale)
  rw [min_eq_right (lt_of_not_ge huv).le]
  let v := bgstbSelbergCutoff A T a
  have hv : 1 / 2 ≤ v := le_add_of_nonneg_right (div_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr ha))
    (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hl)) hL.le)) hA.le)
  by_cases hv1 : v ≤ 1
  · have hprice : T ^ (1 - A * (v - 1 / 2)) * Real.log T = T ^ (2 * (1 - a)) / Real.log T := by
      rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos ht0]
      calc
        _ = Real.exp (Real.log T * (1 - A * (v - 1 / 2)) + Real.log (Real.log T)) := by
          rw [Real.exp_add, Real.exp_log hL]
        _ = Real.exp (Real.log T * (2 * (1 - a)) - Real.log (Real.log T)) := by
          congr 1
          dsimp only [v, bgstbSelbergCutoff]
          field_simp [hL.ne', hA.ne']
          <;> ring
        _ = _ := by rw [Real.exp_sub, Real.exp_log hL]
    have h := hs T htH v ⟨hv, hv1⟩
    rw [mul_assoc, hprice] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hscale)
  · change rightInclusiveCount T v ≤ _
    rw [count_zero_to_right (lt_of_not_ge hv1).le]
    exact mul_nonneg (hI.le.trans (le_max_left _ _)) hscale

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.bgstb_edge_far_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bgstb_edge_far_isLittleO

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.bgstb_grid_iff_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bgstb_grid_iff_near

end RiemannResearch.Analysis.ActualZeroOrdinate
