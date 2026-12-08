/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergMicroscopicBands
import RiemannResearch.Analysis.ConreyInclusiveSlopeTwoWindow
import RiemannResearch.Analysis.InclusiveCriticalLineDensity

/-!
# The optimal coefficient in the inclusive quarter Selberg estimate

Use three independent literature inputs: the shifted Conrey stop-loss estimate
(https://doi.org/10.1515/crll.1989.399.1, §5), the critical-line proportion of
Pratt, Robles, Zaharescu and Zeindler (https://doi.org/10.1007/s40687-019-0199-8),
and one fixed Selberg slope strictly above one quarter (Baluyot, Theorem 1.2.1).
The fixed-strike estimate is used only on a fixed compact interval.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

private theorem exp_two_fifths_upper : Real.exp (2 / 5) ≤ 5 / 3 := by
  have h : (3 / 5 : ℝ) ≤ 1 / Real.exp (2 / 5) := by
    have h := Real.add_one_le_exp (-(2 / 5) : ℝ)
    rw [Real.exp_neg] at h
    simpa only [show -(2 / 5 : ℝ) + 1 = 3 / 5 by norm_num, one_div] using h
  linarith only [(le_div_iff₀ (Real.exp_pos _)).mp h]

private theorem exp_ten_sevenths_lower : (15 / 4 : ℝ) < Real.exp (10 / 7) := by
  calc
    _ < (1 + 5 / 56 : ℝ) ^ 16 := by norm_num
    _ ≤ (Real.exp (5 / 56)) ^ 16 := pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.add_one_le_exp (5 / 56 : ℝ)]) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

/-- Two scalar checks at a positive cut combine reflection on its left with
the compact Conrey bound on its right. A stronger Selberg slope covers the
unbounded end. All three analytic inputs are displayed. -/
theorem eventually_positive_selbergTilt_of_split
    (hF : ConreyStopLossHypothesis) {κ : ℝ} (hline : CriticalLineProportionAtLeast κ)
    {a b Y B Z ε : ℝ} (hs : UniformSelbergDensity a) (hba : b < a) (hb0 : 0 ≤ b)
    (hgap : b < 8 / 7) (hε : 0 < ε) (hB : microscopicEndpointConstant < B)
    (hZ : 0 < Z) (hm : 0 ≤ (1 - κ) / 2 + ε)
    (hleft : ((1 - κ) / 2 + ε) * Real.exp (b * Y) < Z)
    (hright : B < 2 * Z * Real.exp ((8 / 7 - b) * Y)) :
    ∀ᶠ T : ℝ in atTop, ∀ y : ℝ, 0 < y →
      (rightInclusiveCount T (1 / 2 + y / Real.log T) / (Ncount 0 T : ℝ)) *
        Real.exp (b * y) < Z := by
  obtain ⟨K, _, hsel⟩ := hs.inclusive_microscopic_tail
  have hdec : Tendsto (fun y : ℝ => K * Real.exp (-((a - b) * y))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr hba))).const_mul K
  obtain ⟨W, hW⟩ := eventually_atTop.mp (hdec.eventually_lt_const hZ)
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos, hsel,
    eventually_inclusive_count_jump_of_line_proportion hline hε,
    microscopic_endpoint_on_compact hF hB W] with T ht hN htail hfrac hcompact
  intro y hy
  let P := rightInclusiveCount T (1 / 2 + y / Real.log T) / (Ncount 0 T : ℝ)
  change P * Real.exp (b * y) < Z
  have hNr : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  by_cases hshort : y ≤ Y
  · have hP : P ≤ (1 - κ) / 2 + ε := (div_le_iff₀ hNr).mpr
      (hfrac.2 _ (lt_add_of_pos_right _ (div_pos hy (Real.log_pos ht))))
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hshort hb0)
    exact (mul_le_mul hP he (Real.exp_pos _).le hm).trans_lt hleft
  · by_cases hmid : y ≤ W
    · have hc := hcompact y ⟨hy.le, hmid⟩
      rw [microscopicClosedTail_eq_twice_rightInclusive ht hy, mul_div_assoc] at hc
      change Real.exp ((8 / 7) * y) * (2 * P) ≤ B at hc
      have hg := hright.trans_le (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (le_of_not_ge hshort) (sub_nonneg.mpr hgap.le)))
        (show 0 ≤ 2 * Z by positivity))
      have he : Real.exp ((8 / 7) * y) = Real.exp (b * y) * Real.exp ((8 / 7 - b) * y) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he] at hc
      by_contra! hlarge
      have hmul := mul_le_mul_of_nonneg_right hlarge (Real.exp_pos ((8 / 7 - b) * y)).le
      nlinarith only [hc, hg, hmul]
    · calc
        _ ≤ K * Real.exp (-(a * y)) * Real.exp (b * y) :=
          mul_le_mul_of_nonneg_right (htail y hy.le) (Real.exp_pos _).le
        _ = K * Real.exp (-((a - b) * y)) := by
          rw [show -((a - b) * y) = -(a * y) + b * y by ring, Real.exp_add]
          ring
        _ < _ := hW y (le_of_not_ge hmid)

/-- The positive-side coefficient obtained by balancing the critical-line
proportion with the compact Conrey exponential bound. -/
def selbergPuncturedCoefficient (κ b : ℝ) : ℝ :=
  let m := (1 - κ) / 2
  m * ((microscopicEndpointConstant / 2) / m) ^ (7 * b / 8)

/-- Every coefficient strictly above the optimized value works simultaneously
for every positive threshold at every sufficiently large height. -/
theorem eventually_selbergTilt_le_optimized
    (hF : ConreyStopLossHypothesis) {κ : ℝ} (hline : CriticalLineProportionAtLeast κ)
    {a b Z : ℝ} (hs : UniformSelbergDensity a) (hba : b < a) (hb : 0 ≤ b)
    (hgap : b < 8 / 7) (hm : 0 < (1 - κ) / 2) (hcoef : selbergPuncturedCoefficient κ b < Z) :
    ∀ᶠ T : ℝ in atTop, ∀ y : ℝ, 0 < y →
      (rightInclusiveCount T (1 / 2 + y / Real.log T) / (Ncount 0 T : ℝ)) *
        Real.exp (b * y) < Z := by
  let m := (1 - κ) / 2
  let A := microscopicEndpointConstant / 2
  let Y := (7 / 8) * Real.log (A / m)
  have hA : 0 < A := by dsimp [A, microscopicEndpointConstant]; positivity
  have hAm : 0 < A / m := div_pos hA hm
  have hP : m * Real.exp (b * Y) < Z := by
    change m * (A / m) ^ (7 * b / 8) < Z at hcoef
    rw [Real.rpow_def_of_pos hAm] at hcoef
    rwa [show b * Y = Real.log (A / m) * (7 * b / 8) by dsimp [Y]; ring]
  have hdiv := (lt_div_iff₀ (Real.exp_pos (b * Y))).mpr hP
  let ε := (Z / Real.exp (b * Y) - m) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hdiv]
  have hleft : (m + ε) * Real.exp (b * Y) < Z := by
    apply (lt_div_iff₀ (Real.exp_pos _)).mp
    dsimp [ε]
    linarith only [hdiv]
  have hprod : Real.exp (b * Y) * Real.exp ((8 / 7 - b) * Y) = A / m := by
    rw [← Real.exp_add, show b * Y + (8 / 7 - b) * Y = Real.log (A / m) by dsimp [Y]; ring,
      Real.exp_log hAm]
  have he : (2 * (m * Real.exp (b * Y))) * Real.exp ((8 / 7 - b) * Y) =
      microscopicEndpointConstant := by
    calc
      _ = (2 * m) * (Real.exp (b * Y) * Real.exp ((8 / 7 - b) * Y)) := by ring
      _ = _ := by rw [hprod]; dsimp [A]; field_simp [ne_of_gt (show 0 < m from hm)] <;> ring
  let top := (2 * Z) * Real.exp ((8 / 7 - b) * Y)
  have htop : microscopicEndpointConstant < top := by
    rw [← he]
    exact mul_lt_mul_of_pos_right (by linarith only [hP]) (Real.exp_pos _)
  let B := (microscopicEndpointConstant + top) / 2
  have hB : microscopicEndpointConstant < B := by dsimp [B]; linarith only [htop]
  have hr : B < top := by dsimp [B]; linarith only [htop]
  exact eventually_positive_selbergTilt_of_split hF hline hs hba hb hgap hε hB
    ((mul_pos hm (Real.exp_pos _)).trans hP) (add_nonneg hm.le hε.le) hleft hr

/-- A uniform strict bound for every positive scaled threshold at the same height. -/
theorem eventually_quarter_positive_tilt_lt_half
    (hF : ConreyStopLossHypothesis) (hline : CriticalLineProportionAtLeast (5 / 12))
    {a : ℝ} (ha : 1 / 4 < a) (hs : UniformSelbergDensity a) :
    ∀ᶠ T : ℝ in atTop, ∀ y : ℝ, 0 < y →
      (rightInclusiveCount T (1 / 2 + y / Real.log T) / (Ncount 0 T : ℝ)) *
        Real.exp ((1 / 4) * y) < 1 / 2 := by
  apply eventually_positive_selbergTilt_of_split hF hline (Y := 8 / 5) (B := 15 / 4)
    (ε := 1 / 240) hs ha (by norm_num) (by norm_num) (by norm_num)
  · unfold microscopicEndpointConstant
    linarith only [Real.exp_one_lt_three]
  · norm_num
  · norm_num
  · norm_num
    linarith only [exp_two_fifths_upper]
  · norm_num
    exact exp_ten_sevenths_lower

private theorem eventually_selberg_anchor_max_of_gap
    {κ b Z : ℝ} (hline : CriticalLineProportionAtLeast κ) (hgap : Z < (1 + κ) / 2)
    (hpos : ∀ᶠ T : ℝ in atTop, ∀ y : ℝ, 0 < y →
      (rightInclusiveCount T (1 / 2 + y / Real.log T) / (Ncount 0 T : ℝ)) *
        Real.exp (b * y) < Z) :
    ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, 1 / 2 ≤ σ →
      let V := rightInclusiveCount T σ * Real.exp (b * ((σ - 1 / 2) * Real.log T))
      V ≤ rightInclusiveCount T (1 / 2) ∧ (V = rightInclusiveCount T (1 / 2) ↔ σ = 1 / 2) := by
  let ε := ((1 + κ) / 2 - Z) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [hpos, eventually_inclusive_count_jump_of_line_proportion hline hε,
    eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hyBound hlineBound ht hN
  intro σ hσ
  dsimp only
  rcases eq_or_lt_of_le hσ with he | he
  · subst σ; simp
  · let y := (σ - 1 / 2) * Real.log T
    have hy : 0 < y := mul_pos (sub_pos.mpr he) (Real.log_pos ht)
    have hed : 1 / 2 + y / Real.log T = σ := by
      dsimp [y]; rw [mul_div_cancel_right₀ _ (Real.log_pos ht).ne']; ring
    have h := hyBound y hy
    rw [hed, div_mul_eq_mul_div] at h
    have hn : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
    have hcoef : Z ≤ (1 + κ) / 2 - ε := by dsimp [ε]; linarith
    have hstrict := ((div_lt_iff₀ hn).mp h).trans_le
      ((mul_le_mul_of_nonneg_right hcoef hn.le).trans hlineBound.1)
    exact ⟨hstrict.le, ⟨fun h => (hstrict.ne h).elim, fun h => (he.ne' h).elim⟩⟩

/-- Whenever the optimized positive-side coefficient falls below the inclusive
boundary proportion, the critical line is the unique maximizing threshold. -/
theorem eventually_subcritical_anchor_max
    (hF : ConreyStopLossHypothesis) {κ : ℝ} (hline : CriticalLineProportionAtLeast κ)
    {a b : ℝ} (hs : UniformSelbergDensity a) (hba : b < a) (hb : 0 ≤ b) (hgap : b < 8 / 7)
    (hm : 0 < (1 - κ) / 2) (hcoef : selbergPuncturedCoefficient κ b < (1 + κ) / 2) :
    ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, 1 / 2 ≤ σ →
      let V := rightInclusiveCount T σ * Real.exp (b * ((σ - 1 / 2) * Real.log T))
      V ≤ rightInclusiveCount T (1 / 2) ∧ (V = rightInclusiveCount T (1 / 2) ↔ σ = 1 / 2) := by
  let Z := (selbergPuncturedCoefficient κ b + (1 + κ) / 2) / 2
  have hl : selbergPuncturedCoefficient κ b < Z := by dsimp [Z]; linarith
  have hr : Z < (1 + κ) / 2 := by dsimp [Z]; linarith
  exact eventually_selberg_anchor_max_of_gap hline hr
    (eventually_selbergTilt_le_optimized hF hline hs hba hb hgap hm hl)

/-- At every sufficiently large height the best inclusive quarter coefficient is
the observed count at one half. Equality is attained exactly at the boundary. -/
theorem eventually_quarter_anchor_max
    (hF : ConreyStopLossHypothesis) (hline : CriticalLineProportionAtLeast (5 / 12))
    {a : ℝ} (ha : 1 / 4 < a) (hs : UniformSelbergDensity a) :
    ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, 1 / 2 ≤ σ →
      let V := rightInclusiveCount T σ * Real.exp ((1 / 4) * ((σ - 1 / 2) * Real.log T))
      V ≤ rightInclusiveCount T (1 / 2) ∧ (V = rightInclusiveCount T (1 / 2) ↔ σ = 1 / 2) := by
  exact eventually_selberg_anchor_max_of_gap (Z := (1 / 2 : ℝ)) hline (by norm_num)
    (eventually_quarter_positive_tilt_lt_half hF hline ha hs)

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.eventually_positive_selbergTilt_of_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_positive_selbergTilt_of_split
/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.eventually_quarter_positive_tilt_lt_half' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_quarter_positive_tilt_lt_half
/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.eventually_quarter_anchor_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_quarter_anchor_max

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.eventually_selbergTilt_le_optimized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_selbergTilt_le_optimized

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.eventually_subcritical_anchor_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_subcritical_anchor_max

end RiemannResearch.Analysis.ActualZeroOrdinate
