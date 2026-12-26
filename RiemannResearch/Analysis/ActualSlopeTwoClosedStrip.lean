/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualBGSTBDensity
import RiemannResearch.Analysis.ActualBGSTBDyadicEndpoint
import RiemannResearch.Analysis.ActualBGSTBExcessIncrements
import RiemannResearch.Analysis.ActualHuxleyKorobovVinogradov
import RiemannResearch.Analysis.ActualLewkoDensity
import RiemannResearch.Analysis.ActualSelbergDensityAssembly
import RiemannResearch.Analysis.ActualSelbergDetectorIngham
import RiemannResearch.Analysis.ActualSelbergSlopeRH
import RiemannResearch.Analysis.ActualSlopeTwoCompactDetector
import RiemannResearch.Analysis.ActualSlopeTwoFiniteLargeValues
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact dyadic windows and the closed slope-two strip

Source for the two choices of overlap and the dyadic argument: the
[Ingham–Selberg detector note](https://ingham-selberg-endpoints.dreamymeter1.chatgpt.site/detector#contour).
Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh, §6,
[eq. (6.5)](https://arxiv.org/abs/2306.04799), supply the statement of the first
far-strip input. The second uses the named sources of `ActualSlopeTwoCompactDetector`.
Both are explicit hypotheses. The exact count increment below separates the
height window from zeros at earlier heights admitted by the moving cutoff.
-/

noncomputable section
open Filter Set Zeta23

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- For the BGSTB route it suffices to have (6.5) for small positive margins.
The alternative uses the three independent source propositions. -/
def SlopeTwoFarSource (b : ℝ) : Prop :=
  (25 / 32 < b ∧ ∀ η ∈ Ioo (0 : ℝ) (1 / 32), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (25 / 32 + η) 1,
      rightInclusiveCount T σ ≤ ε * T ^ (2 * (1 - σ))) ∨
  (3 / 4 < b ∧ LewkoDensityHypothesis ∧ HuxleyDensityHypothesis ∧
    BellottiKorobovVinogradovCount)

/-- A single height threshold works for all abscissae in the closed far strip. -/
theorem SlopeTwoFarSource.uniform {b : ℝ} (hs : SlopeTwoFarSource b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ ε * T ^ (2 * (1 - σ)) := by
  rcases hs with ⟨hb, h⟩ | ⟨hb, hl, hh, hv⟩
  · let η : ℝ := min (b - 25 / 32) (1 / 64)
    have hη : η ∈ Ioo (0 : ℝ) (1 / 32) :=
      ⟨lt_min (sub_pos.mpr hb) (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    have hcut : 25 / 32 + η ≤ b := by
      linarith only [show η ≤ b - 25 / 32 from min_le_left _ _]
    filter_upwards [h η hη ε hε] with T hT
    exact fun σ hσ => hT σ ⟨hcut.trans hσ.1, hσ.2⟩
  · exact eventually_slopeTwo_far_lewko hb hl hh hv ε hε

/-- Exact dyadic loss and its uniform geometric majorant. -/
theorem slopeTwo_dyadic_ratio {b σ T : ℝ} (hb : b < 1) (hσ : σ ≤ b) (hT : 0 < T) :
    (T / 2) ^ (2 * (1 - σ)) / T ^ (2 * (1 - σ)) = (2 : ℝ) ^ (-(2 * (1 - σ))) ∧
    (2 : ℝ) ^ (-(2 * (1 - σ))) ≤ (2 : ℝ) ^ (-(2 * (1 - b))) ∧
    (2 : ℝ) ^ (-(2 * (1 - b))) < 1 := by
  refine ⟨?_, Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith), ?_⟩
  · rw [Real.div_rpow hT.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hp := Real.rpow_pos_of_pos hT (2 * (1 - σ))
    field_simp
  · simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 2) (show -(2 * (1 - b)) < 0 by linarith)

/-- Under either far-strip input, compact windows are also necessary. -/
theorem uniformSelbergDensity_two_iff_compact_windows {b : ℝ}
    (hb : b < 1) (hs : SlopeTwoFarSource b) :
    UniformSelbergDensity 2 ↔ SlopeTwoDyadicWindows b := by
  constructor
  · rintro ⟨C, H, hC, hH, hc⟩
    refine ⟨C, H, hC, hH, ?_⟩
    intro T hT σ hσ
    have hx := hc T (by linarith) σ ⟨hσ.1, hσ.2.trans hb.le⟩
    rw [show 1 - 2 * (σ - 1 / 2) = 2 * (1 - σ) by ring] at hx
    rw [rightInclusiveWindow_eq_sub (show T / 2 ≤ T by linarith)]
    exact (sub_le_self _ (rightInclusiveCount_nonneg _ _)).trans hx
  · intro hw
    apply uniformSelbergDensity_two_of_compact_dyadic_far hb hw
    simpa only [one_mul] using hs.uniform 1 zero_lt_one

/-- The same constant holds at all scaled positions, including both ends. -/
theorem slopeTwo_scaled_oneLog (h : UniformSelbergDensity 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ d ∈ Icc 0 (Real.log T / 2),
      rightInclusiveCount T (1 / 2 + d / Real.log T) ≤
        C * (T * Real.log T / Real.exp (2 * d)) := by
  obtain ⟨C, H, hC, hH, hc⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop H] with T hT
  have ht := hH.trans_le hT
  have hl := Real.log_pos ht
  intro d hd
  have hd' : d / Real.log T ≤ 1 / 2 := (div_le_iff₀ hl).mpr (by linarith only [hd.2])
  have hσ : 1 / 2 + d / Real.log T ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨le_add_of_nonneg_right (div_nonneg hd.1 hl.le), by linarith only [hd']⟩
  have hx := hc T hT _ hσ
  rw [show 1 - 2 * (1 / 2 + d / Real.log T - 1 / 2) =
      2 * (1 - (1 / 2 + d / Real.log T)) by ring, bgstb_scaled_height ht] at hx
  exact hx.trans_eq (by ring)

/-- Assembly starting with the detector excess, before counting windows. -/
theorem SlopeTwoDetectorExcess.closed_strip {b : ℝ} (hd : SlopeTwoDetectorExcess b)
    (hb : b < 1) (hs : SlopeTwoFarSource b) :
    UniformSelbergDensity 2 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ d ∈ Icc 0 (Real.log T / 2),
      rightInclusiveCount T (1 / 2 + d / Real.log T) ≤
        C * (T * Real.log T / Real.exp (2 * d)) := by
  have h := (uniformSelbergDensity_two_iff_compact_windows hb hs).2 (hd.windows hb)
  exact ⟨h, slopeTwo_scaled_oneLog h⟩

/-- In fact the moving endpoint alone has coefficient one unconditionally. -/
theorem bgstbEndpointCount_oneLog :
    bgstbEndpointCount =O[atTop] (fun T : ℝ => T * Real.log T / Real.exp 1) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_slopeTwo_moving_endpoint_oneLog] with T h
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ bgstbEndpointCount T from
    rightInclusiveCount_nonneg _ _), one_mul, Real.norm_eq_abs]
  exact h.trans (le_abs_self _)

/-- New ordinates in the last window at the final inclusive abscissa. -/
def bgstbNewWindow (T : ℝ) : ℝ :=
  rightInclusiveWindow T (2 * T) (bgstbLeftEndpoint (2 * T))

/-- Older ordinates admitted when the abscissa decreases. The strip is
closed at the new cutoff and open at the old cutoff. -/
def bgstbEarlierStrip (T : ℝ) : ℝ :=
  rightInclusiveCount T (bgstbLeftEndpoint (2 * T)) - bgstbEndpointCount T

/-- Exact increment at every real height above one, including all boundary copies. -/
theorem bgstbEndpointCount_double {T : ℝ} (hT : 1 < T) :
    bgstbEndpointCount (2 * T) =
      bgstbEndpointCount T + bgstbNewWindow T + bgstbEarlierStrip T ∧
    0 ≤ bgstbNewWindow T ∧ 0 ≤ bgstbEarlierStrip T := by
  refine ⟨?_, rightInclusiveWindow_nonneg _ _ _, ?_⟩
  · unfold bgstbNewWindow bgstbEarlierStrip bgstbEndpointCount
    rw [rightInclusiveCount_split (show T ≤ 2 * T by linarith)]
    ring
  · have hgap : 0 < bgstbLeftEndpoint T - bgstbLeftEndpoint (2 * T) := by
      rw [bgstbLeftEndpoint_sub_double hT]
      exact div_pos (Real.log_pos (by norm_num))
        (mul_pos (mul_pos (by norm_num) (Real.log_pos hT)) (Real.log_pos (by linarith)))
    exact sub_nonneg.mpr (rightInclusiveCount_antitone T (sub_pos.mp hgap).le)

/-- An eventual linear increment estimate loses no factor in geometric
summation. Keep the initial interval as an additive term. -/
theorem bgstbEndpointCount_of_increment {H c : ℝ} (hH : 1 < H) (hc : 0 ≤ c)
    (h : ∀ T : ℝ, H ≤ T → bgstbNewWindow T + bgstbEarlierStrip T ≤ c * T)
    {T : ℝ} (hT : H ≤ T) :
    bgstbEndpointCount T ≤ bgstbEndpointCount (2 * H) + c * (T - H) := by
  have hH0 := zero_lt_one.trans hH
  have bound (n : ℕ) : ∀ S : ℝ, H ≤ S → S ≤ H * 2 ^ n →
      bgstbEndpointCount S ≤ bgstbEndpointCount (2 * H) + c * (S - H) := by
    induction n with
    | zero =>
      intro S hS htop
      exact (bgstbEndpointCount_monotoneOn (hH.trans_le hS) (show 1 < 2 * H by linarith)
        (show S ≤ 2 * H by rw [pow_zero] at htop; linarith)).trans
        (le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr hS)))
    | succ n ih =>
      intro S hS htop
      by_cases hsmall : S ≤ 2 * H
      · exact (bgstbEndpointCount_monotoneOn (hH.trans_le hS) (show 1 < 2 * H by linarith)
          hsmall).trans (le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr hS)))
      have hh : H ≤ S / 2 := by linarith
      have hhalf := ih (S / 2) hh (by rw [pow_succ] at htop; linarith)
      have he := (bgstbEndpointCount_double (hH.trans_le hh)).1
      rw [show 2 * (S / 2) = S by ring] at he
      linarith only [he, hhalf, h _ hh]
  obtain ⟨n, _, hn⟩ := exists_nat_pow_near
    ((one_le_div hH0).mpr hT) (by norm_num : (1 : ℝ) < 2)
  exact bound (n + 1) T hT (((div_lt_iff₀ hH0).mp hn).le.trans_eq (mul_comm _ _))

/-- A necessary and sufficient local test for the stronger endpoint.
Both terms are needed in the exact increment. A fixed-abscissa subtraction
would omit the earlier strip. -/
theorem bgstb_endpoint_iff_window_and_earlier_strip :
    (bgstbEndpointCount =o[atTop] (fun T : ℝ => T / Real.exp 1)) ↔
      (bgstbNewWindow =o[atTop] (fun T : ℝ => T)) ∧
      (bgstbEarlierStrip =o[atTop] (fun T : ℝ => T)) := by
  have he := Real.exp_pos 1
  have hn (T : ℝ) : 0 ≤ bgstbEndpointCount T := rightInclusiveCount_nonneg _ _
  constructor
  · intro h
    have both (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ T : ℝ in atTop, ‖bgstbNewWindow T‖ ≤ ε * ‖T‖ ∧
          ‖bgstbEarlierStrip T‖ ≤ ε * ‖T‖ := by
      obtain ⟨H, hH⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp h
        (show 0 < ε * Real.exp 1 / 2 by positivity))
      filter_upwards [eventually_ge_atTop H, eventually_gt_atTop (1 : ℝ)] with T hTH hT
      obtain ⟨hstep, hw, hs⟩ := bgstbEndpointCount_double hT
      have ht := zero_lt_one.trans hT
      have hx := hH (2 * T) (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (hn _), Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * T / Real.exp 1),
        show ε * Real.exp 1 / 2 * (2 * T / Real.exp 1) = ε * T by field_simp] at hx
      simp only [Real.norm_eq_abs, abs_of_nonneg hw, abs_of_nonneg hs, abs_of_pos ht]
      constructor <;> linarith only [hx, hstep, hw, hs, hn T]
    exact ⟨Asymptotics.isLittleO_iff.mpr fun ε hε => (both ε hε).mono fun _ hb => hb.1,
      Asymptotics.isLittleO_iff.mpr fun ε hε => (both ε hε).mono fun _ hb => hb.2⟩
  · rintro ⟨hw, hs⟩
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    let c := ε / (4 * Real.exp 1)
    have hc : 0 < c := by dsimp [c]; positivity
    obtain ⟨H, hH⟩ := eventually_atTop.mp
      (((Asymptotics.isLittleO_iff.mp hw hc).and (Asymptotics.isLittleO_iff.mp hs hc)).and
        (eventually_gt_atTop (1 : ℝ)))
    have hH1 : 1 < H := (hH H le_rfl).2
    have hinc (T : ℝ) (hT : H ≤ T) :
        bgstbNewWindow T + bgstbEarlierStrip T ≤ (2 * c) * T := by
      obtain ⟨⟨hu, hv⟩, ht⟩ := hH T hT
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans ht)] at hu hv
      linarith only [hu, hv, le_abs_self (bgstbNewWindow T), le_abs_self (bgstbEarlierStrip T)]
    filter_upwards [eventually_ge_atTop H,
      eventually_ge_atTop (bgstbEndpointCount (2 * H) / (2 * c))] with T hT hh
    have ht := (zero_lt_one.trans hH1).trans_le hT
    have hhead := (div_le_iff₀ (by positivity : 0 < 2 * c)).mp hh
    have hb := bgstbEndpointCount_of_increment hH1 (by positivity) hinc hT
    rw [Real.norm_eq_abs, abs_of_nonneg (hn _), Real.norm_eq_abs, abs_of_pos (div_pos ht he)]
    calc
      _ ≤ 4 * c * T := by linarith only [hb, hhead, mul_pos hc (zero_lt_one.trans hH1)]
      _ = ε * (T / Real.exp 1) := by dsimp [c]; ring

/-- On RH even the whole moving strip is empty, at every height above one. -/
theorem bgstb_moving_strip_zero_of_rh (hRH : RiemannHypothesis) {T σ : ℝ}
    (hT : 1 < T) (hσ : bgstbLeftEndpoint T ≤ σ) : rightInclusiveCount T σ = 0 := by
  have hs : 1 / 2 < σ := lt_of_lt_of_le
    (lt_add_of_pos_right _ (one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos hT)))) hσ
  unfold rightInclusiveCount realSum
  apply Finset.sum_eq_zero
  intro ρ hm
  have hline := RH_implies_on_line hRH (mem_cutoff.mp hm).1
  simp only [hline, if_neg (not_le_of_gt hs), mul_zero]

/-- Eventual vanishing at the single moving endpoint already implies RH.
It gives every density slope by using the total count below that endpoint. -/
theorem riemannHypothesis_iff_bgstbEndpointCount_eventually_zero :
    RiemannHypothesis ↔ ∀ᶠ T : ℝ in atTop, bgstbEndpointCount T = 0 := by
  constructor
  · intro hRH
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact bgstb_moving_strip_zero_of_rh hRH hT le_rfl
  · intro hz
    apply riemannHypothesis_iff_cofinal_uniformSelbergDensity.mpr
    intro A
    let a := max A 0 + 1
    have ha : 0 ≤ a := by dsimp [a]; positivity
    refine ⟨a, by dsimp [a]; linarith only [le_max_left A 0], ?_⟩
    obtain ⟨C, hC, hc⟩ := exists_selberg_form_on_logarithmic_strip a (1 / 2) ha
    obtain ⟨H, hH⟩ := eventually_atTop.mp hz
    refine ⟨C, max 9 H, hC.le, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 9)
      (le_max_left _ _), ?_⟩
    intro T ht σ _
    have h9 := (le_max_left 9 H).trans ht
    have hT : 1 < T := by linarith
    have hl := Real.log_pos hT
    by_cases hs : bgstbLeftEndpoint T ≤ σ
    · have hu := (rightInclusiveCount_antitone T hs).trans_eq
        (hH T ((le_max_right _ _).trans ht))
      exact hu.trans (mul_nonneg
        (mul_nonneg hC.le (Real.rpow_nonneg (zero_lt_one.trans hT).le _)) hl.le)
    · apply hc T h9 σ
      rw [← le_div_iff₀ hl]
      unfold bgstbLeftEndpoint bgstbHalfWidth at hs
      rw [div_div]
      linarith

/-- RH resolves the strong endpoint independently of both far-strip sources. -/
theorem bgstb_endpoint_isLittleO_of_rh (hRH : RiemannHypothesis) :
    bgstbEndpointCount =o[atTop] (fun T : ℝ => T / Real.exp 1) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [riemannHypothesis_iff_bgstbEndpointCount_eventually_zero.mp hRH] with T hT
  rw [hT, norm_zero]
  exact mul_nonneg hε.le (norm_nonneg _)

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.SlopeTwoDetectorExcess.closed_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SlopeTwoDetectorExcess.closed_strip

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.uniformSelbergDensity_two_iff_compact_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_two_iff_compact_windows

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.slopeTwo_dyadic_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slopeTwo_dyadic_ratio

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.bgstbEndpointCount_oneLog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bgstbEndpointCount_oneLog

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.bgstb_endpoint_iff_window_and_earlier_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bgstb_endpoint_iff_window_and_earlier_strip

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.riemannHypothesis_iff_bgstbEndpointCount_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemannHypothesis_iff_bgstbEndpointCount_eventually_zero

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.bgstb_endpoint_isLittleO_of_rh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bgstb_endpoint_isLittleO_of_rh

end RiemannResearch.Analysis.ActualZeroOrdinate
