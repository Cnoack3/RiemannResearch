/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualBGSTBDensity
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualZeroDensityWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LeftRight

/-!
# Strong zero density and exact Selberg slope two under the BGSTB thin box

Source for the thin box and the low-height split: BGSTB, Theorem 2 and
Section 6, <https://arxiv.org/abs/2306.04799>. The all-height box has an
exact ordinate formulation. A finite coefficient in that formulation gives
the one-log estimate, and determines the range of strong strip estimates.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The thin-box assumption in BGSTB Theorem 2, at all sufficiently large
real heights. The strict horizontal boundary matters for the inclusive count. -/
def BGSTBThinBox : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ ρ ∈ cutoff T, T ^ (3 / 8 : ℝ) < ρ.im →
    |ρ.re - 1 / 2| < 1 / (2 * Real.log T)


/-- For one height above 1, all observations in the window correspond to a
closed bound at its limiting observation height. -/
theorem ordinate_log_bound_iff_windows {γ d q w : ℝ}
    (hγ : 1 < γ) (hq : 0 < q) (hq₁ : q < 1) (hw : 0 < w) :
    d * Real.log γ ≤ q * w ↔
      ∀ T : ℝ, γ ≤ T → T ^ q < γ → d < w / Real.log T := by
  have hγ₀ := zero_lt_one.trans hγ
  have hL := Real.log_pos hγ
  constructor
  · intro h T hγT hcut
    have hT := hγ.trans_le hγT
    have hLT := Real.log_pos hT
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (zero_lt_one.trans hT) q) hcut
    rw [Real.log_rpow (zero_lt_one.trans hT)] at hlog
    apply (lt_div_iff₀ hLT).mpr
    by_contra! hbad
    have hd : 0 < d := by
      by_contra! hn
      exact (mul_nonpos_of_nonpos_of_nonneg hn hLT.le).not_gt (hw.trans_le hbad)
    nlinarith only [h, mul_lt_mul_of_pos_left hlog hd,
      mul_le_mul_of_nonneg_left hbad hq.le]
  · intro h
    by_contra! hbad
    have hd : 0 < d := by
      by_contra! hn
      exact (mul_nonpos_of_nonpos_of_nonneg hn hL.le).not_gt ((mul_pos hq hw).trans hbad)
    let x := max (Real.log γ) (w / d)
    have hxγ : Real.log γ ≤ x := le_max_left _ _
    have hxd : w / d ≤ x := le_max_right _ _
    have hx : x < Real.log γ / q := by
      apply max_lt
      · apply (lt_div_iff₀ hq).mpr
        simpa only [mul_one] using mul_lt_mul_of_pos_left hq₁ hL
      · exact (div_lt_div_iff₀ hd hq).mpr (by linarith only [hbad])
    have hγT : γ ≤ Real.exp x := by
      calc γ = Real.exp (Real.log γ) := (Real.exp_log hγ₀).symm
           _ ≤ Real.exp x := Real.exp_le_exp.mpr hxγ
    have hcut : (Real.exp x) ^ q < γ := by
      calc (Real.exp x) ^ q = Real.exp (x * q) := by
              rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
           _ < Real.exp (Real.log γ) := Real.exp_lt_exp.mpr ((lt_div_iff₀ hq).mp hx)
           _ = γ := Real.exp_log hγ₀
    have he := h _ hγT hcut
    rw [Real.log_exp, lt_div_iff₀ (hL.trans_le hxγ)] at he
    linarith only [he, (div_le_iff₀ hd).mp hxd]

/-- Scaled horizontal displacement on the upper ordinates, with a single
height threshold for every positive-height zero. -/
def EventualOrdinateLogBound (A : ℝ) : Prop :=
  ∃ H : ℝ, ∀ ρ : ℂ, ρ ∈ cutoff ρ.im → H ≤ ρ.im →
    |ρ.re - 1 / 2| * Real.log ρ.im ≤ A

/-- Exact reformulation of BGSTB Theorem 2's thin-box hypothesis at the
zero's own ordinate. The open lower edge permits equality at 3/16. -/
theorem bgstbThinBox_iff_ordinateLogBound :
    BGSTBThinBox ↔ EventualOrdinateLogBound (3 / 16) := by
  constructor
  · intro h
    obtain ⟨U, hU⟩ := eventually_atTop.1 h
    refine ⟨max U 2, ?_⟩
    intro ρ hρ hh
    obtain ⟨hz, hp, _⟩ := mem_cutoff.mp hρ
    have hγ : 1 < ρ.im := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
      ((le_max_right U 2).trans hh)
    rw [show (3 / 16 : ℝ) = (3 / 8) * (1 / 2) by norm_num]
    apply (ordinate_log_bound_iff_windows hγ (by norm_num) (by norm_num)
      (by norm_num)).mpr
    intro T hγT hwin
    simpa only [div_div] using hU T (((le_max_left U 2).trans hh).trans hγT) ρ
      (mem_cutoff.mpr ⟨hz, hp, hγT⟩) hwin
  · rintro ⟨H, hH⟩
    filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually_ge_atTop
      (max H 2)] with T hT
    intro ρ hρ hwin
    obtain ⟨hz, hp, hγT⟩ := mem_cutoff.mp hρ
    have hh := hT.trans hwin.le
    have hγ : 1 < ρ.im := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
      ((le_max_right H 2).trans hh)
    have hd := hH ρ (mem_cutoff.mpr ⟨hz, hp, le_rfl⟩) ((le_max_left H 2).trans hh)
    rw [show (3 / 16 : ℝ) = (3 / 8) * (1 / 2) by norm_num] at hd
    simpa only [div_div] using (ordinate_log_bound_iff_windows hγ (by norm_num)
      (by norm_num) (by norm_num)).mp hd T hγT hwin

/-- A closed lower edge, imposed at every sufficiently large real height,
is equivalent to the open two-sided box of BGSTB Theorem 2. For a zero
in the open lower height window one can increase T slightly, giving a
strictly smaller horizontal width. Reflection supplies the other edge. -/
theorem bgstbThinBox_iff_eventually_closed_lower :
    BGSTBThinBox ↔ ∀ᶠ T : ℝ in atTop, ∀ ρ ∈ cutoff T, T ^ (3 / 8 : ℝ) < ρ.im →
      1 / 2 - 1 / (2 * Real.log T) ≤ ρ.re := by
  constructor
  · intro h
    filter_upwards [h] with T hT
    intro ρ hρ hγ
    linarith only [(abs_lt.mp (hT ρ hρ hγ)).1]
  · intro h
    obtain ⟨U, hU⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop U, eventually_gt_atTop (1 : ℝ)] with T hUT hT
    intro ρ hρ hγ
    have hc : ContinuousAt (fun t : ℝ => t ^ (3 / 8 : ℝ)) T := by fun_prop (disch := positivity)
    have he : ∀ᶠ t : ℝ in 𝓝 T, t ^ (3 / 8 : ℝ) < ρ.im := hc.tendsto.eventually (gt_mem_nhds hγ)
    obtain ⟨t, hTt, htγ⟩ := he.exists_gt
    obtain ⟨hz, hip, hiT⟩ := mem_cutoff.mp hρ
    have hmem : ρ ∈ cutoff t := mem_cutoff.mpr ⟨hz, hip, hiT.trans hTt.le⟩
    have hleft := hU t (hUT.trans hTt.le) ρ hmem htγ
    have hright := hU t (hUT.trans hTt.le) (reflect ρ) (reflect_mem hmem)
      (by simpa only [reflect_im] using htγ)
    rw [reflect_re] at hright
    have hlog := Real.log_lt_log (zero_lt_one.trans hT) hTt
    have hwidth : 1 / (2 * Real.log t) < 1 / (2 * Real.log T) :=
      one_div_lt_one_div_of_lt (mul_pos (by norm_num) (Real.log_pos hT))
        (by linarith only [hlog])
    exact abs_lt.mpr ⟨by linarith, by linarith⟩


/-- An inclusive left cutoff keeps the complement of the strictly right
tail. This identity includes zeros lying at either of the two boundaries. -/
theorem rightInclusiveCount_left_add_rightStrictTail (T d : ℝ) :
    rightInclusiveCount T (1 / 2 - d) + rightStrictTail T d = (Ncount 0 T : ℝ) := by
  let f := fun ρ : ℂ => if 1 / 2 - d ≤ ρ.re then (1 : ℝ) else 0
  change realSum T f + realSum T (fun ρ => if 1 / 2 + d < ρ.re then 1 else 0) = _
  rw [← realSum_reflect T f, ← realSum_add, ← realSum_one T]
  congr 1
  funext ρ
  dsimp only [f]
  rw [reflect_re]
  by_cases h : 1 / 2 + d < ρ.re
  · rw [if_neg (show ¬ (1 / 2 - d ≤ 1 - ρ.re) by linarith), if_pos h, zero_add]
  · rw [if_pos (show 1 / 2 - d ≤ 1 - ρ.re by linarith), if_neg h, add_zero]


/-- Under Theorem 3's density hypothesis, an inclusive cutoff on the
left side retains the total count up to o(N(T)/e). -/
theorem bgstb_left_cutoff_deficit_isLittleO_count_div_exp {b : ℝ} (hb : 1 / 2 < b)
    (h : BGSTBStripDensity b) :
    (fun T : ℝ => (Ncount 0 T : ℝ) - rightInclusiveCount T (1 / 2 - 1 / (2 * Real.log T)))
      =o[atTop] (fun T : ℝ => (Ncount 0 T : ℝ) / Real.exp 1) := by
  apply Asymptotics.IsBigO.trans_isLittleO _ (bgstb_endpoint_isLittleO_count_div_exp hb h)
  apply Asymptotics.IsBigO.of_bound'
  filter_upwards with T
  let d := 1 / (2 * Real.log T)
  have he := rightInclusiveCount_left_add_rightStrictTail T d
  have hn := sub_nonneg.mpr (rightInclusiveCount_le_count T (1 / 2 - d))
  have hp := rightInclusiveCount_nonneg T (1 / 2 + d)
  change ‖(Ncount 0 T : ℝ) - rightInclusiveCount T (1 / 2 - d)‖ ≤
    ‖rightInclusiveCount T (1 / 2 + d)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn, abs_of_nonneg hp]
  linarith only [he, rightStrictTail_le_inclusive T d]

/-- Count both boundary lines among the exceptions. Under Theorem 2
every such occurrence belongs to the initial height segment. -/
theorem bgstb_outside_count_le_initial_of_thinBox (h : BGSTBThinBox) :
    ∀ᶠ T : ℝ in atTop,
      realSum T (fun ρ => if 1 / (2 * Real.log T) ≤ |ρ.re - 1 / 2| then 1 else 0) ≤
        (Ncount 0 (T ^ (3 / 8 : ℝ)) : ℝ) := by
  classical
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T hh hT
  let H := T ^ (3 / 8 : ℝ)
  have hHT : H ≤ T := Real.rpow_le_self_of_one_le hT.le (by norm_num)
  have hf : (cutoff T).filter (fun ρ => ρ.im ≤ H) = cutoff H := by
    ext ρ
    simp only [Finset.mem_filter, mem_cutoff]
    grind
  calc
    _ ≤ realSum T (fun ρ => if ρ.im ≤ H then 1 else 0) := by
      apply realSum_mono
      intro ρ hρ
      by_cases hz : ρ.im ≤ H
      · rw [if_pos hz]
        split <;> norm_num
      · rw [if_neg hz, if_neg (hh ρ hρ (lt_of_not_ge hz)).not_ge]
    _ = _ := by
      rw [realSum, count_eq_sum]
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, hf, Nat.cast_sum]


/-- Positive half-width makes the two closed exceptional tails disjoint.
Reflection identifies their counts including multiplicity and boundary atoms. -/
theorem closed_displacement_count_eq_twice_right (T : ℝ) {d : ℝ} (hd : 0 < d) :
    realSum T (fun ρ => if d ≤ |ρ.re - 1 / 2| then 1 else 0) =
      2 * rightInclusiveCount T (1 / 2 + d) := by
  let f := fun ρ : ℂ => if 1 / 2 + d ≤ ρ.re then (1 : ℝ) else 0
  change _ = 2 * realSum T f
  calc
    _ = realSum T (fun ρ => f ρ + f (reflect ρ)) := ?_
    _ = _ := by rw [realSum_add, realSum_reflect, two_mul]
  congr 1
  funext ρ
  dsimp only [f]
  rw [reflect_re]
  by_cases hr : 1 / 2 + d ≤ ρ.re
  · have hl : ¬ 1 / 2 + d ≤ 1 - ρ.re := by linarith
    have ha : d ≤ |ρ.re - 1 / 2| := by linarith only [hr, le_abs_self (ρ.re - 1 / 2)]
    rw [if_pos ha, if_pos hr, if_neg hl, add_zero]
  · by_cases hl : 1 / 2 + d ≤ 1 - ρ.re
    · have ha : d ≤ |ρ.re - 1 / 2| := by linarith only [hl, neg_le_abs (ρ.re - 1 / 2)]
      rw [if_pos ha, if_neg hr, if_pos hl, zero_add]
    · have ha : |ρ.re - 1 / 2| < d := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [if_neg ha.not_ge, if_neg hr, if_neg hl, add_zero]

/-- Under the density assumption of Theorem 3, the total number of
occurrences outside the open box is little-o of T/e, counting both edges. -/
theorem bgstb_outside_isLittleO_height_div_exp {b : ℝ} (hb : 1 / 2 < b)
    (h : BGSTBStripDensity b) :
    (fun T : ℝ => realSum T (fun ρ => if 1 / (2 * Real.log T) ≤ |ρ.re - 1 / 2| then 1 else 0))
      =o[atTop] (fun T : ℝ => T / Real.exp 1) := by
  apply ((bgstb_endpoint_isLittleO_height_div_exp hb h).const_mul_left 2).congr' _ .rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  exact (closed_displacement_count_eq_twice_right T
    (one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos hT)))).symm

private theorem count_eq_of_empty_upper_window {H T σ : ℝ} (hHT : H ≤ T)
    (h : ∀ ρ ∈ cutoff T, H < ρ.im → ρ.re < σ) :
    rightInclusiveCount T σ = rightInclusiveCount H σ := by
  rw [rightInclusiveCount_split hHT]
  suffices hz : rightInclusiveWindow H T σ = 0 by rw [hz, add_zero]
  unfold rightInclusiveWindow realSum
  apply Finset.sum_eq_zero
  intro ρ hρ
  have hw : ¬ (H < ρ.im ∧ σ ≤ ρ.re) := fun hw => (h ρ hρ hw.1).not_ge hw.2
  simp [hw]

/-- Any fixed finite positive-height head is uniformly negligible compared
to the critical density power up to real part 1. -/
private theorem fixed_head_eventually_small (U ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ,
      rightInclusiveCount U σ ≤ ε * T ^ (2 * (1 - σ)) := by
  classical
  let s := insert 0 ((cutoff U).image Complex.re)
  have hne : s.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let b := s.max' hne
  have hb : b < 1 := by
    have hm : b ∈ s := s.max'_mem hne
    rcases Finset.mem_insert.mp hm with he | hm
    · rw [he]; norm_num
    · obtain ⟨ρ, hρ, he⟩ := Finset.mem_image.mp hm
      rw [← he]
      exact (mem_cutoff.mp hρ).1.2.2
  have hpow := (tendsto_rpow_atTop (show 0 < 2 * (1 - b) by linarith)).eventually_ge_atTop
    ((Ncount 0 U : ℝ) / ε)
  filter_upwards [hpow, eventually_ge_atTop (1 : ℝ)] with T hT hT₁
  intro σ
  by_cases hs : σ ≤ b
  · calc
      _ ≤ (Ncount 0 U : ℝ) := rightInclusiveCount_le_count _ _
      _ ≤ ε * T ^ (2 * (1 - b)) := by
        simpa only [mul_comm] using (div_le_iff₀ hε).mp hT
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hT₁ (by linarith)) hε.le
  · have hz : rightInclusiveCount U σ = 0 := by
      unfold rightInclusiveCount realSum
      apply Finset.sum_eq_zero
      intro ρ hρ
      have hmem : ρ.re ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hρ)
      have hlt : ρ.re < σ := (s.le_max' _ hmem).trans_lt (lt_of_not_ge hs)
      simp [if_neg hlt.not_ge]
    rw [hz]
    exact mul_nonneg hε.le (Real.rpow_nonneg (by linarith) _)

/-- High ordinates above H with scaled displacement at most A cannot
contribute at threshold 1/2+d past S once d log S reaches A. -/
private theorem count_eq_head_of_ordinate_bound {A H S T d : ℝ}
    (hbound : ∀ ρ : ℂ, ρ ∈ cutoff ρ.im → H ≤ ρ.im →
      |ρ.re - 1 / 2| * Real.log ρ.im ≤ A)
    (hHS : H ≤ S) (hS : 1 < S) (hST : S ≤ T) (hd : 0 < d)
    (hbudget : A ≤ d * Real.log S) :
    rightInclusiveCount T (1 / 2 + d) = rightInclusiveCount S (1 / 2 + d) := by
  apply count_eq_of_empty_upper_window hST
  intro ρ hρ hγ
  by_contra! hb
  obtain ⟨hz, hp, _⟩ := mem_cutoff.mp hρ
  have hh := hbound ρ (mem_cutoff.mpr ⟨hz, hp, le_rfl⟩) (hHS.trans hγ.le)
  have hmark : d ≤ |ρ.re - 1 / 2| :=
    (show d ≤ ρ.re - 1 / 2 by linarith only [hb]).trans (le_abs_self _)
  have hlog := Real.log_lt_log (zero_lt_one.trans hS) hγ
  exact ((mul_lt_mul_of_pos_left hlog hd).trans_le
    ((mul_le_mul_of_nonneg_right hmark (Real.log_pos (hS.trans hγ)).le).trans hh)).not_ge
    hbudget

/-- Exact count with the effective height cutoff at every positive
displacement. Analytic multiplicities and the cutoff at equality are retained. -/
theorem EventualOrdinateLogBound.count_eq_clipped {A : ℝ} (h : EventualOrdinateLogBound A) :
    ∃ H : ℝ, 1 < H ∧ ∀ T d : ℝ, 0 < d →
      rightInclusiveCount T (1 / 2 + d) =
        rightInclusiveCount (min T (max H (Real.exp (A / d)))) (1 / 2 + d) := by
  obtain ⟨U, hU⟩ := h
  let H := max U 2
  have hH : 1 < H := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right U 2)
  refine ⟨H, hH, ?_⟩
  intro T d hd
  let S := max H (Real.exp (A / d))
  change rightInclusiveCount T _ = rightInclusiveCount (min T S) _
  rcases le_total T S with hTS | hST
  · rw [min_eq_left hTS]
  · rw [min_eq_right hST]
    have hHS : H ≤ S := le_max_left _ _
    have he := Real.log_le_log (Real.exp_pos (A / d))
      (show Real.exp (A / d) ≤ S from le_max_right _ _)
    rw [Real.log_exp] at he
    exact count_eq_head_of_ordinate_bound hU ((le_max_left U 2).trans hHS)
      (hH.trans_le hHS) hST hd (by simpa only [mul_comm] using (div_le_iff₀ hd).mp he)

/-- Beyond every fixed scaled strike K greater than A, the strong
little-o count is uniform all the way to real part 1. -/
theorem EventualOrdinateLogBound.strong_strip {A K : ℝ} (h : EventualOrdinateLogBound A)
    (hK : 0 < K) (hAK : A < K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 + K / Real.log T) 1,
      rightInclusiveCount T σ ≤ ε * T ^ (2 * (1 - σ)) := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨q, hqlo, hq₁⟩ := exists_between (show max (0 : ℝ) (A / K) < 1 from
    max_lt zero_lt_one ((div_lt_iff₀ hK).mpr (by simpa only [one_mul] using hAK)))
  have hq := (le_max_left 0 (A / K)).trans_lt hqlo
  have hA := (div_lt_iff₀ hK).mp ((le_max_right 0 (A / K)).trans_lt hqlo)
  let d₀ := (1 - q) / 4
  have hd₀ : 0 < d₀ := by dsimp [d₀]; linarith
  let S := max (max H 2) (Real.exp (A / d₀))
  have hHS : H ≤ S := (le_max_left H 2).trans (le_max_left _ _)
  have hS : 1 < S := (by norm_num : (1 : ℝ) < 2).trans_le
    ((le_max_right H 2).trans (le_max_left _ _))
  have he := Real.log_le_log (Real.exp_pos (A / d₀))
    (show Real.exp (A / d₀) ≤ S from le_max_right _ _)
  rw [Real.log_exp] at he
  have hfar : A ≤ d₀ * Real.log S := by simpa only [mul_comm] using (div_le_iff₀ hd₀).mp he
  obtain ⟨C, hC, hcount⟩ := exists_count_le_height_log
  let η := (1 - q) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  intro ε hε
  have hl := (isLittleO_log_rpow_atTop hη).bound (div_pos hε hC)
  filter_upwards [eventually_ge_atTop S, fixed_head_eventually_small S ε hε,
    (tendsto_rpow_atTop hq).eventually_ge_atTop (max H 9), hl] with T hST hfixed hhead hlog
  have hT := hS.trans_le hST
  have hTp := zero_lt_one.trans hT
  have hL := Real.log_pos hT
  intro σ hσ
  let d := σ - 1 / 2
  have hσeq : 1 / 2 + d = σ := by dsimp [d]; ring
  have hKle : K / Real.log T ≤ d := by dsimp [d]; linarith only [hσ.1]
  have hd := (div_pos hK hL).trans_le hKle
  by_cases hhigh : d₀ ≤ d
  · have heq := count_eq_head_of_ordinate_bound hH hHS hS hST hd
      (hfar.trans (mul_le_mul_of_nonneg_right hhigh (Real.log_pos hS).le))
    rw [hσeq] at heq
    rw [heq]
    exact hfixed σ
  have h9 := (le_max_right H 9).trans hhead
  have hsmall : 1 < T ^ q := (by norm_num : (1 : ℝ) < 9).trans_le h9
  have hbudget : A ≤ d * Real.log (T ^ q) := by
    rw [Real.log_rpow hTp]
    nlinarith only [hA, mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mp hKle) hq.le]
  have heq := count_eq_head_of_ordinate_bound hH ((le_max_left H 9).trans hhead) hsmall
    (Real.rpow_le_self_of_one_le hT.le hq₁.le) hd hbudget
  rw [hσeq] at heq
  change ‖Real.log T‖ ≤ ε / C * ‖T ^ η‖ at hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL,
    abs_of_pos (Real.rpow_pos_of_pos hTp η)] at hlog
  have hpay : C * Real.log T ≤ ε * T ^ η := by
    calc C * Real.log T ≤ C * (ε / C * T ^ η) := mul_le_mul_of_nonneg_left hlog hC.le
         _ = ε * T ^ η := by field_simp
  have hlogshort : Real.log (T ^ q) ≤ Real.log T :=
    Real.log_le_log (Real.rpow_pos_of_pos hTp q) (Real.rpow_le_self_of_one_le hT.le hq₁.le)
  have hexp : η + q ≤ 2 * (1 - σ) := by
    dsimp only [d₀, d] at hhigh
    dsimp only [η]
    linarith only [le_of_not_ge hhigh]
  rw [heq]
  calc
    _ ≤ (Ncount 0 (T ^ q) : ℝ) := rightInclusiveCount_le_count _ _
    _ ≤ C * T ^ q * Real.log (T ^ q) := hcount _ h9
    _ ≤ C * T ^ q * Real.log T :=
      mul_le_mul_of_nonneg_left hlogshort (mul_nonneg hC.le (Real.rpow_nonneg hTp.le _))
    _ = (C * Real.log T) * T ^ q := by ring
    _ ≤ (ε * T ^ η) * T ^ q := mul_le_mul_of_nonneg_right hpay (Real.rpow_nonneg hTp.le _)
    _ = ε * T ^ (η + q) := by rw [mul_assoc, ← Real.rpow_add hTp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT.le hexp) hε.le

/-- The strong BGSTB strip already follows whenever the eventual
ordinate coefficient is strictly below 1/2. -/
theorem EventualOrdinateLogBound.bgstbStripDensity {A : ℝ} (h : EventualOrdinateLogBound A)
    (hA : A < 1 / 2) : BGSTBStripDensity 1 := by
  intro ε hε
  simpa only [div_div] using h.strong_strip (by norm_num : (0 : ℝ) < 1 / 2) hA ε hε

/-- With a finite ordinate coefficient, the only extra test for strong
density down to strike 1/2 is the inclusive count at that very strike. -/
theorem EventualOrdinateLogBound.bgstbStripDensity_iff_endpoint {A : ℝ}
    (h : EventualOrdinateLogBound A) :
    BGSTBStripDensity 1 ↔
      (fun T : ℝ => rightInclusiveCount T (1 / 2 + 1 / (2 * Real.log T))) =o[atTop]
        (fun T : ℝ => T / Real.exp 1) := by
  constructor
  · exact bgstb_endpoint_isLittleO_height_div_exp (by norm_num : (1 / 2 : ℝ) < 1)
  · intro he ε hε
    let K := max A 0 + 1
    have hK : 0 < K := by dsimp [K]; linarith only [le_max_right A 0]
    have hAK : A < K := by dsimp [K]; linarith only [le_max_left A 0]
    have hδ : 0 < ε * Real.exp 1 / Real.exp (2 * K) := by positivity
    filter_upwards [h.strong_strip hK hAK ε hε, he.bound hδ,
      eventually_gt_atTop (1 : ℝ)] with T hlarge hedge hT
    intro σ hσ
    by_cases hcut : 1 / 2 + K / Real.log T ≤ σ
    · exact hlarge _ ⟨hcut, hσ.2⟩
    have hb : rightInclusiveCount T (1 / 2 + 1 / (2 * Real.log T)) ≤
        (ε * Real.exp 1 / Real.exp (2 * K)) * (T / Real.exp 1) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (rightInclusiveCount_nonneg _ _),
        abs_of_pos (div_pos (zero_lt_one.trans hT) (Real.exp_pos 1))] using hedge
    have hscale : (ε * Real.exp 1 / Real.exp (2 * K)) * (T / Real.exp 1) =
        ε * (T / Real.exp (2 * K)) := by field_simp
    rw [hscale, ← bgstb_scaled_height hT K] at hb
    exact ((rightInclusiveCount_antitone T hσ.1).trans hb).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT.le
        (by linarith only [le_of_not_ge hcut])) hε.le)

/-- Every finite bound on scaled ordinate displacement suffices for the
one-log estimate at slope two. -/
theorem EventualOrdinateLogBound.uniformSelbergDensity_two {A : ℝ}
    (h : EventualOrdinateLogBound A) : UniformSelbergDensity 2 := by
  let K := max A 0 + 1
  have hK : 0 < K := by dsimp [K]; linarith only [le_max_right A 0]
  have hAK : A < K := by dsimp [K]; linarith only [le_max_left A 0]
  apply uniformSelbergDensity_two_of_large_strikes K
  simpa only [one_mul] using h.strong_strip hK hAK 1 zero_lt_one

/-- The BGSTB thin box supplies coefficient 3/16, strictly inside the
range of ordinate bounds giving strong strip density. -/
theorem bgstbStripDensity_one_of_thinBox (h : BGSTBThinBox) : BGSTBStripDensity 1 :=
  (bgstbThinBox_iff_ordinateLogBound.mp h).bgstbStripDensity (by norm_num)

theorem uniformSelbergDensity_two_of_thinBox (h : BGSTBThinBox) : UniformSelbergDensity 2 :=
  uniformSelbergDensity_two_of_full_bgstb (bgstbStripDensity_one_of_thinBox h)

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.uniformSelbergDensity_two_of_thinBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_two_of_thinBox

end RiemannResearch.Analysis.ActualZeroOrdinate
