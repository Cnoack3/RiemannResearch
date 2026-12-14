/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotBalancedScale
import RiemannResearch.Analysis.ConreyBaluyotFlexibleScale
import RiemannResearch.Analysis.ConreyBaluyotWeightedBox
import RiemannResearch.Analysis.ConreyBaluyotWeightedResidue
import Mathlib.Tactic.GCongr
import RiemannResearch.Analysis.ConreyBaluyotLambertL1
import RiemannResearch.Analysis.ConreyBaluyotFirstDepth
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotCRTDiscrepancy
import RiemannResearch.Analysis.ConreyBaluyotMovingEulerTail
import RiemannResearch.Analysis.ConreyBaluyotReducedProducts
import RiemannResearch.Analysis.ActualSelbergNearExcessCriterion
import RiemannResearch.Analysis.ActualMovingExcessGrid
import RiemannResearch.Analysis.ActualMovingSlopeTwoDetector
import RiemannResearch.Analysis.ActualMovingBlockGrid
import RiemannResearch.Analysis.ConreyBaluyotMovingCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shortening the signed sum needed for a fixed one-log slope

For a desired slope a, discard pairs with either divisor at most
T exp((2-a)k)/y. Complete the shift interval to truncate the remaining
sum in its product variable. The costs are both O(exp(-ak)).
At a = 9/8 one may take y = T^(9/16) or choose a new scale at each strike.
The final implication is conditional on a one-sided bound for the
remaining signed finite sum.

Source: the user's moving-excess problem. The Fourier estimate used below
is residueRows_weighted_box. The factor 64k replaces the fourth power
of the augmented harmonic sum at 18N, preserving the same error constant.
-/
noncomputable section
open Filter Set
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

/-- Retain both Möbius signs in the square above the lower cutoff. -/
def cornerRows (T σ y : ℝ) (N J X D : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
    if D < d ∧ D < e then
      mellinRealCoeff σ y d * mellinRealCoeff σ y e * residueError T (2 * σ) J X d e
    else 0

/-- The two deleted strips use just one Lambert mass each. This estimate
has no harmonic factor in the cutoff D. -/
theorem residueRows_corner {T σ y : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ) (hs' : σ ≤ 1)
    (hy : 0 < y) (hw : 1 / 2 ≤ (weight σ y).re) (N J X D : ℕ) :
    |residueRows T σ y N J X - cornerRows T σ y N J X D| ≤
      768 * T ^ (-(2 * σ)) * y * D := by
  let w := fun n => |mellinRealCoeff σ y n|
  let r := fun n : ℕ => if n ≤ D then (1 : ℝ) else 0
  let B := 24 * T ^ (-(2 * σ)) * poleZeta σ
  have hw0 (d : ℕ) : 0 ≤ w d := abs_nonneg _
  have hr0 (d : ℕ) : 0 ≤ r d := by unfold r; split <;> norm_num
  have hw1 (d : ℕ) (hd : 0 < d) : w d ≤ 1 := by
    simpa only [w,Complex.norm_real,Real.norm_eq_abs] using norm_mellinRealCoeff_le_one hs hy hd
  have hz := poleZeta_pos hs
  have hB : 0 ≤ B := by unfold B; positivity
  have hc : (∑ n ∈ Finset.Icc 1 N, r n) ≤ (D : ℝ) := by
    unfold r
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    have hh : {n ∈ Finset.Icc 1 N | n ≤ D} ⊆ Finset.Icc 1 D := by
      intro n hn
      obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1,hv⟩
    have hh' := Finset.card_le_card hh
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hh'
    exact_mod_cast hh'
  trans ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, (r d * w e + w d * r e) * B
  · rw [residueRows,cornerRows,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro d hd
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro e he
    have hd0 := (Finset.mem_Icc.mp hd).1
    have he0 := (Finset.mem_Icc.mp he).1
    have hp := add_nonneg (mul_nonneg (hr0 d) (hw0 e)) (mul_nonneg (hw0 d) (hr0 e))
    split_ifs with h
    · rw [sub_self,abs_zero]
      exact mul_nonneg hp hB
    rw [sub_zero,abs_mul,abs_mul]
    refine mul_le_mul ?_ (residueError_pole ht hs hs' hd0 he0 J X) (abs_nonneg _) hp
    change w d * w e ≤ _
    by_cases hx : d ≤ D
    · apply le_add_of_le_of_nonneg _ (mul_nonneg (hw0 d) (hr0 e))
      exact mul_le_mul_of_nonneg_right (by simpa only [r,if_pos hx] using hw1 d hd0) (hw0 e)
    · have hx' : e ≤ D := le_of_not_gt (fun h' => h ⟨lt_of_not_ge hx,h'⟩)
      apply le_add_of_nonneg_of_le (mul_nonneg (hr0 d) (hw0 e))
      exact mul_le_mul_of_nonneg_left (by simpa only [r,if_pos hx'] using hw1 e he0) (hw0 d)
  · let W := ∑ i ∈ Finset.Icc 1 N, w i
    let R := ∑ i ∈ Finset.Icc 1 N, r i
    have hwz : W * poleZeta σ ≤ 16 * y := mellinRealCoeff_l1 hs hy hw N
    have hr : 0 ≤ R := Finset.sum_nonneg fun n _ => hr0 n
    have hq := mul_le_mul hwz hc hr (by positivity)
    have hid : (∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, (r d * w e + w d * r e) * B) =
        (R * W + W * R) * B := by
      unfold R W
      simp only [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [hid]
    change W * poleZeta σ * R ≤ _ at hq
    unfold B
    linarith only [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ T ^ (-(2 * σ)))]

/-- The largest integral cutoff whose two discarded strips meet the budget. -/
def cornerCut (T : ℝ) (k : ℕ) (y a : ℝ) : ℕ :=
  ⌊T * Real.exp ((2 - a) * k) / y⌋₊

/-- The Fourier estimate pays for discarding the product tail above T times
this number. The prefix is capped at the full available length. -/
def cornerDepth (T : ℝ) (k : ℕ) (N : ℕ) (a : ℝ) : ℕ :=
  max 1 ⌈64 * (N : ℝ) ^ 2 * k /
    (T * Real.exp ((2 - a) * k))⌉₊

def cornerPrefix (T : ℝ) (k : ℕ) (y a : ℝ) : ℝ :=
  let N := scaleLength T y
  let H := cornerDepth T k N a
  let X := if H ≤ N then ⌊T * H⌋₊ else eulerProductCut T N
  cornerRows T (movingSigma T k) y N (9*N) X (cornerCut T k y a)

private theorem power_budget {T : ℝ} (ht : 1 < T) (k : ℕ) (a : ℝ) :
    T ^ (-(2 * movingSigma T k)) * (T * Real.exp ((2 - a) * k)) = Real.exp (-a * k) := by
  rw [← mul_assoc,moving_exponential_power ht,← Real.exp_add]
  congr 1
  ring

/-- Absorb the two harmonic sums using N ≥ 10 y log T and the Mellin
coefficient mass. The normalization keeps the tail constant equal to 400. -/
theorem ScaleFits.weighted_corner_cost {T y : ℝ} {k : ℕ} (h : ScaleFits T k y) :
    let N := scaleLength T y
    31680 * N * y * (2 * movingSigma T k - 1) * reciprocalMass N ^ 2 ≤
      400 * (64 * (N : ℝ) ^ 2 * k) := by
  intro N
  obtain ⟨hy, _, hn, hnt, _⟩ := h.sizes
  have hl : 1 ≤ Real.log T := by linarith only [h.log_large]
  have hl0 := zero_lt_one.trans_le hl
  have hy0 : 0 < y := by linarith
  have hR : reciprocalMass N ≤ 2 * Real.log T := by
    apply (reciprocalMass_le _).trans
    linarith only [Real.log_le_log (Nat.cast_pos.mpr hn) hnt, hl]
  have hR0 := reciprocalMass_nonneg N
  have hc : y ≤ (N : ℝ) / (10 * Real.log T) := by
    rw [le_div_iff₀ (by positivity)]
    have he : 10 * y * Real.log T ≤ (N : ℝ) := Nat.le_ceil _
    linarith only [he]
  rw [show 2 * movingSigma T k - 1 = 2 * (k : ℝ) / Real.log T by unfold movingSigma; ring]
  calc
    _ ≤ 31680 * N * ((N : ℝ) / (10 * Real.log T)) * (2 * (k : ℝ) / Real.log T) *
        (2 * Real.log T) ^ 2 := by gcongr
    _ = 25344 * (N : ℝ) ^ 2 * k := by field_simp <;> ring
    _ ≤ _ := by linarith only [show 0 ≤ (N : ℝ) ^ 2 * k by positivity]

/-- Unconditional signed approximation. Both arithmetic tails are bounded at
the target rate, with an absolute constant independent of the slope. -/
theorem ScaleFits.corner_approx {T y : ℝ} {k : ℕ} (h : ScaleFits T k y) (a : ℝ) :
    |scaleRows T k y - cornerPrefix T k y a| ≤ 1168 * Real.exp (-a * k) := by
  let N := scaleLength T y
  let σ := movingSigma T k
  let H := cornerDepth T k N a
  let X := eulerProductCut T N
  let Z := if H ≤ N then ⌊T * H⌋₊ else X
  have ht := h.height
  have ht1 : 1 < T := by linarith
  have ht0 := zero_lt_one.trans ht1
  obtain ⟨hy,_,_,_,_,hs,hs1⟩ := h.sizes
  have hy0 : 0 < y := by linarith
  have hb : T ^ (-(2 * σ)) * (T * Real.exp ((2 - a) * k)) = Real.exp (-a * k) :=
    power_budget ht1 k a
  have hd : |residueRows T σ y N (9*N) Z - cornerPrefix T k y a| ≤
      768 * Real.exp (-a * k) := by
    apply (residueRows_corner ht0 hs (by linarith) hy0 h.weight_lower N (9*N) Z
      (cornerCut T k y a)).trans
    have hc : (cornerCut T k y a : ℝ) ≤ T * Real.exp ((2 - a) * k) / y :=
      Nat.floor_le (by positivity)
    rw [← hb]
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hy0).mp hc)
      (by positivity : 0 ≤ T ^ (-(2 * σ)))]
  have he : |scaleRows T k y - residueRows T σ y N (9*N) Z| ≤
      400 * Real.exp (-a * k) := by
    by_cases hH : H ≤ N
    · have hH1 : 1 ≤ H := le_max_left _ _
      have hx : ⌊T * H⌋₊ ≤ X := by
        apply (Nat.cast_le (α := ℝ)).mp
        apply (Nat.floor_le (by positivity : 0 ≤ T * H)).trans
        unfold X eulerProductCut
        rw [Nat.cast_mul]
        exact mul_le_mul ((show T ≤ 8 * T by linarith).trans (Nat.le_ceil _))
          (Nat.cast_le.mpr hH) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hx' : (X : ℝ) ≤ T * ((9*N : ℕ) : ℝ) := by
        have hu : (⌈8*T⌉₊ : ℝ) ≤ 9*T := by
          linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*T),ht]
        unfold X eulerProductCut
        push_cast
        linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) N)]
      rw [show Z = ⌊T * H⌋₊ from if_pos hH]
      apply (residueRows_weighted_box ht0 hs hy0 h.weight_lower N hH1 hx hx').trans
      have hh : 64 * (N : ℝ) ^ 2 * k /
          (T * Real.exp ((2 - a) * k)) ≤ H :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      have hs0 : 1 ≤ 2 * σ := by unfold σ; linarith
      have hP : (H : ℝ) ^ (-(2 * σ)) * H ≤ 1 := by
        have hHp : 0 < (H : ℝ) := Nat.cast_pos.mpr hH1
        rw [← Real.rpow_add_one hHp.ne']
        exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hH1) (by linarith)
      rw [Real.mul_rpow ht0.le (Nat.cast_nonneg _),← hb]
      have h1 := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (by positivity : 0 < T * Real.exp ((2 - a) * k))).mp hh)
        (by positivity : 0 ≤ T ^ (-(2 * σ)) * (H : ℝ) ^ (-(2 * σ)))
      have h2 := mul_le_mul_of_nonneg_left hP
        (by positivity : 0 ≤ T ^ (-(2 * σ)) * (T * Real.exp ((2 - a) * k)))
      have h3 := mul_le_mul_of_nonneg_left h.weighted_corner_cost
        (by positivity : 0 ≤ T ^ (-(2 * σ)) * (H : ℝ) ^ (-(2 * σ)))
      change T ^ (-(2 * σ)) * (H : ℝ) ^ (-(2 * σ)) *
          (31680 * N * y * (2 * σ - 1) * reciprocalMass N ^ 2) ≤
        T ^ (-(2 * σ)) * (H : ℝ) ^ (-(2 * σ)) * (400 * (64 * (N : ℝ) ^ 2 * k)) at h3
      linarith only [h1,h2,h3]
    · rw [show Z = X from if_neg hH]
      change |scaleRows T k y - scaleRows T k y| ≤ _
      rw [sub_self,abs_zero]
      positivity
  apply (abs_sub_le _ (residueRows T σ y N (9*N) Z) _).trans
  linarith only [hd,he]

/-- At the long moving scale all analytic costs have exponent two. -/
theorem long_scale_fits {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      ScaleFits T k (movingScale T k) := by
  filter_upwards [eventually_ge_atTop (8 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 32,
    eventually_powerScale_fits,eventually_movingClip_short hB (2 + 4 * B),
    (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1/4)]
    with T ht hl hf hclip hcap k hk hb
  have ht1 : 1 < T := by linarith
  have hl0 := Real.log_pos ht1
  have hs := hf 2 le_rfl (by push_cast; linarith) 1 ⟨le_rfl,by norm_num⟩
  have hu := movingScale_calibration ht1 hk
  have hy : powerScale T 1 ≤ movingScale T k := by
    apply le_trans _ hu.1
    rw [powerScale,Real.rpow_def_of_pos (zero_lt_one.trans ht1),mul_comm]
  rw [← mul_div_assoc] at hcap
  refine ⟨ht,by linarith,hk,(div_le_div_of_nonneg_right hb hl0.le).trans hcap,
    hs.large.trans hy,hu.2.1,?_⟩
  have he : Real.exp (4 * k) ≤ (Real.log T) ^ (4 * B) := by
    rw [Real.rpow_def_of_pos hl0,Real.exp_le_exp]
    linarith only [hb]
  have hc := hclip k hk hb
  rw [Real.rpow_add hl0,Real.rpow_two,← mul_assoc] at hc
  exact (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (movingClip T k : ℝ) * (Real.log T)^2 by positivity)).trans hc

/-- Even at the full moving length, cancellation beyond the two
discarded strips is needed only for an upper bound. -/
theorem long_excess_le_corner {B : ℝ} (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      rightLogExcessWindow (T / 2) T (movingSigma T k) ≤
        D * T * Real.exp (-2 * (k : ℝ)) + 128 * T * cornerPrefix T k (movingScale T k) 2 := by
  obtain ⟨η,Y,U,C,hη,hC,h⟩ := excess_le_scaleRows
  refine ⟨C * (Real.exp 2 + 1) + 128 * 1168,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop U, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop Y, long_scale_fits hB,
    (moving_ratio_tendsto_zero B).eventually_le_const hη] with T hu ht hy hf hcap k hk hb
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  rw [← mul_div_assoc] at hcap
  have hq := (div_le_div_of_nonneg_right hb hl.le).trans hcap
  have hw := hf k hk hb
  have hY : Y ≤ movingScale T k := by linarith only [hy,hl,hw.large]
  have hx := h T hu k hq _ hY hw
  rw [(movingScale_calibration ht hk).2.2] at hx
  linarith only [hx,mul_le_mul_of_nonneg_left (abs_le.mp (hw.corner_approx 2)).2 ht0.le]

theorem movingSlopeTwoExcess_of_corner {B : ℝ} (hB : 0 < B)
    (h : ∃ C H : ℝ, 0 ≤ C ∧ ∀ T : ℝ, H ≤ T →
      T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      cornerPrefix T k (movingScale T k) 2 ≤ C * Real.exp (-2 * (k : ℝ))) :
    MovingSlopeTwoExcess B := by
  obtain ⟨C,H,hC,hc⟩ := h
  obtain ⟨D,hD,hd⟩ := long_excess_le_corner hB
  obtain ⟨U,hu⟩ := eventually_atTop.mp (hd.and (eventually_gt_atTop (0 : ℝ)))
  apply (moving_excess_iff_block_grid hB).mpr
  refine ⟨D+128*C,max U H,by positivity,?_⟩
  intro T ht hT k hk hb
  obtain ⟨hw,ht0⟩ := hu T ((le_max_left _ _).trans ht)
  have hp := hc T ((le_max_right _ _).trans ht) hT k hk hb
  change rightLogExcessWindow (T/2) T (movingSigma T k) ≤ _
  linarith only [hw k hk hb,mul_le_mul_of_nonneg_left hp ht0.le]

/-- On every moving grid the scale can be selected after seeing T and k.
An additive constant A in the scaled exponent costs only exp A. -/
theorem excess_le_cornerPrefix (B A : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      ∀ a : ℝ, a ≤ 2 → ∀ c ∈ Icc (1 : ℝ) (4 / 3), (a - c) * k ≤ A →
      rightLogExcessWindow (T / 2) T (movingSigma T k) ≤
        D * T * Real.exp (-a * k) + 128 * T * cornerPrefix T k (powerScale T c) a := by
  obtain ⟨η,Y,U,C,hη,hC,h⟩ := excess_le_scaleRows
  refine ⟨C * (Real.exp A + 1) + 128 * 1168,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop U, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop Y, eventually_powerScale_fits,
    (moving_ratio_tendsto_zero B).eventually_le_const (lt_min hη (by norm_num : (0:ℝ) < 1/16))]
    with T hu ht hY hfit hb k hk hkb a ha c hc hgap
  have hl := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  rw [← mul_div_assoc] at hb
  have hq := (div_le_div_of_nonneg_right hkb hl.le).trans hb
  have h16 : (k : ℝ) ≤ Real.log T / 16 := by
    linarith only [(div_le_iff₀ hl).mp (hq.trans (min_le_right _ _))]
  have hf := hfit k hk h16 c hc
  have hy : Y ≤ powerScale T c := by linarith only [hf.large,hY,hl]
  have hu' := h T hu k (hq.trans (min_le_left _ _)) _ hy hf
  have hp : powerScale T c ^ (-2 * ((k : ℝ) / Real.log T)) ≤
      Real.exp A * Real.exp (-a * k) := by
    rw [Real.rpow_def_of_pos (show 0 < powerScale T c from Real.exp_pos _),
      powerScale,Real.log_exp,← Real.exp_add,Real.exp_le_exp]
    rw [show c / 2 * Real.log T * (-2 * ((k : ℝ) / Real.log T)) = -c * k by field_simp]
    linarith only [hgap]
  have he : Real.exp (-2 * (k : ℝ)) ≤ Real.exp (-a * k) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Nat.cast_nonneg _))
  have hr := (abs_le.mp (hf.corner_approx a)).2
  linarith only [hu', mul_le_mul_of_nonneg_left (add_le_add hp he) (mul_pos hC ht0).le,
    mul_le_mul_of_nonneg_left hr ht0.le]

/-- The only remaining premise in this criterion concerns a signed finite
sum at a single favorable length per strike. -/
def TransitionCornerUpper (a : ℝ) : Prop :=
  ∃ A C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ k : ℕ, 2 ≤ k → (4 / 3 - a) * k < 2 * Real.log (Real.log T) →
    ∃ c ∈ Icc (1 : ℝ) (4 / 3), (a - c) * k ≤ A ∧
      cornerPrefix T k (powerScale T c) a ≤ C * Real.exp (-a * k)

theorem uniformSelbergDensity_of_transitionCorner {a : ℝ}
    (ha : 1 ≤ a) (ha' : a < 4 / 3) (h : TransitionCornerUpper a) :
    UniformSelbergDensity a := by
  obtain ⟨A,C,hC,hupper⟩ := h
  have ha0 := zero_lt_one.trans_le ha
  have hgap := sub_pos.mpr ha'
  let B := 2 / (4 / 3 - a)
  obtain ⟨D,hD,hbound⟩ := excess_le_cornerPrefix B A
  obtain ⟨H,hH⟩ := eventually_atTop.mp
    (hupper.and (hbound.and (eventually_gt_atTop (1 : ℝ))))
  have hH1 := (hH H le_rfl).2.2
  apply (uniformSelbergDensity_iff_dyadic_transition_logExcess 2 (by norm_num) ha0 ha').mpr
  refine ⟨(D + 128*C) * Real.exp a,H,by positivity,hH1,?_⟩
  intro T ht v _ hlo hhi
  obtain ⟨hu,hb,ht1⟩ := hH T (by linarith)
  have ht0 := zero_lt_one.trans ht1
  have hl := Real.log_pos ht1
  let x := (v - 1 / 2) * Real.log T
  let k := ⌊x⌋₊
  have hk : 2 ≤ k := Nat.le_floor (by norm_num; exact hlo.le)
  have hkx : (k : ℝ) ≤ x := Nat.floor_le (by unfold x; linarith)
  have hk' := (mul_le_mul_of_nonneg_left hkx hgap.le).trans_lt hhi
  have hkb : (k : ℝ) ≤ B * Real.log (Real.log T) := by
    rw [show B = 2 / (4 / 3 - a) by rfl, div_mul_eq_mul_div, le_div_iff₀ hgap]
    linarith only [hk']
  obtain ⟨c,hc,hcost,hp⟩ := hu k hk hk'
  have hv : movingSigma T k ≤ v := by
    unfold movingSigma
    linarith only [(div_le_iff₀ hl).mpr hkx]
  have hexp : Real.exp (-a * k) ≤ Real.exp a * Real.exp (-(a * Real.log T) * (v - 1 / 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hf : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    unfold x at hf
    linarith only [mul_lt_mul_of_pos_left hf ha0]
  apply (moving_excess_antitone _ _ hv).trans
  have hw := hb k hk hkb a (by linarith) c hc hcost
  linarith only [hw, mul_le_mul_of_nonneg_left hp ht0.le,
    mul_le_mul_of_nonneg_left hexp (show 0 ≤ (D+128*C)*T by positivity)]

/-- Fixed scale y = T^(9/16). A one-sided estimate up to the exact
transition 48/5 suffices for the full one-log bound at 9/8. -/
theorem uniformSelbergDensity_nine_eighths_of_corner
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) < 48 / 5 * Real.log (Real.log T) →
      cornerPrefix T k (powerScale T (9 / 8)) (9 / 8) ≤ C * Real.exp (-(9 / 8) * k)) :
    UniformSelbergDensity (9 / 8) := by
  apply uniformSelbergDensity_of_transitionCorner (by norm_num) (by norm_num)
  obtain ⟨C,hC,h⟩ := h
  refine ⟨0,C,hC,?_⟩
  filter_upwards [h] with T ht k hk hb
  exact ⟨9 / 8,by constructor <;> norm_num,by simp,ht k hk (by linarith only [hb])⟩

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.ScaleFits.corner_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScaleFits.corner_approx

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.excess_le_cornerPrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms excess_le_cornerPrefix

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformSelbergDensity_nine_eighths_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_nine_eighths_of_corner

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.long_excess_le_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms long_excess_le_corner

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.movingSlopeTwoExcess_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms movingSlopeTwoExcess_of_corner

end RiemannResearch.Analysis.ConreyBaluyot
