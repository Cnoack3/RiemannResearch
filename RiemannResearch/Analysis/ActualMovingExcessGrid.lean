/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualMovingSlopeTwoDetector
import RiemannResearch.Analysis.ActualBGSTBVerticalLog
import RiemannResearch.Analysis.ActualBGSTBExcessIncrements
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite grid for the moving slope-two excess

Source: the request to discharge MovingSlopeTwoExcess (75 / 14).
The original open estimate concerns all sufficiently large real heights.
It is equivalent to a finite test of cumulative excess at each power
of two. The number of tested strikes is at most B log log T.
All counts preserve analytic multiplicity.
-/

noncomputable section
open Set Filter Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate

theorem moving_excess_antitone (H T : ℝ) : Antitone (rightLogExcessWindow H T) := by
  intro a b hab
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hab)
    (rightInclusiveWindow_nonneg H T b)).trans (rightLogExcessWindow_sub_bounds H T a b hab).1)

theorem moving_excess_height {T U : ℝ} (htu : T ≤ U) (v : ℝ) :
    rightLogExcessWindow 0 T v ≤ rightLogExcessWindow 0 U v := by
  rw [rightLogExcessWindow_split_height htu v]
  exact le_add_of_nonneg_right (rightLogExcessWindow_nonneg _ _ _)

theorem moving_power_eq {T : ℝ} (ht : 0 < T) (v : ℝ) :
    T ^ (2 * (1 - v)) = T * Real.exp (-2 * ((v - 1 / 2) * Real.log T)) := by
  rw [Real.rpow_def_of_pos ht, show Real.log T * (2 * (1 - v)) =
    Real.log T + -2 * ((v - 1 / 2) * Real.log T) by ring,
    Real.exp_add, Real.exp_log ht]

theorem moving_log_cost {T v : ℝ} (ht : 1 < T) (hv : v ≤ 3 / 4) :
    Real.log T ≤ 2 * T ^ (2 * (1 - v)) := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans ht)]
  linarith only [Real.add_one_le_exp (Real.log T * (2 * (1 - v))),
    mul_le_mul_of_nonneg_left hv (Real.log_pos ht).le]

/-- The additive cap error and the constant lower displacement can both
be removed. At the lower end use the exact stop-loss increment bound. -/
theorem MovingSlopeTwoExcess.clean {B : ℝ} (hd : MovingSlopeTwoExcess B)
    (hB : 0 < B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ v ∈ Icc (1 / 2 : ℝ) (3 / 4),
      (v - 1 / 2) * Real.log T ≤ B * Real.log (Real.log T) →
      rightLogExcessWindow (T / 2) T v ≤ D * T ^ (2 * (1 - v)) := by
  obtain ⟨A,D,E,H,hD,hE,hH,h⟩ := hd
  obtain ⟨K,hK,hcount⟩ := exists_count_le_height_log
  let m := max A 1
  have hm : 1 ≤ m := le_max_right _ _
  have hm0 := zero_lt_one.trans_le hm
  refine ⟨D + 2 * E + m * K * Real.exp (2 * m), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop H, eventually_ge_atTop (9 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * m),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (m / B)]
    with T hT h9 h4 hmax
  intro v hv hvB
  have ht := hH.trans_le hT
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  let w := 1 / 2 + m / Real.log T
  have hw : w ≤ 3 / 4 := by
    unfold w
    linarith only [(div_le_iff₀ hl).mpr (show m ≤ 1 / 4 * Real.log T by linarith only [h4])]
  have he : (w - 1 / 2) * Real.log T = m := by
    unfold w
    field_simp
    <;> ring
  have hwB : (w - 1 / 2) * Real.log T ≤ B * Real.log (Real.log T) := by
    rw [he, mul_comm B]
    exact (div_le_iff₀ hB).mp hmax
  have hwa : 1 / 2 + A / Real.log T ≤ w :=
    add_le_add_right (div_le_div_of_nonneg_right (le_max_left _ _) hl.le) _
  have hbound (y : ℝ) (hy : w ≤ y) (hy' : y ≤ 3 / 4)
      (hyB : (y - 1 / 2) * Real.log T ≤ B * Real.log (Real.log T)) :
      rightLogExcessWindow (T / 2) T y ≤ (D + 2 * E) * T ^ (2 * (1 - y)) := by
    have hu := h T hT y ⟨hwa.trans hy, hy'⟩ hyB
    rw [show -(2 * Real.log T) * (y - 1 / 2) = -2 * ((y - 1 / 2) * Real.log T) by ring,
      mul_assoc D, ← moving_power_eq ht0] at hu
    linarith only [hu, mul_le_mul_of_nonneg_left (moving_log_cost ht hy') hE]
  rw [add_mul]
  rcases le_total w v with hle | hle
  · exact le_add_of_le_of_nonneg (hbound _ hle hv.2 hvB) (by positivity)
  have hpow := Real.rpow_le_rpow_of_exponent_le ht.le
    (show 2 * (1 - w) ≤ 2 * (1 - v) by linarith only [hle])
  have hright := (hbound _ le_rfl hw hwB).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hn : rightInclusiveWindow (T / 2) T v ≤ K * T * Real.log T := by
    rw [rightInclusiveWindow_eq_sub (by linarith : T / 2 ≤ T)]
    exact (sub_le_self _ (rightInclusiveCount_nonneg _ _)).trans
      ((rightInclusiveCount_le_count _ _).trans (hcount T h9))
  have hx : (v - 1 / 2) * Real.log T ≤ m := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right hle _) hl.le
  have hp : T ≤ Real.exp (2 * m) * T ^ (2 * (1 - v)) := by
    rw [moving_power_eq ht0, mul_left_comm, ← Real.exp_add]
    exact le_mul_of_one_le_right ht0.le (Real.one_le_exp_iff.mpr (by linarith only [hx]))
  have hstep := (rightLogExcessWindow_sub_bounds (T / 2) T v w hle).2.trans
    (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hle))
  have hg : (w - v) * Real.log T ≤ m := by
    linarith only [he, mul_nonneg (sub_nonneg.mpr hv.1) hl.le]
  linarith only [hright, hstep, mul_le_mul_of_nonneg_right hg (mul_pos hK ht0).le,
    mul_le_mul_of_nonneg_left hp (mul_pos hm0 hK).le]

/-- Uniform geometric summation for all earlier dyadic heights above
a fixed head. The strip constraint is inherited at each preceding step. -/
theorem MovingSlopeTwoExcess.cumulative {B : ℝ} (hd : MovingSlopeTwoExcess B)
    (hB : 0 < B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ v ∈ Icc (1 / 2 : ℝ) (3 / 4),
      (v - 1 / 2) * Real.log T ≤ B * Real.log (Real.log T) →
      rightLogExcessWindow 0 T v ≤ K * T ^ (2 * (1 - v)) := by
  obtain ⟨D,hD,hclean⟩ := hd.clean hB
  obtain ⟨H,hH⟩ := eventually_atTop.1
    (hclean.and ((eventually_gt_atTop (1 : ℝ)).and
      ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1)))
  have hH1 := (hH H le_rfl).2.1
  let r := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := by
    apply lt_of_lt_of_eq _ (Real.rpow_zero (2 : ℝ))
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let A := rightLogExcessWindow 0 (2 * H) (1 / 2)
  have hA : 0 ≤ A := rightLogExcessWindow_nonneg _ _ _
  let K := (A + D) / (1 - r)
  have hden := sub_pos.mpr hr1
  have hK : 0 ≤ K := by unfold K; positivity
  have he : K * (1 - r) = A + D := div_mul_cancel₀ _ hden.ne'
  have hAK : A ≤ K := by linarith only [he, mul_nonneg hK hr.le, hD]
  have hc : K * r + D ≤ K := by linarith only [he, hA]
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop H] with T hT
  intro v hv hcap
  let p := 2 * (1 - v)
  have hp : 1 / 2 ≤ p := by unfold p; linarith only [hv.2]
  have hscale : (2 : ℝ) ^ (-p) ≤ r :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hp)
  have aux (n : ℕ) : ∀ U : ℝ, H ≤ U → U ≤ 2 ^ n * (2 * H) → U ≤ T →
      rightLogExcessWindow 0 U v ≤ K * U ^ p := by
    have hbase (U : ℝ) (hu : H ≤ U) (hu' : U ≤ 2 * H) :
        rightLogExcessWindow 0 U v ≤ K * U ^ p :=
      (moving_excess_height hu' v).trans ((moving_excess_antitone _ _ hv.1).trans
        (hAK.trans (le_mul_of_one_le_right hK
          (Real.one_le_rpow (hH1.le.trans hu) (by linarith only [hp])))))
    induction n with
    | zero =>
      intro U hu hn _
      simp only [pow_zero, one_mul] at hn
      exact hbase U hu hn
    | succ n ih =>
      intro U hu hn hut
      by_cases hs : U ≤ 2 * H
      · exact hbase U hu hs
      have hu1 := hH1.trans_le hu
      have hu0 := zero_lt_one.trans hu1
      rw [pow_succ] at hn
      have hhalf : U / 2 ≤ U := by linarith only [hu0]
      have hh := ih (U / 2) (by linarith only [hs])
        (by linarith only [hn]) (hhalf.trans hut)
      have hfrac : (U / 2) ^ p = U ^ p * (2 : ℝ) ^ (-p) := by
        rw [Real.div_rpow hu0.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
      rw [hfrac] at hh
      have hbudget := moving_budget_earlier hB.le (hH U hu).2.2 hu1 hut hcap
      have hd' : rightLogExcessWindow (U / 2) U v ≤ D * U ^ p :=
        (hH U hu).1 v hv hbudget
      have hpow : 0 ≤ U ^ p := by positivity
      rw [rightLogExcessWindow_split_height hhalf v]
      linarith only [hh, hd', mul_le_mul_of_nonneg_right hc hpow,
        mul_le_mul_of_nonneg_left hscale (mul_nonneg hK hpow)]
  have hH0 := zero_lt_one.trans hH1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / (2 * H)) (by norm_num : (1 : ℝ) < 2)
  exact aux n T hT ((div_lt_iff₀ (by positivity : 0 < 2 * H)).mp hn).le le_rfl

/-- At T = 2^j, test only integer displacements from 1 through
floor(B log log T). All losses at the caps have been removed. -/
def MovingExcessGrid (B : ℝ) : Prop :=
  ∃ D H : ℝ, 0 ≤ D ∧ ∀ T : ℝ, H ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      rightLogExcessWindow 0 T (1 / 2 + k / Real.log T) ≤
        D * T * Real.exp (-2 * (k : ℝ))

theorem moving_excess_iff_grid {B : ℝ} (hB : 0 < B) :
    MovingSlopeTwoExcess B ↔ MovingExcessGrid B := by
  constructor
  · intro hd
    obtain ⟨D,hD,h⟩ := hd.cumulative hB
    obtain ⟨H,hH⟩ := eventually_atTop.1 (h.and ((eventually_gt_atTop (1 : ℝ)).and
      ((moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))))
    refine ⟨D,H,hD,?_⟩
    intro T ht _ k _ hk
    obtain ⟨hbound,ht1,hcap⟩ := hH T ht
    have hL := Real.log_pos ht1
    rw [← mul_div_assoc] at hcap
    have hh := (div_le_div_of_nonneg_right hk hL.le).trans hcap
    have he : (1 / 2 + (k : ℝ) / Real.log T - 1 / 2) * Real.log T = k := by
      field_simp
      <;> ring
    have hv : 1 / 2 + (k : ℝ) / Real.log T ∈ Icc (1 / 2 : ℝ) (3 / 4) :=
      ⟨le_add_of_nonneg_right (by positivity), by linarith only [hh]⟩
    apply (hbound _ hv (he.le.trans hk)).trans_eq
    rw [moving_power_eq (zero_lt_one.trans ht1), he, mul_assoc]
  · rintro ⟨D,H,hD,h⟩
    refine ⟨1, 2 * D * Real.exp 2, 0, max H 2, by positivity, le_rfl,
      lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _), ?_⟩
    intro T ht v hv hvB
    have ht2 := (le_max_right H 2).trans ht
    have ht1 : 1 < T := by linarith
    have ht0 := zero_lt_one.trans ht1
    have hl := Real.log_pos ht1
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ht1.le (by norm_num : (1 : ℝ) < 2)
    let U := (2 : ℝ) ^ (j + 1)
    have htu : T ≤ U := hj'.le
    have hu : U ≤ 2 * T := by unfold U; rw [pow_succ']; linarith only [hj]
    have hlog := Real.log_le_log ht0 htu
    let x := (v - 1 / 2) * Real.log T
    have hx : 1 ≤ x := (div_le_iff₀ hl).mp (by linarith only [hv.1])
    let k := ⌊x⌋₊
    have hk : 1 ≤ k := by
      apply Nat.le_floor
      simpa only [Nat.cast_one] using hx
    have hkx : (k : ℝ) ≤ x := Nat.floor_le (by linarith only [hx])
    have hkU := hkx.trans (hvB.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log hl hlog) hB.le))
    have hgrid := h U (((le_max_left H 2).trans ht).trans htu) ⟨j+1,rfl⟩ k hk hkU
    have hab : 1 / 2 + (k : ℝ) / Real.log U ≤ v := by
      have hpos : 0 ≤ v - 1 / 2 := by linarith only [hv.1, one_div_pos.mpr hl]
      have hkv := (div_le_iff₀ (hl.trans_le hlog)).mpr
        (hkx.trans (mul_le_mul_of_nonneg_left hlog hpos))
      linarith only [hkv]
    have hw : rightLogExcessWindow (T / 2) T v ≤ rightLogExcessWindow 0 T v := by
      rw [rightLogExcessWindow_split_height (by linarith : T / 2 ≤ T)]
      exact le_add_of_nonneg_left (rightLogExcessWindow_nonneg _ _ _)
    apply (hw.trans ((moving_excess_height htu v).trans
      ((moving_excess_antitone 0 U hab).trans hgrid))).trans
    have hexp : Real.exp (-2 * (k : ℝ)) ≤
        Real.exp 2 * Real.exp (-(2 * Real.log T) * (v - 1 / 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hf : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
      unfold x at hf
      linarith only [hf]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hu hD) hexp
      (Real.exp_pos _).le (by positivity)).trans_eq
    ring

#print axioms moving_excess_iff_grid

end RiemannResearch.Analysis.ActualZeroOrdinate
