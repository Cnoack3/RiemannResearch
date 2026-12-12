import RiemannResearch.Analysis.ActualZeroInghamHorizontalEnergy
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.FiniteMarkedPrimePrefix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sublinear horizon for the negative-frequency rectangle

The Ingham estimate for the actual strict tail absorbs both the logarithmic
loss and the factor exp(√log T) at every fixed positive displacement. The
horizon itself does not depend on that displacement. Counts always include
analytic multiplicity. For the density profile see Chourasiya and Simonič,
*An explicit form of Ingham's zero density estimate*, Theorem 1,
https://arxiv.org/abs/2507.15184, and `ActualZeroInghamHorizontalEnergy`.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open PrimeCountingWindow

/-- Even the full two-sided strict tail fits the prescribed number of powers. -/
theorem eventually_strictTail_short_horizon {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, 8 * strictTail T δ ≤ T * Real.exp (-Real.sqrt (Real.log T)) := by
  obtain ⟨C,hC,hbound⟩ := exists_strictTail_ingham_exponential
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 : ℝ) δ hδ).comp
    Real.tendsto_log_atTop).const_mul (8*C)
  simp only [Function.comp_apply, mul_zero] at hlim
  filter_upwards [eventually_ge_atTop (max 2 (Real.exp 1)),
    Real.tendsto_log_atTop.eventually_ge_atTop (9 / δ^2),
    hlim.eventually_lt_const zero_lt_one] with T hT hL hsmall
  have hp : 0 < T := by linarith [le_max_left (2 : ℝ) (Real.exp 1)]
  have hx : 0 ≤ Real.log T := le_trans (by positivity) hL
  have hs : Real.sqrt (Real.log T) ≤ (δ / 3) * Real.log T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h := (div_le_iff₀ (by positivity : 0 < δ^2)).mp hL
    nlinarith only [mul_le_mul_of_nonneg_right h hx]
  change 8*C * ((Real.log T) ^ (3:ℝ) * Real.exp (-δ * Real.log T)) < 1 at hsmall
  rw [show (Real.log T) ^ (3:ℝ) = (Real.log T) ^ (3:ℕ) by norm_cast] at hsmall
  calc
    _ ≤ 8 * (C * T * (Real.log T)^3 * Real.exp (-((4 / 3 * Real.log T) * δ))) :=
      mul_le_mul_of_nonneg_left (hbound T hT δ hδ.le) (by norm_num)
    _ = T * (8*C * ((Real.log T)^3 * Real.exp (-δ * Real.log T))) *
        Real.exp (-(δ / 3 * Real.log T)) := by
      rw [show -((4 / 3 * Real.log T) * δ) =
        -δ * Real.log T + -(δ / 3 * Real.log T) by ring, Real.exp_add]
      ring
    _ ≤ T * Real.exp (-(δ / 3 * Real.log T)) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le hsmall.le) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hs)) hp.le

/-- The filter is taken on copies, so repeated zeros contribute their full orders. -/
theorem eventually_left_copies_short_horizon {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, 8 *
      ((Finset.univ : Finset (Copies T)).filter (fun c => δ < 1 / 2 - c.1.1.re)).card ≤
        ⌊T * Real.exp (-Real.sqrt (Real.log T))⌋₊ := by
  classical
  filter_upwards [eventually_strictTail_short_horizon hδ] with T h
  let s := (Finset.univ : Finset (Copies T)).filter (fun c => δ < 1 / 2 - c.1.1.re)
  have hs : (s.card : ℝ) ≤ strictTail T δ := by
    calc
      _ = ∑ _c ∈ s, (1 : ℝ) := by simp
      _ ≤ _ := by
        unfold s strictTail FiniteStrictTail.tail copyDisplacement
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : δ < 1 / 2 - c.1.1.re
        · have ha : δ < |c.1.1.re - 1 / 2| := by
            linarith only [hc, neg_le_abs (c.1.1.re - 1 / 2)]
          rw [if_pos hc, if_pos ha]
        · rw [if_neg hc]
          split_ifs <;> norm_num
  apply Nat.le_floor
  change ((8 * s.card : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 8)).trans h

/-- The uncorrected count and the omitted right edge fit a quadratic allowance. -/
theorem eventually_count_radius_le_sq :
    ∀ᶠ T : ℝ in atTop, (Ncount 0 T : ℝ) + markedPrefixRadius 2 ≤ T^2 := by
  obtain ⟨C, hC, hbound⟩ := exists_count_le_height_log
  let R := markedPrefixRadius 2
  have hR : 0 ≤ R := markedPrefixRadius_nonneg (q := 2) le_rfl
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    Real.tendsto_log_atTop).const_mul (C + R)
  simp only [Function.comp_apply, mul_zero, pow_one] at hlim
  filter_upwards [eventually_ge_atTop (9:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hlim.eventually_lt_const zero_lt_one] with T hT hL hsmall
  have hp : 0 < T := by linarith
  change (C + R) * (Real.log T * Real.exp (-(Real.log T))) < 1 at hsmall
  rw [Real.exp_neg, Real.exp_log hp, ← mul_assoc, ← div_eq_mul_inv,
    div_lt_iff₀ hp, one_mul] at hsmall
  have hr := le_mul_of_one_le_right hR (one_le_mul_of_one_le_of_one_le
    (by linarith : 1 ≤ T) hL)
  change (Ncount 0 T : ℝ) + R ≤ T^2
  linarith only [hbound T hT, hr, mul_lt_mul_of_pos_right hsmall hp]

/-- At frequency (log T)² any fixed positive gap in the exponent
eventually dominates the entire quadratic allowance and all copies. -/
theorem eventually_count_sq_radius_lt_exp {d : ℝ} (hd : 0 < d) :
    ∀ᶠ T : ℝ in atTop, (Ncount 0 T : ℝ) + T^2 + markedPrefixRadius 2 <
      Real.exp (d * (Real.log T)^2) / 16 := by
  filter_upwards [eventually_count_radius_le_sq, eventually_gt_atTop (32:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (3 / d)] with T hN hT hL
  have hp : 0 < T := by linarith
  have hx : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hpow : T^3 ≤ Real.exp (d * (Real.log T)^2) := by
    have h : 3 * Real.log T ≤ d * (Real.log T)^2 := by
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hL) hx]
    calc
      _ = Real.exp ((3:ℕ) * Real.log T) := by rw [Real.exp_nat_mul, Real.exp_log hp]
      _ ≤ _ := Real.exp_le_exp.mpr (by simpa only [Nat.cast_ofNat] using h)
  linarith only [hN, hpow, mul_lt_mul_of_pos_right hT (sq_pos_of_pos hp)]


/-- Summing the full count and a copy of the right-edge error for every tested
power still costs o(T²). The only counting input here is the total upper bound. -/
theorem short_horizon_count_radius_div_sq_tendsto_zero :
    Tendsto (fun T : ℝ => (⌊T * Real.exp (-Real.sqrt (Real.log T))⌋₊ : ℝ) *
      ((Ncount 0 T : ℝ) + markedPrefixRadius 2) / T^2) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := exists_count_le_height_log
  have hR : 0 ≤ markedPrefixRadius 2 := markedPrefixRadius_nonneg (q := 2) le_rfl
  have hs : Tendsto (fun T : ℝ => Real.sqrt (Real.log T)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (b^2)] with T hT
    exact Real.le_sqrt_of_sq_le hT
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hs).const_mul
    (C + markedPrefixRadius 2)
  simp only [Function.comp_def, mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (9 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT hL
  have hp : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T := zero_le_one.trans hL
  have hr := le_mul_of_one_le_right hR (one_le_mul_of_one_le_of_one_le
    (by linarith : 1 ≤ T) hL)
  have hn : (Ncount 0 T : ℝ) + markedPrefixRadius 2 ≤
      (C + markedPrefixRadius 2) * T * Real.log T := by
    linarith only [hbound T hT, hr]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sq_sqrt hlog,
    div_le_iff₀ (sq_pos_of_pos hp)]
  calc
    _ ≤ (T * Real.exp (-Real.sqrt (Real.log T))) *
        ((C + markedPrefixRadius 2) * T * Real.log T) :=
      mul_le_mul (Nat.floor_le (by positivity)) hn (by positivity) (by positivity)
    _ = _ := by ring

theorem eventually_short_horizon_count_radius_le_sq :
    ∀ᶠ T : ℝ in atTop, (⌊T * Real.exp (-Real.sqrt (Real.log T))⌋₊ : ℝ) *
      ((Ncount 0 T : ℝ) + markedPrefixRadius 2) ≤ T^2 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    short_horizon_count_radius_div_sq_tendsto_zero.eventually_lt_const zero_lt_one] with T hT h
  exact ((div_lt_one (sq_pos_of_pos hT)).mp h).le

#print axioms short_horizon_count_radius_div_sq_tendsto_zero

#print axioms eventually_left_copies_short_horizon
#print axioms eventually_count_sq_radius_lt_exp

end RiemannResearch.Analysis.ActualZeroOrdinate
