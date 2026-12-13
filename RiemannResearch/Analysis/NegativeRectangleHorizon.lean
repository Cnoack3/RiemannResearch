import RiemannResearch.Analysis.ActualInghamLittlewoodDensity
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ActualZeroInghamHorizontalEnergy
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.FiniteMarkedPrimePrefix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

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

/-- Enough room for a power of T many exceptional frequencies, for every
exponent strictly below the Ingham saving at the chosen displacement. -/
theorem eventually_strictTail_power_saving {δ κ : ℝ} (hδ : 0 < δ) (hk : 0 ≤ κ)
    (hgap : 3 * κ / (4 + 2 * κ) < δ) :
    ∀ᶠ T : ℝ in atTop,
      8 * strictTail T δ * (1 + 2 * Real.exp (κ * Real.log T)) ≤
        T * Real.exp (-Real.sqrt (Real.log T)) := by
  by_cases hlarge : 1 / 2 < δ
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    have hz : strictTail T δ = 0 := by
      rw [strictTail_eq_realSum, realSum]
      apply Finset.sum_eq_zero
      intro ρ hρ
      have hd := displacement_lt_half hρ
      rw [if_neg (by linarith only [hd,hlarge] : ¬ δ < |ρ.re - 1 / 2|), mul_zero]
    rw [hz,mul_zero,zero_mul]
    positivity
  let σ := (1:ℝ) / 2 + δ
  let q := 3 * (1 - σ) / (2 - σ)
  have hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    ⟨by dsimp [σ]; linarith, by dsimp [σ]; linarith⟩
  have hq : q < 1 - κ := by
    apply (div_lt_iff₀ (by linarith only [hσ.2] : 0 < 2 - σ)).mpr
    have h := (div_lt_iff₀ (by positivity : 0 < 4 + 2 * κ)).mp hgap
    dsimp only [σ]
    linarith only [h]
  obtain ⟨D,hD,hd⟩ := exists_ingham_littlewood_density_all_heights
  let C := 2 * D
  have hC : 0 < C := by unfold C; positivity
  have hbound (T : ℝ) (hT : max 2 (Real.exp 1) ≤ T) :
      strictTail T δ ≤ C * T * (Real.log T)^3 * Real.exp (-((1-q) * Real.log T)) := by
    have hT₂ := (le_max_left (2 : ℝ) (Real.exp 1)).trans hT
    have hT₀ : 0 < T := by linarith
    have hL : 1 ≤ Real.log T := by
      simpa only [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hT)
    have hraw := hd T hT₂ σ hσ
    change rightInclusiveCount T σ ≤
      D * min (T * Real.log T) (T ^ q * (Real.log T) ^ (2 + q)) at hraw
    have hlog : (Real.log T) ^ (2+q) ≤ (Real.log T) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hL
      norm_num
      linarith only [hq,hk]
    have htq : T ^ q = T * Real.exp (-((1-q) * Real.log T)) := by
      rw [Real.rpow_def_of_pos hT₀,
        show Real.log T * q = Real.log T + -((1-q) * Real.log T) by ring,
        Real.exp_add,Real.exp_log hT₀]
    calc
      _ ≤ 2 * rightInclusiveCount T σ := strictTail_le_twice_inclusive T δ hδ.le
      _ ≤ 2 * (D * (T ^ q * (Real.log T) ^ (2+q))) :=
        mul_le_mul_of_nonneg_left
          (hraw.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le)) (by norm_num)
      _ ≤ 2 * (D * (T ^ q * (Real.log T) ^ (3:ℕ))) := by
        have := Real.rpow_pos_of_pos hT₀ q
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog this.le) hD.le) (by norm_num)
      _ = _ := by rw [htq]; unfold C; ring
  let a := (1 - q - κ) / 2
  have ha : 0 < a := by unfold a; linarith only [hq]
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 : ℝ) a ha).comp
    Real.tendsto_log_atTop).const_mul (24*C)
  simp only [Function.comp_apply, mul_zero] at hlim
  filter_upwards [eventually_ge_atTop (max 2 (Real.exp 1)),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 / a^2),
    hlim.eventually_lt_const zero_lt_one] with T hT hL hsmall
  have hp : 0 < T := by linarith [le_max_left (2 : ℝ) (Real.exp 1)]
  have hx : 0 ≤ Real.log T := le_trans (by positivity) hL
  have hs : Real.sqrt (Real.log T) ≤ a * Real.log T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h := (div_le_iff₀ (by positivity : 0 < a^2)).mp hL
    nlinarith only [mul_le_mul_of_nonneg_right h hx]
  change 24*C * ((Real.log T) ^ (3:ℝ) * Real.exp (-a * Real.log T)) < 1 at hsmall
  rw [show (Real.log T) ^ (3:ℝ) = (Real.log T) ^ (3:ℕ) by norm_cast] at hsmall
  have he := Real.one_le_exp_iff.mpr (mul_nonneg hk hx)
  calc
    _ ≤ 8 * (C * T * (Real.log T)^3 * Real.exp (-((1-q) * Real.log T))) *
          (3 * Real.exp (κ * Real.log T)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hbound T hT) (by norm_num))
        (by linarith only [he]) (by positivity) (by positivity)
    _ = T * (24*C * ((Real.log T)^3 * Real.exp (-a * Real.log T))) *
        Real.exp (-(a * Real.log T)) := by
      have hid : Real.exp (-((1-q) * Real.log T)) * Real.exp (κ * Real.log T) =
          Real.exp (-a * Real.log T) * Real.exp (-(a * Real.log T)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        unfold a
        ring
      linear_combination (24 * C * T * (Real.log T)^3) * hid
    _ ≤ T * Real.exp (-(a * Real.log T)) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le hsmall.le) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hs)) hp.le

/-- Even the full two-sided strict tail fits the prescribed number of powers. -/
theorem eventually_strictTail_short_horizon {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, 8 * strictTail T δ ≤ T * Real.exp (-Real.sqrt (Real.log T)) := by
  filter_upwards [eventually_strictTail_power_saving hδ (le_refl 0) (by simpa using hδ),
    eventually_ge_atTop (0 : ℝ)] with T ht hT
  rw [zero_mul,Real.exp_zero] at ht
  linarith only [ht, mul_nonneg hT (Real.exp_pos (-Real.sqrt (Real.log T))).le]

/-- Compare the actual left copies to the two-sided density estimate. -/
theorem left_copies_le_strictTail (T δ : ℝ) :
    (((Finset.univ : Finset (Copies T)).filter
      (fun c => δ < 1 / 2 - c.1.1.re)).card : ℝ) ≤ strictTail T δ := by
  classical
  let s := (Finset.univ : Finset (Copies T)).filter (fun c => δ < 1 / 2 - c.1.1.re)
  calc
    _ = ∑ _c ∈ s, (1 : ℝ) := by simp [s]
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

/-- The filter is taken on copies, so repeated zeros contribute their full orders. -/
theorem eventually_left_copies_short_horizon {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, 8 *
      ((Finset.univ : Finset (Copies T)).filter (fun c => δ < 1 / 2 - c.1.1.re)).card ≤
        ⌊T * Real.exp (-Real.sqrt (Real.log T))⌋₊ := by
  classical
  filter_upwards [eventually_strictTail_short_horizon hδ] with T h
  let s := (Finset.univ : Finset (Copies T)).filter (fun c => δ < 1 / 2 - c.1.1.re)
  have hs : (s.card : ℝ) ≤ strictTail T δ := left_copies_le_strictTail T δ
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

#print axioms eventually_strictTail_power_saving
#print axioms eventually_left_copies_short_horizon
#print axioms eventually_count_sq_radius_lt_exp

end RiemannResearch.Analysis.ActualZeroOrdinate
