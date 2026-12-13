import RiemannResearch.Analysis.ShortPowerRectangle
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.NegativeRectangleHorizon
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.BandContour
import RiemannResearch.Analysis.FiniteMarkedPrimePrefix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An unconditional upper bound on the capped part of the short list

Cap the radial factor of each individual occurrence before summing and
before taking the positive part. The full signed overflow is retained.
The two positive-part masses differ by o(T²), unconditionally.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryPrimeTrace

def shortCap (T : ℝ) : ℝ := Real.exp (Real.sqrt (Real.log T)) / (Real.log T)^2

def shortBand (T : ℝ) (m : ℕ) : ℝ :=
  let u := m * (Real.log T)^2
  ∑ c : Copies T, min (Real.exp (u * (1/2 - c.1.1.re))) (shortCap T) *
    Real.cos (u * c.1.1.im)

def shortOverflow (T : ℝ) (m : ℕ) : ℝ :=
  let u := m * (Real.log T)^2
  ∑ c : Copies T, max (Real.exp (u * (1/2 - c.1.1.re)) - shortCap T) 0 *
    Real.cos (u * c.1.1.im)

def positiveOverflowMass (T : ℝ) : ℝ :=
  ∑ m ∈ shortFrequencies T, max (shortOverflow T m) 0

private theorem split_atom (u H : ℝ) (z : ℂ) :
    min (Real.exp (u * (1/2 - z.re))) H * Real.cos (u * z.im) +
      max (Real.exp (u * (1/2 - z.re)) - H) 0 * Real.cos (u * z.im) =
      (Complex.exp (((-u : ℝ) : ℂ) * (z - 1/2))).re := by
  have split (x : ℝ) : min x H + max (x-H) 0 = x := by
    rcases le_total x H with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
  rw [← add_mul, split, Complex.exp_re]
  have hre : (((-u : ℝ) : ℂ) * (z - 1/2)).re = u * (1/2 - z.re) := by
    simp
    ring
  have him : (((-u : ℝ) : ℂ) * (z - 1/2)).im = -(u * z.im) := by
    simp
  rw [hre,him,Real.cos_neg]

/-- Exact occurrence identity before the upward-edge truncation. -/
theorem shortBand_add_overflow (T : ℝ) (m : ℕ) :
    shortBand T m + shortOverflow T m = (landauSum T (-(m * (Real.log T)^2))).re := by
  simp only [shortBand, shortOverflow, landauSum, sum_eq_copies, Complex.re_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => split_atom _ (shortCap T) c.1.1

/-- The omitted Euler series has its original sign, including at an
upper endpoint which is itself a zero ordinate. -/
theorem powerReading_split {T : ℝ} (hT : 1 ≤ T) (m : ℕ) :
    powerReading T m + (markedPrimeTail 4 1 T (-(m * (Real.log T)^2))).re =
      shortBand T m + shortOverflow T m := by
  let u := (m:ℝ) * (Real.log T)^2
  have hneg : -u ≤ Real.log (2 : ℕ) :=
    (neg_nonpos.mpr (by unfold u; positivity : 0 ≤ u)).trans (Real.log_nonneg (by norm_num))
  have he := markedPrimePrefix_sub_finite (q := 2) (X := 4) le_rfl
    (by norm_num) hneg zero_lt_one bandContour_base T
  rw [markedPrimePrefix_eq_landauSum zero_lt_one bandContour_base,if_neg (not_lt.mpr hT)] at he
  rw [shortBand_add_overflow]
  change _ = (landauSum T (-u)).re
  rw [← he, Complex.sub_re]
  change (finiteMarkedPrimePrefix 4 1 T (-u)).re + _ = _
  ring

theorem abs_shortBand_le (T : ℝ) (m : ℕ) :
    |shortBand T m| ≤ Ncount 0 T * shortCap T := by
  have hp : 0 ≤ shortCap T := by unfold shortCap; positivity
  unfold shortBand
  dsimp only
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← card_copies]
  calc
    _ ≤ ∑ _c : Copies T, shortCap T := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [abs_mul,abs_of_nonneg (le_min (Real.exp_pos _).le hp)]
      exact (mul_le_of_le_one_right (le_min (Real.exp_pos _).le hp)
        (Real.abs_cos_le_one _)).trans (min_le_right _ _)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

private theorem abs_positive_sub_positive_le (x y : ℝ) :
    |max x 0 - max y 0| ≤ |x-y| := by
  have h₁ := le_abs_self (x-y)
  have h₂ := neg_le_abs (x-y)
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_left hx,max_eq_left hy]
  · rw [max_eq_left hx,max_eq_right hy,sub_zero,abs_of_nonneg hx]
    linarith only [h₁,hy]
  · rw [max_eq_right hx,max_eq_left hy,zero_sub,abs_neg,abs_of_nonneg hy]
    linarith only [h₂,hx]
  · rw [max_eq_right hx,max_eq_right hy,sub_self,abs_zero]
    exact abs_nonneg _

/-- Absolute error for the original positive-part sum. All phases are
retained in the overflow before its positive part is taken. -/
theorem positivePowerMass_overflow_error {T : ℝ} (hT : 1 ≤ T) :
    |positivePowerMass T - positiveOverflowMass T| ≤
      (⌊T * Real.exp (-Real.sqrt (Real.log T))⌋₊ : ℝ) *
        (Ncount 0 T * shortCap T + markedPrefixRadius 2) := by
  have he (m : ℕ) : |powerReading T m - shortOverflow T m| ≤
      Ncount 0 T * shortCap T + markedPrefixRadius 2 := by
    let u := (m:ℝ) * (Real.log T)^2
    have ht := short_trace_error T (show 0 ≤ u by unfold u; positivity)
    have hr := (Complex.abs_re_le_norm _).trans ht
    rw [Complex.sub_re] at hr
    change |(landauSum T (-u)).re - powerReading T m| ≤ _ at hr
    have hs : shortBand T m + shortOverflow T m = (landauSum T (-u)).re :=
      shortBand_add_overflow T m
    rw [← hs] at hr
    obtain ⟨h₁,h₂⟩ := abs_le.mp hr
    obtain ⟨h₃,h₄⟩ := abs_le.mp (abs_shortBand_le T m)
    exact abs_le.mpr ⟨by linarith only [h₂,h₃],by linarith only [h₁,h₄]⟩
  rw [positivePowerMass, positiveOverflowMass, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _m ∈ shortFrequencies T, (Ncount 0 T * shortCap T + markedPrefixRadius 2) :=
      Finset.sum_le_sum fun m _ => (abs_positive_sub_positive_le _ _).trans (he m)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,shortFrequencies,Nat.card_Icc,Nat.add_sub_cancel]

/-- Unconditional cost of the cap on the entire list. -/
theorem short_cap_cost :
    Tendsto (fun T : ℝ => (⌊T * Real.exp (-Real.sqrt (Real.log T))⌋₊ : ℝ) *
      (Ncount 0 T * shortCap T + markedPrefixRadius 2) / T^2) atTop (𝓝 0) := by
  obtain ⟨C,hC,hcount⟩ := exists_count_le_height_log
  let R := markedPrefixRadius 2
  have hR : 0 ≤ R := markedPrefixRadius_nonneg (q := 2) le_rfl
  have hc : Tendsto (fun T : ℝ => C / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hr : Tendsto (fun T : ℝ => R / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hh := hc.add hr
  rw [zero_add] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [eventually_ge_atTop (9:ℝ)] with T hT
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have hcap : 0 ≤ shortCap T := by unfold shortCap; positivity
  let x := Real.sqrt (Real.log T)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hL : (⌊T * Real.exp (-x)⌋₊ : ℝ) ≤ T * Real.exp (-x) := Nat.floor_le (by positivity)
  have hL' := hL.trans (mul_le_of_le_one_right ht.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)))
  change ‖(⌊T * Real.exp (-x)⌋₊ : ℝ) * (Ncount 0 T * shortCap T + R) / T^2‖ ≤
    C / Real.log T + R / T
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_add,add_div]
  apply add_le_add
  · calc
      _ ≤ T * Real.exp (-x) * (C * T * Real.log T * shortCap T) / T^2 :=
        div_le_div_of_nonneg_right (mul_le_mul hL
          (mul_le_mul_of_nonneg_right (hcount T hT) hcap) (by positivity) (by positivity))
          (sq_nonneg T)
      _ = _ := by
        change T * Real.exp (-x) * (C * T * Real.log T * (Real.exp x / (Real.log T)^2)) /
          T^2 = _
        rw [Real.exp_neg]
        field_simp
  · calc
      _ ≤ T * R / T^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL' hR) (sq_nonneg T)
      _ = _ := by field_simp

theorem positivePowerMass_sub_overflow_tendsto :
    Tendsto (fun T : ℝ => (positivePowerMass T - positiveOverflowMass T) / T^2)
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ short_cap_cost
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg T)]
  exact div_le_div_of_nonneg_right (positivePowerMass_overflow_error hT) (sq_nonneg T)

/-- The cap eventually includes every unit-modulus factor. -/
theorem eventually_one_le_shortCap :
    ∀ᶠ T : ℝ in atTop, 1 ≤ shortCap T := by
  have hs : Tendsto (fun T : ℝ => Real.sqrt (Real.log T)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (b^2)] with T hT
    exact Real.le_sqrt_of_sq_le hT
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hs
  filter_upwards [eventually_gt_atTop (1:ℝ),ht.eventually_lt_const zero_lt_one] with T hT h
  have hl := Real.log_pos hT
  change Real.sqrt (Real.log T) ^ 4 * Real.exp (-Real.sqrt (Real.log T)) < 1 at h
  rw [show Real.sqrt (Real.log T) ^ 4 = (Real.log T)^2 by
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt hl.le],
    Real.exp_neg, ← div_eq_mul_inv,div_lt_one (Real.exp_pos _)] at h
  rw [shortCap,le_div_iff₀ (by positivity : 0 < (Real.log T)^2),one_mul]
  exact h.le

theorem eventually_overflow_zero_of_RH (hr : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, positiveOverflowMass T = 0 := by
  have hl :=
    (MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH).mpr hr
  filter_upwards [eventually_one_le_shortCap] with T hT
  have hz (m : ℕ) : shortOverflow T m = 0 := by
    unfold shortOverflow
    apply Finset.sum_eq_zero
    intro c _
    rw [hl T _ c.1.2,sub_self,mul_zero,Real.exp_zero,
      max_eq_right (sub_nonpos.mpr hT),zero_mul]
  simp [positiveOverflowMass,hz]

/-- The quadratic normalization tends to zero on RH. -/
theorem positivePowerMass_div_sq_of_RH (h : RiemannHypothesis) :
    Tendsto (fun T : ℝ => positivePowerMass T / T^2) atTop (𝓝 0) := by
  apply positivePowerMass_sub_overflow_tendsto.congr'
  filter_upwards [eventually_overflow_zero_of_RH h] with T hT
  rw [hT,sub_zero]

#print axioms positivePowerMass_div_sq_of_RH

#print axioms powerReading_split
#print axioms positivePowerMass_overflow_error
#print axioms short_cap_cost
#print axioms positivePowerMass_sub_overflow_tendsto

end RiemannResearch.Analysis.PrimeCountingWindow
