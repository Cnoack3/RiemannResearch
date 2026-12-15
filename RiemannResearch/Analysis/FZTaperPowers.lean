import RiemannResearch.Analysis.FZShiftPeriodization
import Mathlib.Tactic

/-!
# Explicit integer taper lengths

Geometric shells with no initial segment discarded at a power of T
allow 6/κ below 1/2. All consequences of the two period inputs refer
to real height, both signs of the scale and sharp arcs.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate


def taperScale (n : ℕ) := 5 / 6 * shellRadius n

def taperPower (p : ℝ) (n : ℕ) := ⌊taperScale n ^ p⌋₊

theorem taper_scale_large : Tendsto taperScale atTop atTop := by
  have hs : Tendsto shellRadius atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)
  apply tendsto_atTop.2
  intro b
  filter_upwards [hs.eventually (eventually_ge_atTop (6 / 5 * b))] with n hn
  unfold taperScale
  linarith

theorem taper_power_lower {p t : ℝ} (ht : 0 < t) (hp : t < p) :
    ∀ᶠ n in atTop, taperScale n ^ t ≤ (taperPower p n : ℝ) := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp taper_scale_large
  filter_upwards [h.eventually (eventually_ge_atTop 2),
    taper_scale_large.eventually (eventually_gt_atTop 1)] with n hn h1
  have h0 : 0 < taperScale n := by linarith
  change 2 ≤ taperScale n ^ (p - t) at hn
  rw [Real.rpow_sub h0, le_div_iff₀ (by positivity)] at hn
  unfold taperPower
  linarith [Real.one_le_rpow h1.le ht.le, Nat.lt_floor_add_one (taperScale n ^ p)]

theorem taper_lengths {θ p q : ℝ} (ht : 0 < θ) (hp : θ < p) (hq : p < q) (hq1 : q < 1) :
    ∃ D : ℝ, ∀ᶠ n in atTop,
      1 < taperPower p n ∧ taperPower p n < taperPower q n ∧
      (taperPower q n : ℝ) ≤ shellRadius n ∧ shellRadius n ^ θ ≤ 2 * taperPower p n ∧
      Real.log (taperPower q n) ≤ D * (Real.log (taperPower q n) - Real.log (taperPower p n)) := by
  let t := (p + q) / 2
  have htp : p < t := by unfold t; linarith
  have htq : t < q := by unfold t; linarith
  have ht0 : 0 < t := by linarith
  refine ⟨q / (t - p), ?_⟩
  filter_upwards [taper_scale_large.eventually (eventually_gt_atTop 1),
    taper_power_lower ht hp, taper_power_lower ht0 htq] with n h1 hX hY
  let S := taperScale n
  have hs : 1 < S := h1
  have hs0 : 0 < S := by linarith
  have hx : (taperPower p n : ℝ) ≤ S ^ p := Nat.floor_le (by positivity)
  have hy : (taperPower q n : ℝ) ≤ S ^ q := Nat.floor_le (by positivity)
  have hx1 : 1 < (taperPower p n : ℝ) := (Real.one_lt_rpow hs ht).trans_le hX
  have hxy := hx.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hs htp).trans_le hY)
  have he : shellRadius n = 6 / 5 * S := by unfold S taperScale; ring
  refine ⟨by exact_mod_cast hx1, by exact_mod_cast hxy, ?_, ?_, ?_⟩
  · refine (hy.trans (Real.rpow_le_rpow_of_exponent_le hs.le hq1.le)).trans ?_
    rw [Real.rpow_one, he]
    linarith
  · rw [he, Real.mul_rpow (by norm_num) hs0.le]
    have hle : (6 / 5 : ℝ) ^ θ ≤ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6 / 5)
        (show θ ≤ 1 by linarith)).trans ?_
      rw [Real.rpow_one]
      norm_num
    exact mul_le_mul hle hX (by positivity) (by norm_num)
  have hlX := Real.log_le_log (by linarith : 0 < (taperPower p n : ℝ)) hx
  have hlY := Real.log_le_log (by linarith : 0 < (taperPower q n : ℝ)) hy
  have hlY' := Real.log_le_log (by positivity : 0 < S ^ t) hY
  rw [Real.log_rpow hs0] at hlX hlY hlY'
  refine hlY.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr htp)]
  linarith only [mul_le_mul_of_nonneg_left hlX (show 0 ≤ q by linarith),
    mul_le_mul_of_nonneg_left hlY' (show 0 ≤ q by linarith)]

theorem flat_of_periods {α U θ p q : ℝ} (ha : 0 < α)
    (ht : 0 < θ) (hp : θ < p) (hq : p < q) (hq1 : q < 1)
    (hX : PeriodInputs α U (taperPower p)) (hY : PeriodInputs α U (taperPower q)) :
    FlatSamples α θ U := by
  obtain ⟨D, hD⟩ := taper_lengths ht hp hq hq1
  exact flat_of_taper (taper_of_certificates (certificate_of_period ha hX)
    (certificate_of_period ha hY) hD)

/-- Arbitrary κ > 12 with two ordinary tapers below exponent 1/2. -/
theorem verticalMoment_of_periods {α κ H p q : ℝ} (ha : 0 < α) (hk : 12 < κ)
    (hp : 6 / κ < p) (hq : p < q) (hq1 : q < 1 / 2)
    (hX : PeriodInputs α (H + 1 / α) (taperPower p))
    (hY : PeriodInputs α (H + 1 / α) (taperPower q)) :
    VerticalMoment α κ 8 H := by
  have hk0 : 0 < κ := by linarith
  exact verticalMoment_of_flat ha (by linarith)
    (flat_of_periods ha (by positivity) hp hq (by linarith) hX hY)

end RiemannResearch.Analysis.FZInterval
