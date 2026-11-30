/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # Absolute Fourier tails and capped second moments

Source: user-provided cutoff argument. Integrating a continuous triangular
kernel gives a finite-sum form of partial summation with arbitrary real weights.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace RiemannResearch.Fourier

/-- Absolute coefficient mass strictly above a real threshold. -/
def modeTail {ι : Type*} (a : ι → ℂ) (w : ι → ℝ) (x : ℝ) : ℝ :=
  ∑' i, if x < w i then ‖a i‖ else 0

theorem modeTail_summable {ι : Type*} {a : ι → ℂ}
    (ha : Summable (fun i => ‖a i‖)) (w : ι → ℝ) (x : ℝ) :
    Summable (fun i => if x < w i then ‖a i‖ else 0) := by
  apply ha.of_norm_bounded
  intro i
  split_ifs <;> simp

theorem modeTail_nonneg {ι : Type*} (a : ι → ℂ) (w : ι → ℝ) (x : ℝ) :
    0 ≤ modeTail a w x := by
  apply tsum_nonneg
  intro i
  split_ifs <;> positivity

theorem modeTail_mono_weight {ι : Type*} {a : ι → ℂ}
    (ha : Summable (fun i => ‖a i‖)) {u w : ι → ℝ} (h : ∀ i, u i ≤ w i) (x : ℝ) :
    modeTail a u x ≤ modeTail a w x := by
  apply (modeTail_summable ha u x).tsum_le_tsum _ (modeTail_summable ha w x)
  intro i
  by_cases hu : x < u i
  · simp [hu, hu.trans_le (h i)]
  · simp only [if_neg hu]; split_ifs <;> positivity

private def tent (w t : ℝ) := max 0 (min t (w-t))

private theorem tent_continuous (w : ℝ) : Continuous (tent w) := by
  unfold tent; fun_prop

private theorem cap_le_tent {r J w : ℝ} (hr : 0 ≤ r) (hrJ : r ≤ J) (hw : 0 ≤ w) :
    (min w J)^2 ≤ 16*r^2 + 16 * ∫ t in r..J, tent w t := by
  let x := min w J
  have hx : 0 ≤ x := le_min hw (hr.trans hrJ)
  have hxw : x ≤ w := min_le_left _ _
  have hxJ : x ≤ J := min_le_right _ _
  have hn : 0 ≤ ∫ t in r..J, tent w t :=
    intervalIntegral.integral_nonneg hrJ (fun t _ => le_max_left _ _)
  change x^2 ≤ _
  by_cases h : x ≤ 4*r
  · nlinarith only [sq_nonneg r, hn, mul_self_le_mul_self hx h]
  · have hab : x/4 ≤ x/2 := by linarith
    have hb : (∫ _ in x/4..x/2, x/4) ≤ ∫ t in x/4..x/2, tent w t := by
      apply intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _)
        ((tent_continuous w).intervalIntegrable _ _)
      intro t ht
      apply le_trans _ (le_max_right _ _)
      exact le_min ht.1 (by linarith [ht.2])
    have hc : (∫ t in x/4..x/2, tent w t) ≤ ∫ t in r..J, tent w t :=
      intervalIntegral.integral_mono_interval (by linarith) hab (by linarith)
        (Eventually.of_forall (fun t => le_max_left _ _)) ((tent_continuous w).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hb
    nlinarith only [hb.trans hc, sq_nonneg r]

theorem capped_second_summable {ι : Type*} {a : ι → ℂ}
    (ha : Summable (fun i => ‖a i‖)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {J : ℝ} (hJ : 0 ≤ J) :
    Summable (fun i => ‖a i‖ * (min (w i) J)^2) := by
  apply (ha.mul_right (J^2)).of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_min (hw i) hJ) (min_le_right _ _) 2) (norm_nonneg _)

/-- Finite partial summation. Only the weak first moment on the interval
between the lower and upper cutoffs enters the second term. -/
theorem capped_second_le {ι : Type*} (a : ι → ℂ) (w : ι → ℝ)
    (ha : Summable (fun i => ‖a i‖)) (hw : ∀ i, 0 ≤ w i)
    {r J A : ℝ} (hr : 0 ≤ r) (hrJ : r ≤ J) (hA : 0 ≤ A)
    (ht : ∀ t ∈ Icc r J, t * modeTail a w t ≤ A) :
    ∑' i, ‖a i‖ * (min (w i) J)^2 ≤
      16*r^2 * (∑' i, ‖a i‖) + 16*J*A := by
  classical
  apply le_of_tendsto (capped_second_summable ha hw (hr.trans hrJ)).hasSum
  apply Eventually.of_forall
  intro s
  have hc (i : ι) : Continuous (fun t => ‖a i‖ * tent (w i) t) :=
    continuous_const.mul (tent_continuous _)
  have hi : (∫ t in r..J, ∑ i ∈ s, ‖a i‖ * tent (w i) t) ≤ (J-r)*A := by
    have he : (J-r)*A = ∫ _ in r..J, A := by rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [he]
    apply intervalIntegral.integral_mono_on hrJ ((continuous_finsetSum s (fun i _ => hc i)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro t htr
    have ht0 := hr.trans htr.1
    calc
      _ ≤ ∑ i ∈ s, t * (if t < w i then ‖a i‖ else 0) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hiw : t < w i
        · rw [if_pos hiw, mul_comm t]
          exact mul_le_mul_of_nonneg_left (max_le ht0 (min_le_left _ _)) (norm_nonneg _)
        · simp [if_neg hiw, tent, max_eq_left (show min t (w i-t) ≤ 0 from
            (min_le_right _ _).trans (sub_nonpos.mpr (le_of_not_gt hiw)))]
      _ = t * ∑ i ∈ s, (if t < w i then ‖a i‖ else 0) := (Finset.mul_sum ..).symm
      _ ≤ t * modeTail a w t := mul_le_mul_of_nonneg_left
        ((modeTail_summable ha w t).sum_le_tsum s (by intro i _; split_ifs <;> positivity)) ht0
      _ ≤ A := ht _ htr
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable _ _)] at hi
  calc
    _ ≤ ∑ i ∈ s, (16*r^2 * ‖a i‖ + 16 * ∫ t in r..J, ‖a i‖ * tent (w i) t) := by
      apply Finset.sum_le_sum
      intro i _
      rw [intervalIntegral.integral_const_mul]
      nlinarith only [mul_le_mul_of_nonneg_left (cap_le_tent hr hrJ (hw i)) (norm_nonneg (a i))]
    _ ≤ 16*r^2 * (∑' i, ‖a i‖) + 16*J*A := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hmass := ha.sum_le_tsum s (fun i _ => norm_nonneg _)
      nlinarith only [mul_le_mul_of_nonneg_left hmass (show 0 ≤ 16*r^2 by positivity),
        hi, mul_nonneg hr hA]


/-- At the FMZ crossover, the logarithmic weak tail controls the complete
capped second moment, including the high modes. The factor 16 matches the
signed-frequency band of the rational Landau estimate. -/
theorem capped_second_log_tail_tendsto {ι : Type*} (a : ι → ℂ) (w : ι → ℝ)
    (ha : Summable (fun i => ‖a i‖)) (hw : ∀ i, 0 ≤ w i)
    (ht : Tendsto (fun x : ℝ => x * Real.log (2*x) * modeTail a w x) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => (Real.log L)^2/L *
      ∑' i, ‖a i‖ * (min (w i) (L/(16*Real.log L)))^2) atTop (𝓝 0) := by
  let M := ∑' i, ‖a i‖
  have hM : 0 ≤ M := tsum_nonneg fun i => norm_nonneg _
  have hlow := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero).mul_const (16*M)
  have hcut := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 3/4)).tendsto_div_nhds_zero
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually_lt_const (show 0 < ε/8 by linarith))
  have hr := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually_ge_atTop R
  simp only [zero_mul] at hlow
  filter_upwards [eventually_gt_atTop (1:ℝ), hr, hlow.eventually_lt_const (show 0 < ε/2 by linarith),
    hcut.eventually_lt_const (by norm_num : (0:ℝ) < 1/16)] with L hL hr hsmall hband
  have hp : 0 < L := by linarith
  have hl := Real.log_pos hL
  let r := L ^ (1/4 : ℝ)
  let J := L/(16*Real.log L)
  have hp4 : 0 < r := Real.rpow_pos_of_pos hp _
  have hprod : r * L^(3/4 : ℝ) = L := by
    rw [← Real.rpow_add hp]; norm_num
  have hJ : r ≤ J := by
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hp _), Real.rpow_one] at hband
    apply (le_div_iff₀ (by positivity : 0 < 16 * Real.log L)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hband.le hp4.le,hprod]
  have ht' (t : ℝ) (htr : t ∈ Icc r J) : t * modeTail a w t ≤ ε/(2*Real.log L) := by
    have hrt : R ≤ t := hr.trans htr.1
    have ht0 := hp4.trans_le htr.1
    have hh := hR t hrt
    have hlog : Real.log L / 4 ≤ Real.log (2*t) := by
      have v := Real.log_le_log hp4 (show r ≤ 2*t by linarith [htr.1])
      dsimp [r] at v
      rw [Real.log_rpow hp] at v
      linarith
    have hmass := mul_nonneg ht0.le (modeTail_nonneg a w t)
    apply (le_div_iff₀ (by positivity : 0 < 2*Real.log L)).mpr
    nlinarith only [hh, mul_le_mul_of_nonneg_right hlog hmass]
  have hc := capped_second_le a w ha hw hp4.le hJ (div_nonneg hε.le (by positivity)) ht'
  have hr2 : r^2 = L ^ (1/2:ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  have hs : (Real.log L)^2/L * (16*r^2*M) < ε/2 := by
    change (Real.log L)^(2:ℝ) / L^(1/2:ℝ) * (16*M) < ε/2 at hsmall
    rw [Real.rpow_two, ← Real.sqrt_eq_rpow] at hsmall
    rw [hr2, ← Real.sqrt_eq_rpow]
    calc
      _ = (Real.log L)^2 / (Real.sqrt L)^2 * (16 * Real.sqrt L * M) := by
        rw [Real.sq_sqrt hp.le]
      _ = (Real.log L)^2 / Real.sqrt L * (16*M) := by
        field_simp [(Real.sqrt_pos.mpr hp).ne'] <;> ring
      _ < ε/2 := hsmall
  have he : (Real.log L)^2/L * (16*J*(ε/(2*Real.log L))) = ε/2 := by
    dsimp [J]; field_simp <;> ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hp.le)
    (tsum_nonneg fun i => mul_nonneg (norm_nonneg _) (sq_nonneg _)))]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (div_nonneg (sq_nonneg _) hp.le)
    _ < ε := by rw [mul_add, he]; linarith only [hs]

end RiemannResearch.Fourier
