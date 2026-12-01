/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualInghamOneLogBand
import RiemannResearch.Analysis.ActualSelbergCurvedFrontier
import RiemannResearch.Analysis.ActualSelbergDensityConventions
import RiemannResearch.Analysis.LogMarginAsymptotics
import Mathlib.Tactic.LinearCombination

/-!
# Comparing the Selberg and Ingham one-log slopes

The fixed-slope input in the Conrey–Baluyot range is Baluyot, *On the Zeros
of Riemann's Zeta-function* (2017), Theorem 1.2.1 and §3.6,
<https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320>.
The comparison, switching polynomial and asymptotic are the user's deduction.
The switch compares the profiles under a common multiplicative constant.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- A fixed uniform Selberg slope and the curved all-height Ingham estimate
give one constant for every height and every positive displacement in the strip. -/
theorem UniformSelbergDensity.joint_ingham_one_log {a : ℝ} (hs : UniformSelbergDensity a)
    (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ T ≥ 2, ∀ d ∈ Ioc (0 : ℝ) (1 / 2),
      rightInclusiveCount T (1 / 2 + d) ≤
        K * T ^ (1 - max a (inghamOneLogSlope (Real.log (Real.log T) / Real.log T) d) * d) *
          Real.log T := by
  obtain ⟨C, H, _, hH, hS⟩ := hs
  obtain ⟨I, hI, hcurve⟩ := exists_ingham_littlewood_density_all_heights
  let K := max C (I * H ^ (a / 2))
  have hIK : I ≤ K := (le_mul_of_one_le_right hI.le
    (Real.one_le_rpow hH.le (by positivity : 0 ≤ a / 2))).trans (le_max_right _ _)
  refine ⟨K, hI.trans_le hIK, ?_⟩
  intro T hT d hd
  let A := inghamOneLogSlope (Real.log (Real.log T) / Real.log T) d
  change rightInclusiveCount T (1 / 2 + d) ≤ K * T ^ (1 - max a A * d) * Real.log T
  have ht : 1 < T := by linarith only [hT]
  have ht₀ := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  have hσ : 1 / 2 + d ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
  have hi := hcurve T hT _ hσ
  rw [mul_assoc]
  by_cases h : a ≤ A
  · rw [max_eq_right h]
    have hprofile := (ingham_profile_le_one_log_iff_slope (a := A) ht hd.1 hd.2).2 le_rfl
    exact hi.trans (mul_le_mul hIK ((min_le_right _ _).trans hprofile)
      (le_min (mul_nonneg ht₀.le hL.le) (by positivity)) (hI.le.trans hIK))
  · rw [max_eq_left (le_of_not_ge h)]
    by_cases hTH : H ≤ T
    · have hlarge := hS T hTH _ hσ
      rw [show 1 / 2 + d - 1 / 2 = d by ring, mul_assoc] at hlarge
      exact hlarge.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hpay : T ^ (a * d) ≤ H ^ (a / 2) :=
        (Real.rpow_le_rpow_of_exponent_le ht.le
          (by linarith only [mul_le_mul_of_nonneg_left hd.2 ha.le])).trans
          (Real.rpow_le_rpow ht₀.le (le_of_not_ge hTH) (by positivity))
      have hfactor : T ^ (a * d) * T ^ (1 - a * d) = T := by
        rw [← Real.rpow_add ht₀, show a * d + (1 - a * d) = 1 by ring, Real.rpow_one]
      calc
        _ ≤ I * (T * Real.log T) := hi.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hI.le)
        _ = (I * T ^ (a * d)) * (T ^ (1 - a * d) * Real.log T) := by
          linear_combination -(I * Real.log T) * hfactor
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hpay hI.le).trans (le_max_right _ _)) (by positivity)

/-- Specialize the joint bound using the strict published range in Baluyot's theorem. -/
theorem joint_ingham_one_log_of_conreyBaluyot [ZeroDensityLiterature.ConreyBaluyot2017]
    {a : ℝ} (ha : 0 < a) (ha' : a < 8 / 7) :
    ∃ K : ℝ, 0 < K ∧ ∀ T ≥ 2, ∀ d ∈ Ioc (0 : ℝ) (1 / 2),
      rightInclusiveCount T (1 / 2 + d) ≤
        K * T ^ (1 - max a (inghamOneLogSlope (Real.log (Real.log T) / Real.log T) d) * d) *
          Real.log T :=
  (ZeroDensityLiterature.oneLogSlope ha ha').joint_ingham_one_log ha

/-- The repository's transition displacement is positive and solves the
quadratic in the dimensionless height parameter. -/
theorem selbergTransitionDisplacement_root {a T : ℝ} (ha : 0 < a) (hT : 1 < Real.log T) :
    let u := Real.log (Real.log T) / Real.log T
    let r := selbergTransitionDisplacement a T
    0 < r ∧ 2 * a * r ^ 2 + (4 - 3 * a + 8 * u) * r - 6 * u = 0 := by
  let L := Real.log T
  let u := Real.log L / L
  let r := selbergTransitionDisplacement a T
  let B := (4 - 3 * a) * L + 8 * Real.log L
  let S := Real.sqrt (B ^ 2 + 48 * a * L * Real.log L)
  have hL : 0 < L := zero_lt_one.trans hT
  have hl : 0 < Real.log L := Real.log_pos hT
  have hdisc : 0 < 48 * a * L * Real.log L := by positivity
  have hsq : S ^ 2 = B ^ 2 + 48 * a * L * Real.log L :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) hdisc.le)
  have hSB : B < S := by
    by_contra! h
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ B + S by linarith only [h, hS])
    nlinarith only [hp, hsq, hdisc]
  have hr : r = (S - B) / (4 * a * L) := rfl
  have hmul := (eq_div_iff (by positivity : 4 * a * L ≠ 0)).mp hr
  have he : (4 * a * L * r + B) ^ 2 = B ^ 2 + 48 * a * L * Real.log L := by
    rw [show 4 * a * L * r + B = S by linarith only [hmul], hsq]
  have hscaled : (2 * a * L * r ^ 2 + B * r - 6 * Real.log L) * (8 * a * L) = 0 := by
    linear_combination he
  have hp := (mul_eq_zero.mp hscaled).resolve_right (by positivity : 8 * a * L ≠ 0)
  have huL : u * L = Real.log L := div_mul_cancel₀ _ hL.ne'
  change 0 < r ∧ 2 * a * r ^ 2 + (4 - 3 * a + 8 * u) * r - 6 * u = 0
  refine ⟨hr.trans_gt (div_pos (sub_pos.mpr hSB) (by positivity)), ?_⟩
  have hn : (2 * a * r ^ 2 + (4 - 3 * a + 8 * u) * r - 6 * u) * L = 0 := by
    dsimp only [B] at hp
    rw [← huL] at hp
    linear_combination hp
  exact (mul_eq_zero.mp hn).resolve_right hL.ne'

/-- On the positive half-line the quadratic has exactly one root. -/
theorem selbergTransitionDisplacement_root_iff {a T d : ℝ} (ha : 0 < a)
    (hT : 1 < Real.log T) (hd : 0 < d) :
    let u := Real.log (Real.log T) / Real.log T
    2 * a * d ^ 2 + (4 - 3 * a + 8 * u) * d - 6 * u = 0 ↔
      d = selbergTransitionDisplacement a T := by
  let r := selbergTransitionDisplacement a T
  let u := Real.log (Real.log T) / Real.log T
  obtain ⟨hr, hp⟩ := selbergTransitionDisplacement_root ha hT
  change 0 < r at hr
  change 2 * a * r ^ 2 + (4 - 3 * a + 8 * u) * r - 6 * u = 0 at hp
  have hu : 0 < u := div_pos (Real.log_pos hT) (zero_lt_one.trans hT)
  have hid : (2 * a * d ^ 2 + (4 - 3 * a + 8 * u) * d - 6 * u) * r =
      (d - r) * (2 * a * d * r + 6 * u) := by linear_combination d * hp
  constructor
  · intro h
    rw [h, zero_mul] at hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid.symm).resolve_right (by positivity))
  · intro h
    simpa only [h] using hp

/-- At the tangent slope the unique positive Selberg–Ingham switch is strictly
to the left of the square-root cutoff. The second identity gives the exact
displacement between them even at heights where the cutoff exceeds one half. -/
theorem selbergTransitionDisplacement_four_thirds_calibration {T : ℝ} (hT : 1 < Real.log T) :
    let u := Real.log (Real.log T) / Real.log T
    let s := Real.sqrt u
    let y := Real.sqrt (u * (1 + u))
    let r := selbergTransitionDisplacement (4 / 3) T
    r = (3 / 2) * (y - u) ∧
      (3 / 2) * s - r = 3 * u * s / (s + u + y) ∧ r < (3 / 2) * s := by
  intro u s y r
  have hu : 0 < u := div_pos (Real.log_pos hT) (zero_lt_one.trans hT)
  have hs : 0 < s := Real.sqrt_pos.mpr hu
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hs₂ : s ^ 2 = u := Real.sq_sqrt hu.le
  have hy₂ : y ^ 2 = u * (1 + u) := Real.sq_sqrt (mul_nonneg hu.le (by linarith only [hu]))
  have huy : u < y := (sq_lt_sq₀ hu.le hy).mp (by nlinarith only [hy₂, hu])
  have hroot : r = (3 / 2) * (y - u) := by
    apply Eq.symm
    apply (selbergTransitionDisplacement_root_iff (a := 4 / 3) (by norm_num) hT
      (mul_pos (by norm_num) (sub_pos.mpr huy))).mp
    change 2 * (4 / 3) * ((3 / 2) * (y - u)) ^ 2 +
      (4 - 3 * (4 / 3) + 8 * u) * ((3 / 2) * (y - u)) - 6 * u = 0
    nlinarith only [hy₂]
  have hden : 0 < s + u + y := by linarith only [hs, hu, hy]
  have hgap : (3 / 2) * s - r = 3 * u * s / (s + u + y) := by
    rw [hroot]
    apply (eq_div_iff hden.ne').2
    nlinarith only [hs₂, hy₂]
  exact ⟨hroot, hgap, sub_pos.mp (hgap.trans_gt (div_pos (by positivity) hden))⟩

/-- Below, at and above the positive root, respectively, the Ingham slope is
smaller, equal or larger on the physical strip. -/
theorem inghamOneLogSlope_compare_transition {a T d : ℝ} (ha : 0 < a)
    (hT : 1 < Real.log T) (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) :
    let A := inghamOneLogSlope (Real.log (Real.log T) / Real.log T) d
    let r := selbergTransitionDisplacement a T
    (A < a ↔ d < r) ∧ (A = a ↔ d = r) ∧ (a < A ↔ r < d) := by
  let u := Real.log (Real.log T) / Real.log T
  let A := inghamOneLogSlope u d
  let r := selbergTransitionDisplacement a T
  have hd₀ := hd.1
  have hden : 0 < 3 - 2 * d := by linarith only [hd.2]
  have hid : (A - a) * (d * (3 - 2 * d)) =
      2 * a * d ^ 2 + (4 - 3 * a + 8 * u) * d - 6 * u := by
    dsimp only [A, inghamOneLogSlope]
    field_simp [hd₀.ne', hden.ne'] <;> ring
  have heq : A = a ↔ d = r := by
    have hroot := selbergTransitionDisplacement_root_iff ha hT hd₀
    change 2 * a * d ^ 2 + (4 - 3 * a + 8 * u) * d - 6 * u = 0 ↔ d = r at hroot
    rw [← hroot, ← hid, mul_eq_zero]
    simp only [(mul_pos hd₀ hden).ne', or_false, sub_eq_zero]
  obtain ⟨hr, hp⟩ := selbergTransitionDisplacement_root ha hT
  change 0 < r at hr
  change 2 * a * r ^ 2 + (4 - 3 * a + 8 * u) * r - 6 * u = 0 at hp
  have hu : 0 < u := div_pos (Real.log_pos hT) (zero_lt_one.trans hT)
  have hx : 0 < d * (3 - 2 * d) * r := mul_pos (mul_pos hd₀ hden) hr
  have hy : 0 < 2 * a * d * r + 6 * u := by positivity
  have hsign : (A - a) * (d * (3 - 2 * d) * r) =
      (d - r) * (2 * a * d * r + 6 * u) := by
    rw [← mul_assoc, hid]
    linear_combination d * hp
  have neg (x y : ℝ) (h : 0 < y) : x * y < 0 ↔ x < 0 := by
    simpa only [zero_mul] using (show x * y < 0 * y ↔ x < 0 from mul_lt_mul_iff_left₀ h)
  have pos (x y : ℝ) (h : 0 < y) : 0 < x * y ↔ 0 < x := by
    simpa only [zero_mul] using (show 0 * y < x * y ↔ 0 < x from mul_lt_mul_iff_left₀ h)
  change (A < a ↔ d < r) ∧ (A = a ↔ d = r) ∧ (a < A ↔ r < d)
  refine ⟨?_, heq, ?_⟩
  · rw [← sub_neg, ← neg (A - a) _ hx, hsign, neg _ _ hy, sub_neg]
  · rw [← sub_pos, ← pos (A - a) _ hx, hsign, pos _ _ hy, sub_pos]

/-- For every slope in the published Conrey–Baluyot range the crossing
lies strictly inside the physical strip at every height with log T > 1. -/
theorem selbergTransitionDisplacement_mem_strip {a T : ℝ} (ha : 0 < a) (ha' : a < 8 / 7)
    (hT : 1 < Real.log T) : selbergTransitionDisplacement a T ∈ Ioo (0 : ℝ) (1 / 2) := by
  let L := Real.log T
  let u := Real.log L / L
  have hL : 0 < L := zero_lt_one.trans hT
  have hlog : Real.log (7 / 3 : ℝ) < 1 := by
    have he : (7 / 3 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    simpa using Real.log_lt_log (by norm_num : (0 : ℝ) < 7 / 3) he
  have htangent := Real.log_le_sub_one_of_pos (div_pos hL (by norm_num : (0 : ℝ) < 7 / 3))
  rw [Real.log_div hL.ne' (by norm_num : (7 / 3 : ℝ) ≠ 0)] at htangent
  have hu : u < 3 / 7 := (div_lt_iff₀ hL).mpr (by linarith only [hlog, htangent])
  have he : inghamOneLogSlope u (1 / 2) = 2 - 2 * u := by
    unfold inghamOneLogSlope
    ring
  refine ⟨(selbergTransitionDisplacement_root ha hT).1, ?_⟩
  apply (inghamOneLogSlope_compare_transition ha hT (d := 1 / 2) (by constructor <;> norm_num)).2.2.mp
  change a < inghamOneLogSlope u (1 / 2)
  rw [he]
  linarith only [ha', hu]

/-- For a fixed subcritical slope the transition is asymptotic to
`6 / (4 - 3*a)` times the log-log height ratio. -/
theorem selbergTransitionDisplacement_div_logRatio_tendsto {a : ℝ} (ha : 0 < a)
    (ha' : a < 4 / 3) :
    Tendsto (fun T : ℝ => selbergTransitionDisplacement a T /
      (Real.log (Real.log T) / Real.log T)) atTop (𝓝 (6 / (4 - 3 * a))) := by
  let u := fun T : ℝ => Real.log (Real.log T) / Real.log T
  let r := selbergTransitionDisplacement a
  let b := 4 - 3 * a
  have hb : 0 < b := by dsimp [b]; linarith only [ha']
  have hu : Tendsto u atTop (𝓝 0) := Real.log_div_self_tendsto_zero.comp Real.tendsto_log_atTop
  have hT : ∀ᶠ T : ℝ in atTop, 1 < Real.log T := Real.tendsto_log_atTop.eventually_gt_atTop 1
  have hroot : ∀ᶠ T : ℝ in atTop, 0 < r T ∧ 0 < u T ∧
      r T * (b + 8 * u T + 2 * a * r T) = 6 * u T := by
    filter_upwards [hT] with T ht
    obtain ⟨hr, hp⟩ := selbergTransitionDisplacement_root ha ht
    refine ⟨hr, div_pos (Real.log_pos ht) (zero_lt_one.trans ht), ?_⟩
    change 2 * a * (r T) ^ 2 + (b + 8 * u T) * r T - 6 * u T = 0 at hp
    linear_combination hp
  have hr : Tendsto r atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun T => 6 * u T / b) (hroot.mono fun _ h => h.1.le) ?_ ?_
    · filter_upwards [hroot] with T h
      apply (le_div_iff₀ hb).mpr
      rw [← h.2.2]
      apply mul_le_mul_of_nonneg_left _ h.1.le
      linarith only [h.2.1, mul_pos ha h.1]
    · simpa using (hu.const_mul 6).div_const b
  have hden : Tendsto (fun T => b + 8 * u T + 2 * a * r T) atTop (𝓝 b) := by
    simpa using ((hu.const_mul 8).const_add b).add (hr.const_mul (2 * a))
  apply (tendsto_const_nhds.div hden hb.ne').congr'
  filter_upwards [hroot] with T h
  have hpos : 0 < b + 8 * u T + 2 * a * r T := by
    have := h.2.1
    have := h.1
    positivity
  exact (div_eq_div_iff hpos.ne' h.2.1.ne').mpr (by linarith only [h.2.2])

/-- Left-hand limit of the coefficient at the published slope endpoint. -/
theorem selbergTransitionCoefficient_at_eight_sevenths :
    Tendsto (fun a : ℝ => 6 / (4 - 3 * a)) (𝓝[<] (8 / 7 : ℝ)) (𝓝 (21 / 2)) := by
  have h : ContinuousAt (fun a : ℝ => 6 / (4 - 3 * a)) (8 / 7 : ℝ) := by
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    norm_num
  convert (h.continuousWithinAt (s := Iio (8 / 7 : ℝ))).tendsto using 1
  norm_num

end RiemannResearch.Analysis.ActualZeroOrdinate
