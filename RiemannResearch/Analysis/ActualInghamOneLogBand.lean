/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergTransitionWindow
import RiemannResearch.Analysis.ActualInghamLittlewoodDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-logarithm Selberg slopes on moving bands

We solve the majorant comparison from `ActualSelbergTransitionWindow` for its
slope, and expand it exactly on the scale `sqrt (log log T / log T)`.
The count uses the repository's all-heights Gabriel–Littlewood bound.
Chourasiya and Simonič, <https://arxiv.org/abs/2507.15184>, give the underlying
zero-density method.
-/

noncomputable section

open Set

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Largest unit-prefactor Selberg slope admitted by the proved curved Ingham
profile at a positive displacement, with height parameter `u = log log T / log T`. -/
def inghamOneLogSlope (u d : ℝ) : ℝ :=
  4 * (1 + u) / (3 - 2 * d) - 2 * u / d

/-- Solving the exact majorant comparison for its slope retains the two excess logarithms. -/
theorem ingham_profile_le_one_log_iff_slope {T d a : ℝ} (hT : 1 < T)
    (hd : 0 < d) (hd' : d ≤ 1 / 2) :
    let q := 3 * (1 - (1 / 2 + d)) / (2 - (1 / 2 + d))
    T ^ q * (Real.log T) ^ (2 + q) ≤ T ^ (1 - a * d) * Real.log T ↔
      a ≤ inghamOneLogSlope (Real.log (Real.log T) / Real.log T) d := by
  let q := 3 * (1 - (1 / 2 + d)) / (2 - (1 / 2 + d))
  let L := Real.log T
  have hL : 0 < L := Real.log_pos hT
  have hden : 0 < 3 - 2 * d := by linarith only [hd']
  have hq : q = (3 - 6 * d) / (3 - 2 * d) :=
    (div_eq_div_iff (by linarith only [hd'] : 2 - (1 / 2 + d) ≠ 0) hden.ne').2 (by ring)
  have hid : inghamOneLogSlope (Real.log L / L) d * (d * L) =
      (1 - q) * L - (1 + q) * Real.log L := by
    unfold inghamOneLogSlope
    rw [hq]
    field_simp [hd.ne', hden.ne', hL.ne']
    ring
  have hcmp := ingham_profile_le_selberg_iff (q := q) (a := a) (σ := 1 / 2 + d) hT
  rw [show 1 / 2 + d - 1 / 2 = d by ring] at hcmp
  change T ^ q * L ^ (2 + q) ≤ T ^ (1 - a * d) * L ↔ _
  rw [hcmp]
  change (1 + q) * Real.log L ≤ (1 - q - a * d) * L ↔ _
  constructor
  · intro h
    apply le_of_mul_le_mul_right _ (mul_pos hd hL)
    rw [hid]
    linarith only [h]
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (mul_pos hd hL).le
    rw [hid] at hm
    linarith only [hm]

/-- The supported slope grows strictly with the displacement. -/
theorem inghamOneLogSlope_strictMono {u x y : ℝ} (hu : 0 ≤ u)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1 / 2) :
    inghamOneLogSlope u x < inghamOneLogSlope u y := by
  have hleft : 4 * (1 + u) / (3 - 2 * x) < 4 * (1 + u) / (3 - 2 * y) :=
    (div_lt_div_iff₀ (by linarith only [hxy, hy]) (by linarith only [hy])).2
      (mul_lt_mul_of_pos_left (by linarith only [hxy]) (by linarith only [hu]))
  have hright : 2 * u / y ≤ 2 * u / x :=
    (div_le_div_iff₀ (hx.trans hxy) hx).2
      (mul_le_mul_of_nonneg_left hxy.le (by linarith only [hu]))
  unfold inghamOneLogSlope
  linarith only [hleft, hright]

/-- The optimal curved-profile slope at the left edge of a band works for
the actual inclusive count on the whole band with one absolute constant. -/
theorem exists_ingham_one_log_on_anchored_band :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, max 2 (Real.exp 1) ≤ T → ∀ d₀ d : ℝ,
      0 < d₀ → d₀ ≤ d → d ≤ 1 / 2 →
      rightInclusiveCount T (1 / 2 + d) ≤
        C * T ^ (1 - inghamOneLogSlope (Real.log (Real.log T) / Real.log T) d₀ * d) *
          Real.log T := by
  obtain ⟨C, hC, hc⟩ := exists_ingham_littlewood_density_all_heights
  refine ⟨C, hC, ?_⟩
  intro T hT d₀ d hd₀ hd hd'
  have h2 := (le_max_left _ _).trans hT
  have ht : 1 < T := by linarith only [h2]
  have hlog : 1 ≤ Real.log T := by
    simpa using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hT)
  have hu := div_nonneg (Real.log_nonneg hlog) (Real.log_pos ht).le
  have hm : inghamOneLogSlope (Real.log (Real.log T) / Real.log T) d₀ ≤
      inghamOneLogSlope (Real.log (Real.log T) / Real.log T) d := by
    rcases lt_or_eq_of_le hd with hlt | rfl
    · exact (inghamOneLogSlope_strictMono hu hd₀ hlt hd').le
    · exact le_rfl
  have hp := (ingham_profile_le_one_log_iff_slope ht (hd₀.trans_le hd) hd').2 hm
  have hσ : 1 / 2 + d ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨by linarith only [hd₀, hd], by linarith only [hd']⟩
  rw [mul_assoc]
  exact (hc T h2 _ hσ).trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hp) hC.le)

/-- The critical scale has an exact positive second-order saving. At
`c = 3/2` the square-root term disappears and the saving is `8 s²/(3-3s)`. -/
theorem inghamOneLogSlope_sqrt_identity {c s : ℝ}
    (hc : 0 < c) (hcs : c * s ≤ 1 / 2) :
    inghamOneLogSlope (s ^ 2) (c * s) =
      4 / 3 + (8 * c / 9 - 2 / c) * s +
        ((4 + 16 * c ^ 2 / 9) / (3 - 2 * (c * s))) * s ^ 2 := by
  by_cases hs : s = 0
  · subst s
    norm_num [inghamOneLogSlope]
  unfold inghamOneLogSlope
  have hden : 3 - 2 * (c * s) ≠ 0 := by linarith only [hcs]
  generalize hD : 3 - 2 * (c * s) = D at hden ⊢
  field_simp [hc.ne', hs, hden]
  rw [← hD]
  ring

/-- On the critical band starting at three halves of the square-root scale,
the actual one-log count gains a strictly positive amount over slope `4/3`. -/
theorem exists_ingham_one_log_tangent_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, max 2 (Real.exp 1) < T →
      let u := Real.log (Real.log T) / Real.log T
      let s := Real.sqrt u
      ∀ d : ℝ, (3 / 2) * s ≤ d → d ≤ 1 / 2 →
        rightInclusiveCount T (1 / 2 + d) ≤
          C * T ^ (1 - (4 / 3 + 8 * u / (3 - 3 * s)) * d) * Real.log T := by
  obtain ⟨C, hC, hb⟩ := exists_ingham_one_log_on_anchored_band
  refine ⟨C, hC, ?_⟩
  intro T hT u s
  have hl : 1 < Real.log T := by
    simpa using Real.log_lt_log (Real.exp_pos 1) ((le_max_right _ _).trans_lt hT)
  have hu : 0 < u := div_pos (Real.log_pos hl) (zero_lt_one.trans hl)
  have hs : 0 < s := Real.sqrt_pos.mpr hu
  have hsq : s ^ 2 = u := Real.sq_sqrt hu.le
  intro d hd hd'
  have he := inghamOneLogSlope_sqrt_identity (c := 3 / 2) (by norm_num) (hd.trans hd')
  rw [hsq] at he
  have hid : inghamOneLogSlope u (3 / 2 * s) = 4 / 3 + 8 * u / (3 - 3 * s) := by
    rw [he, show 2 * (3 / 2 * s) = 3 * s by ring]
    norm_num
    <;> ring
  have h := hb T hT.le (3 / 2 * s) d (mul_pos (by norm_num) hs) hd hd'
  change rightInclusiveCount T (1 / 2 + d) ≤
    C * T ^ (1 - inghamOneLogSlope u (3 / 2 * s) * d) * Real.log T at h
  rwa [hid] at h

/-- Exact ratio of the all-height Ingham majorant to the one-log tangent.
The log exponent includes both excess powers in the Gabriel–Littlewood bound. -/
theorem ingham_four_thirds_majorant_ratio {T d : ℝ} (hT : 1 < T) (hd : d ≤ 1 / 2) :
    let L := Real.log T
    let r := 4 * d / (3 - 2 * d)
    let q := 1 - r
    (T ^ q * L ^ (2 + q)) / (T ^ (1 - (4 / 3) * d) * L) =
      L ^ (2 - r) * Real.exp (-(8 * d ^ 2 * L) / (3 * (3 - 2 * d))) := by
  intro L r q
  have ht := zero_lt_one.trans hT
  have hl : 0 < L := Real.log_pos hT
  have hden : 3 - 2 * d ≠ 0 := by linarith only [hd]
  have hr : r * (3 - 2 * d) = 4 * d := div_mul_cancel₀ _ hden
  have hdiff : q - (1 - (4 / 3) * d) = -(8 * d ^ 2) / (3 * (3 - 2 * d)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hden)).2
    dsimp only [q]
    nlinarith only [hr]
  calc
    _ = (L ^ (2 + q) / L) * (T ^ q / T ^ (1 - (4 / 3) * d)) := by ring
    _ = L ^ (2 - r) * T ^ (q - (1 - (4 / 3) * d)) := by
      rw [Real.rpow_sub ht q (1 - (4 / 3) * d),
        show 2 - r = (2 + q) - 1 by dsimp only [q]; ring,
        Real.rpow_sub hl (2 + q) 1, Real.rpow_one]
    _ = _ := by
      rw [hdiff, Real.rpow_def_of_pos ht]
      congr 2 <;> dsimp only [L] <;> ring

/-- The tangent ratio is at most one precisely from this displacement onward.
At finite height the closed strip and the crossing are both included. -/
theorem ingham_four_thirds_ratio_le_one_iff {T d : ℝ} (hT : Real.exp 1 < T)
    (hd : d ∈ Icc (0 : ℝ) (1 / 2)) :
    let L := Real.log T
    let u := Real.log L / L
    let r := 4 * d / (3 - 2 * d)
    L ^ (2 - r) * Real.exp (-(8 * d ^ 2 * L) / (3 * (3 - 2 * d))) ≤ 1 ↔
      (3 / 2) * (Real.sqrt (u ^ 2 + u) - u) ≤ d := by
  intro L u r
  have ht : 1 < T := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hT
  have hL : 1 < L := by simpa [L] using Real.log_lt_log (Real.exp_pos 1) hT
  have hl := zero_lt_one.trans hL
  have hu : 0 ≤ u := div_nonneg (Real.log_nonneg hL.le) hl.le
  have hden : 3 - 2 * d ≠ 0 := by linarith only [hd.2]
  have hr : r * (3 - 2 * d) = 4 * d := div_mul_cancel₀ _ hden
  have hq : 1 - r = 3 * (1 - (1 / 2 + d)) / (2 - (1 / 2 + d)) := by
    apply (eq_div_iff (by linarith only [hd.2])).2
    nlinarith only [hr]
  have hσ : 1 / 2 + d ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
  have hprofile := ingham_profile_le_four_thirds_iff ht hσ
  dsimp only at hprofile
  rw [show 1 / 2 + d - 1 / 2 = d by ring, ← hq] at hprofile
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg (u ^ 2 + u))
    (show 0 ≤ (2 / 3) * d + u by linarith only [hd.1, hu])).symm
  rw [Real.sq_sqrt (by positivity)] at hsq
  rw [← ingham_four_thirds_majorant_ratio ht hd.2,
    div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _) hl), one_mul, hprofile]
  change (5 - 4 * (1 / 2 + d)) * Real.log L ≤ (4 / 3) * d ^ 2 * L ↔ _
  rw [← div_le_iff₀ hl, mul_div_assoc]
  change (5 - 4 * (1 / 2 + d)) * u ≤ (4 / 3) * d ^ 2 ↔ _
  constructor
  · intro h
    have hroot := hsq.mpr (by nlinarith only [h])
    linarith only [hroot]
  · intro h
    have hpoly := hsq.mp (by linarith only [h])
    nlinarith only [hpoly]

end RiemannResearch.Analysis.ActualZeroOrdinate
