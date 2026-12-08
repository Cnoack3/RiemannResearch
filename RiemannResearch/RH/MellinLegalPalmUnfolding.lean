/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SineGapResolventBand
import RiemannResearch.RH.MellinLegalPalmRepulsion
import RiemannResearch.RH.MellinMontgomeryRankHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Rank and scale for the regularized legal Mellin Palm intensity

The factor from the frequency measure contributes one further inverse
power of the unfolding scale. At a fixed positive-order anchor, a limit
equal to the reduced sine Palm intensity would force divergence of the
normalized squared symbol slope. At moving centers, the exact cubic
prefix bound also controls the regularized Palm diagonal.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace RiemannResearch.RH.Pareto.MellinFrequency

/-- Diagonal relative to unfolded Lebesgue measure when
`t = c + 2 * π * x / L` and `L > 0`. -/
def unfoldedRegularizedPalmDiagonal (n : ℕ) (c L x : ℝ) : ℝ :=
  (regularizedPalmKernel n c (c + 2 * Real.pi * x / L) (c + 2 * Real.pi * x / L)).re / L

private theorem abs_unfolded_displacement {L : ℝ} (hL : 0 < L) (x : ℝ) :
    |2 * Real.pi * x / L| = (2 * Real.pi) * |x| / L := by
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hL]

/-- The actual unfolded density has exponent `2*m+2` in displacement,
and the squared symbol slope is divided by `L^(2*m+3)`. -/
theorem unfoldedRegularizedPalmDiagonal_order_le {n m : ℕ} (hn : 0 < n)
    {A c L x : ℝ} (hL : 0 < L)
    (hZ : ∀ t : ℝ, |t - c| ≤ |2 * Real.pi * x / L| →
      ‖zetaEnvelope t‖ ≤ A * |t - c| ^ m) :
    unfoldedRegularizedPalmDiagonal n c L x ≤
      (A ^ 2 * (2 * Real.pi) ^ (2 * m + 2) * |x| ^ (2 * m + 2)) *
        (modeSymbolSlopeSq n / L ^ (2 * m + 3)) := by
  let t := c + 2 * Real.pi * x / L
  have ht : t - c = 2 * Real.pi * x / L := by dsimp only [t]; ring
  have h := regularizedPalmKernel_diagonal_order_le hn (hZ t (by rw [ht]))
  change (regularizedPalmKernel n c t t).re / L ≤ _
  refine (div_le_div_of_nonneg_right h hL.le).trans_eq ?_
  rw [ht, abs_unfolded_displacement hL, div_pow, mul_pow,
    show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_succ]
  field_simp [hL.ne']
  ring

/-- Unfolding the radius explicitly separates the local envelope and
the rank-to-scale ratio. -/
theorem regularizedPalmWindowMass_unfolded_order (c : ℝ) (m : ℕ)
    (hm : analyticOrderAt riemannZeta (criticalPoint c) = m) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ L R : ℝ,
      0 < L → 0 ≤ R → 2 * Real.pi * R / L < δ →
      0 ≤ regularizedPalmWindowMass n c (2 * Real.pi * R / L) ∧
        regularizedPalmWindowMass n c (2 * Real.pi * R / L) ≤
          (A ^ 2 * (2 * Real.pi * R) ^ (2 * m + 3) / (Real.pi * ((2 * m + 3 : ℕ) : ℝ))) *
            (modeSymbolSlopeSq n / L ^ (2 * m + 3)) := by
  obtain ⟨A, δ, hA, hδ, h⟩ := regularizedPalmWindowMass_local_order c m hm
  refine ⟨A, δ, hA, hδ, fun n hn L R hL hR hr => ?_⟩
  obtain ⟨hnonneg, hle⟩ := h n hn (2 * Real.pi * R / L) ⟨by positivity, hr⟩
  refine ⟨hnonneg, hle.trans_eq ?_⟩
  rw [div_pow]
  ring

/-- A vanishing squared-slope ratio forces vanishing mass on each fixed
unfolded window at a fixed finite-order anchor. -/
theorem regularizedPalmWindowMass_unfolded_tendsto_zero {ι : Type*} {l : Filter ι}
    {rank : ι → ℕ} {scale : ι → ℝ} (hscale : Tendsto scale l atTop)
    (hrank : ∀ᶠ i in l, 0 < rank i) (c : ℝ) (m : ℕ)
    (hm : analyticOrderAt riemannZeta (criticalPoint c) = m) {R : ℝ} (hR : 0 ≤ R)
    (hratio : Tendsto (fun i => modeSymbolSlopeSq (rank i) / (scale i) ^ (2 * m + 3)) l (𝓝 0)) :
    Tendsto (fun i => regularizedPalmWindowMass (rank i) c (2 * Real.pi * R / scale i))
      l (𝓝 0) := by
  obtain ⟨A, δ, _, hδ, h⟩ := regularizedPalmWindowMass_unfolded_order c m hm
  let C := A ^ 2 * (2 * Real.pi * R) ^ (2 * m + 3) / (Real.pi * ((2 * m + 3 : ℕ) : ℝ))
  have hrad : Tendsto (fun i => 2 * Real.pi * R / scale i) l (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hscale
  have hb := hrad.eventually (Iio_mem_nhds hδ)
  have hw : ∀ᶠ i in l,
      0 ≤ regularizedPalmWindowMass (rank i) c (2 * Real.pi * R / scale i) ∧
        regularizedPalmWindowMass (rank i) c (2 * Real.pi * R / scale i) ≤
          C * (modeSymbolSlopeSq (rank i) / scale i ^ (2 * m + 3)) := by
    filter_upwards [hrank, hscale.eventually (eventually_gt_atTop (0 : ℝ)), hb] with i hi hs hd
    exact h (rank i) hi (scale i) R hs hR hd
  have hlim : Tendsto (fun i => C * (modeSymbolSlopeSq (rank i) / scale i ^ (2 * m + 3)))
      l (𝓝 0) := by simpa only [mul_zero] using hratio.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hw.mono fun _ hi => hi.1) (hw.mono fun _ hi => hi.2)

private theorem sinePalm_quadratic_lower {y : ℝ} (hy : y ^ 2 ≤ 1) :
    y ^ 2 / 4 ≤ 1 - Real.sinc y ^ 2 := by
  have hs := RiemannResearch.Analysis.SineGapResolventBand.sinc_sq_rational_bound y
  have h1 : Real.sinc y ^ 2 ≤ 1 := calc
    _ ≤ (1 + y ^ 2 / 3) * Real.sinc y ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := hs
  have h2 : y ^ 2 / 3 ≤ (1 + y ^ 2 / 3) * (1 - Real.sinc y ^ 2) := by
    nlinarith only [hs]
  have h3 := mul_le_mul_of_nonneg_right (show 1 + y ^ 2 / 3 ≤ 4 / 3 by linarith only [hy])
    (sub_nonneg.mpr h1)
  linarith only [h2.trans h3]

/-- At a fixed positive-order anchor, convergence to the reduced sine Palm
diagonal at every point would force the normalized squared slope to diverge. -/
theorem modeSymbolSlopeSq_ratio_tendsto_atTop_of_sinePalm {ι : Type*} {l : Filter ι}
    {rank : ι → ℕ} {scale : ι → ℝ} (hscale : Tendsto scale l atTop)
    (hrank : ∀ᶠ i in l, 0 < rank i) (c : ℝ) {m : ℕ} (hmpos : 0 < m)
    (hm : analyticOrderAt riemannZeta (criticalPoint c) = m)
    (hsine : ∀ x : ℝ, Tendsto (fun i => unfoldedRegularizedPalmDiagonal (rank i) c (scale i) x)
      l (𝓝 (1 - Real.sinc (Real.pi * x) ^ 2))) :
    Tendsto (fun i => modeSymbolSlopeSq (rank i) / scale i ^ (2 * m + 3)) l atTop := by
  obtain ⟨A, δ, _, hδ, hZ⟩ := zetaEnvelope_local_norm_le c m hm
  apply tendsto_atTop.2
  intro B
  let C := A ^ 2 * (2 * Real.pi) ^ (2 * m + 2) * max B 0
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let x := min (1 / (Real.pi + 1)) (Real.pi ^ 2 / (8 * (C + 1)))
  have hx : 0 < x := lt_min (by positivity) (by positivity)
  have hxp : Real.pi * x ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < Real.pi + 1)).mp (min_le_left
      (1 / (Real.pi + 1)) (Real.pi ^ 2 / (8 * (C + 1))))
    nlinarith only [h, hx]
  have hx1 : x ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < Real.pi + 1)).mp (min_le_left
      (1 / (Real.pi + 1)) (Real.pi ^ 2 / (8 * (C + 1))))
    nlinarith only [h, mul_nonneg Real.pi_pos.le hx.le]
  have hxc : C * x ≤ Real.pi ^ 2 / 8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (C + 1))).mp
      (min_le_right (1 / (Real.pi + 1)) (Real.pi ^ 2 / (8 * (C + 1))))
    nlinarith only [h, hx]
  have hpow : x ^ (2 * m + 2) ≤ x ^ 3 :=
    pow_le_pow_of_le_one hx.le hx1 (by omega)
  have hlt : C * |x| ^ (2 * m + 2) < 1 - Real.sinc (Real.pi * x) ^ 2 := by
    rw [abs_of_pos hx]
    calc
      _ ≤ C * x ^ 3 := mul_le_mul_of_nonneg_left hpow hC
      _ = (C * x) * x ^ 2 := by ring
      _ ≤ (Real.pi ^ 2 / 8) * x ^ 2 := mul_le_mul_of_nonneg_right hxc (sq_nonneg _)
      _ < (Real.pi * x) ^ 2 / 4 := by
        nlinarith only [mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hx)]
      _ ≤ _ := sinePalm_quadratic_lower
        (by simpa using pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le hx.le) hxp 2)
  have hr : Tendsto (fun i => (2 * Real.pi) * |x| / scale i) l (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hscale
  filter_upwards [hrank, hscale.eventually (eventually_gt_atTop (0 : ℝ)),
    hr.eventually (Iio_mem_nhds hδ), (hsine x).eventually (Ioi_mem_nhds hlt)]
    with i hi hL hr' hs
  have h := unfoldedRegularizedPalmDiagonal_order_le hi hL
    (fun t ht => hZ t (ht.trans_lt (by rw [abs_unfolded_displacement hL]; exact hr')))
  by_contra! he
  exact (not_lt_of_ge (h.trans (by
    calc
      _ ≤ (A ^ 2 * (2 * Real.pi) ^ (2 * m + 2) * |x| ^ (2 * m + 2)) * max B 0 :=
        mul_le_mul_of_nonneg_left (he.le.trans (le_max_left _ _)) (by positivity)
      _ = _ := by dsimp only [C]; ring))) hs

/-- The cubic rank schedule has a vanishing unfolded Palm diagonal on each
fixed bounded chart, irrespective of the location of the zero set. -/
theorem cubicPrefix_unfoldedRegularizedPalmDiagonal_window_bound (R : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, |x| ≤ R →
      unfoldedRegularizedPalmDiagonal (cubicPrefixRank T) T (Real.log T) x ≤
        (Real.sqrt (Real.log 16) + 12) ^ 2 / Real.log T := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), cubicPrefix_diagonal_window_bound R]
    with T hT hwin x hx
  refine le_trans ?_ (hwin x hx)
  rw [montgomeryPrefixKernel_diagonal]
  exact div_le_div_of_nonneg_right (regularizedPalmKernel_diagonal_le_kernel _ T _)
    (Real.log_pos hT).le

theorem cubicPrefix_unfoldedRegularizedPalmDiagonal_tendsto_zero (x : ℝ) :
    Tendsto (fun T : ℝ => unfoldedRegularizedPalmDiagonal (cubicPrefixRank T) T (Real.log T) x)
      atTop (𝓝 0) := by
  have hcap : Tendsto (fun T : ℝ => (Real.sqrt (Real.log 16) + 12) ^ 2 / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcap
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hn : 0 < cubicPrefixRank T := by
      change 1 ≤ ⌊T ^ (1 / 3 : ℝ)⌋₊
      exact Nat.le_floor (by
        simpa using Real.one_le_rpow hT.le (by norm_num : (0 : ℝ) ≤ 1 / 3))
    exact div_nonneg (regularizedPalmKernel_diagonal_nonneg hn T _) (Real.log_pos hT).le
  · filter_upwards [cubicPrefix_unfoldedRegularizedPalmDiagonal_window_bound |x|] with T h
    exact h x le_rfl

end RiemannResearch.RH.Pareto.MellinFrequency
