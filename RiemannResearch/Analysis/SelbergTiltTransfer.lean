/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SelbergTiltGrid
import RiemannResearch.Analysis.FZFejerNovember
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.FZDyadicMoments
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.MontgomeryFejerPower
import RiemannResearch.Analysis.MontgomeryFormFactor
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.MontgomeryCauchyGram
import RiemannResearch.Analysis.MontgomeryGaussianSmoothing
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.OrdinateCollisionRemainder
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transferring the weighted GRH lower envelope to the unweighted grid

We take the Montgomery form-factor estimate (11) of Chirre, Gonçalves
and de Laat, https://arxiv.org/abs/1810.08843, as `lineLower 0 (3/2)`.
The endpoint truncation is explained in the accompanying note.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.SelbergTiltGrid
open ActualZeroOrdinate AnnularPairs MontgomeryFormFactor MontgomeryGaussianSmoothing
open MontgomeryLocalMass MontgomeryPoisson MontgomeryPositiveGap OrdinateCollisionCertificate

private theorem pair_error {r L D : ℝ} (hr : 0 < r) (hl : 0 < L) (hd : 0 < D) (c d : ℝ) :
    r ^ 2 * (cauchyWeight d / D * sincSquared r (L * d) * Real.cos (L * d * c)) ≤
      r ^ 2 * ((Real.cos (L * d * c) * sincSquared r (L * d)) / D) +
        cauchyWeight d / D / L ^ 2 := by
  have hw : 0 ≤ 1 - cauchyWeight d := by
    unfold cauchyWeight
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg d]))
  have hdiff : (1 - cauchyWeight d) * r ^ 2 * sincSquared r (L * d) ≤ cauchyWeight d / L ^ 2 := by
    by_cases hz : d = 0
    · subst d
      norm_num [cauchyWeight] <;> positivity
    apply (mul_le_mul_of_nonneg_left
      (sincSquared_le_inverse_square hr.ne' (mul_ne_zero hl.ne' hz))
      (mul_nonneg hw (sq_nonneg r))).trans_eq
    unfold cauchyWeight
    have hx : 0 < 4 + d ^ 2 := by positivity
    field_simp
    ring
  have hcos := mul_le_mul_of_nonneg_left (neg_le_neg (Real.neg_one_le_cos (L * d * c)))
    (mul_nonneg (mul_nonneg hw (sq_nonneg r)) (sincSquared_nonneg r (L * d)))
  have h := div_le_div_of_nonneg_right
    ((show (1 - cauchyWeight d) * r ^ 2 * sincSquared r (L * d) * -Real.cos (L * d * c) ≤
      cauchyWeight d / L ^ 2 by linarith only [hdiff, hcos])) hd.le
  calc
    _ = r ^ 2 * (Real.cos (L * d * c) * sincSquared r (L * d) / D) +
        (1 - cauchyWeight d) * r ^ 2 * sincSquared r (L * d) * -Real.cos (L * d * c) / D := by
          ring
    _ ≤ _ := add_le_add le_rfl (h.trans_eq (by ring))

/-- A triangle of any fixed width and center loses at most F(0,T)/log² T
upon removal of the Cauchy pair weight, in the unnormalized tent units. -/
theorem translated_comparison {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (c : ℝ) :
    r ^ 2 * fejerTriangleStep r (formFactor T) c ≤
      r ^ 2 * shiftedPairs T r c + formFactor T 0 / (Real.log T) ^ 2 := by
  have hd : 0 < T * Real.log T / (2 * Real.pi) :=
    div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  change r ^ 2 * iteratedFejerTriangle r (formFactor T) 1 c ≤ _
  rw [formFactor_eq_pair_cosSeries, iteratedFejerTriangle_cosSeries hr]
  unfold shiftedPairs pairMean unfoldingScale
  rw [← mul_div_assoc T (Real.log T) (2 * Real.pi)]
  simp only [pow_one, mul_zero, Real.cos_zero, mul_one, Fintype.sum_prod_type,
    Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    pair_error hr (Real.log_pos ht) hd c (copyOrdinate T i - copyOrdinate T j)

private theorem lower_triangle {T r c η : ℝ} (hr : 0 < r)
    (hl : 1 ≤ c - r) (hu : c + r ≤ 3 / 2)
    (hf : ∀ x ∈ Icc (1 : ℝ) (3 / 2), 3 / 2 - (1 - 0) * x - η ≤ formFactor T x) :
    3 / 2 - c - η ≤ fejerTriangleStep r (formFactor T) c := by
  let g (x : ℝ) := (1 - |x| / r) * formFactor T (c + x)
  have hg : Continuous g := by
    exact (by fun_prop : Continuous (fun x : ℝ => 1 - |x| / r)).mul
      ((continuous_formFactor T).comp (continuous_const.add continuous_id))
  have hw := fejerTriangleStep_cosine hr 0 c
  simp only [fejerTriangleStep, zero_mul, Real.cos_zero, mul_one, sincSquared_zero] at hw
  have hf' : (∫ u in (-r)..r, g (-u)) = ∫ u in (-r)..r, g u := by
    simp
  have hb : (∫ u in (-r)..r, (1 - |u| / r) * (2 * (3 / 2 - c - η))) ≤
      ∫ u in (-r)..r, g u + g (-u) := by
    refine intervalIntegral.integral_mono_on (by linarith only [hr])
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((hg.add (hg.comp continuous_neg)).intervalIntegrable _ _) ?_
    intro u h
    dsimp only [g]
    rw [abs_neg, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by
      have h₁ := hf (c + u) ⟨by linarith [h.1], by linarith [h.2]⟩
      have h₂ := hf (c + -u) ⟨by linarith [h.2], by linarith [h.1]⟩
      linarith only [h₁, h₂])
      (sub_nonneg.mpr ((div_le_one hr).mpr (abs_le.mpr h)))
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add
    (hg.intervalIntegrable _ _) ((show Continuous (fun u : ℝ => g (-u)) from
      hg.comp continuous_neg).intervalIntegrable _ _), hf'] at hb
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 / r by positivity)
  rw [← mul_assoc, hw, one_mul] at hh
  change 3 / 2 - c - η ≤ 1 / r * ∫ u in (-r)..r, g u
  rw [mul_add] at hh
  linarith only [hh]

/-- The only external input needed for the extra 48 lags is the uniform
weighted lower line from 1 to 3 / 2. -/
theorem floor98_of_line (hf : lineLower 0 (3 / 2)) : BandFloor 98 := by
  intro k hk hk'
  let r : ℝ := 1 / 98
  let c := (k : ℝ) * r
  have hr : 0 < r := by norm_num [r]
  have h₁ : (99 : ℝ) ≤ k := by exact_mod_cast (show 99 ≤ k by omega)
  have h₂ : (k : ℝ) ≤ 146 := by exact_mod_cast (show k ≤ 146 by omega)
  have hl : 1 ≤ c - r := by dsimp [c, r]; linarith only [h₁]
  have hu : c + r ≤ 3 / 2 := by dsimp [c, r]; linarith only [h₂]
  have hq : floorValue 98 k = r ^ 2 * (3 / 2 - c) := by
    unfold floorValue floorWeight
    rw [Nat.cast_sub hk'.le]
    dsimp [c, r]
    push_cast
    norm_num
    ring
  obtain ⟨C, hC, hbound⟩ := exists_formFactor_le_log
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let ε := (floorValue 98 k - b) / 3
    have he : 0 < ε := div_pos (sub_pos.mpr hb) (by norm_num)
    filter_upwards [hf _ he, eventually_ge_atTop (9 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_gt_atTop (C / ε))] with T hT ht hh
    have ht' : 1 < T := by linarith
    have hlT := Real.log_pos ht'
    have hsmall : formFactor T 0 / (Real.log T) ^ 2 ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      apply (hbound T 0 ht).trans
      have hb' := (div_lt_iff₀ he).mp hh
      nlinarith only [mul_le_mul_of_nonneg_right hb'.le hlT.le]
    have h := (mul_le_mul_of_nonneg_left (lower_triangle hr hl hu hT)
      (sq_nonneg r)).trans (translated_comparison ht' hr c)
    apply lt_min _ hb
    change b < r ^ 2 * shiftedPairs T r c
    have hid : 3 * ε = floorValue 98 k - b := by dsimp [ε]; ring
    have hs : r ^ 2 * ε ≤ ε := mul_le_of_le_one_left he.le (by norm_num [r])
    rw [mul_sub, ← hq] at h
    calc
      b < floorValue 98 k - ε - ε := by linarith only [hid, he]
      _ ≤ _ := sub_le_iff_le_add.mpr
        ((sub_le_sub_left hs _).trans (h.trans (add_le_add le_rfl hsmall)))
  · intro b hb
    exact Eventually.of_forall fun _ => (min_le_right _ _).trans_lt hb

end RiemannResearch.Analysis.SelbergTiltGrid
