/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.ActualPrimeTorusFMZInterpolation
import RiemannResearch.Analysis.ActualRationalFMZRate
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.FourierWeakTail
import Mathlib.MeasureTheory.Function.L2Space

/-! # A weak square tail for diagonal FMZ synthesis

Source: the Compact Orbit diagonal Parseval question. Apply the proved slope one
to the actual rational remainder and cap at squared log height. The comparison
uses the project partial summation lemma on squared coefficients.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw

local instance fmzSquareMeasurable : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance fmzSquareBorel : BorelSpace PrimeTorus := ⟨rfl⟩
local instance fmzSquarePairMeasurable : MeasurableSpace (PrimeTorus × PrimeTorus) := borel _
local instance fmzSquarePairBorel : BorelSpace (PrimeTorus × PrimeTorus) := ⟨rfl⟩

open RiemannResearch.Fourier

/-- The same cap controls all words, including words depending on height. -/
theorem eventually_wordRemainder_cap :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ w : PrimeWord,
      ‖wordRemainder T w‖ ≤
        K / Real.log T * min (wordWeight w ^ 2) (Real.log T ^ 2) := by
  obtain ⟨A, hA, hraw⟩ := eventually_centeredRationalOrdinate_fractional
  obtain ⟨B, hB, hquad⟩ :=
    eventually_centeredRationalOrdinate_remainder_rate zero_lt_one uniformSelbergDensity_one
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hraw, hquad, eventually_gt_atTop (1 : ℝ)] with T hr hq ht w
  have hL := Real.log_pos ht
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ max A B / Real.log T)]
  refine le_min ?_ ?_
  · exact (hq _ _ (wordNumerator_one_le w) (wordDenominator_one_le w)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hL.le)
        (sq_nonneg _))
  · have h : ‖wordRemainder T w‖ ≤ A * Real.log T := by
      simpa [wordRemainder, fmzWienerRate, Real.rpow_neg_one] using
        hr 0 le_rfl (by norm_num) _ _ (wordNumerator_one_le w) (wordDenominator_one_le w)
    exact h.trans ((mul_le_mul_of_nonneg_right (le_max_left A B) hL.le).trans_eq (by
      field_simp))

/-- Quantitative diagonal synthesis. The cap allows any square-summable test at
each height, with no uniformity requirement on its support or coefficients. -/
theorem eventually_diagonal_fmz_cap {ι : Type*} :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ s t : ι → PrimeWord,
      Function.Injective (fun i => wordFrequency (s i ++ t i)) →
      ∀ a : ι → ℂ, Summable (fun i => ‖a i‖ ^ 2) →
      let c := fun i => (a i * wordRemainder T (s i ++ t i)) • pairWordL2 (s i) (t i)
      Summable c ∧ ‖∑' i, c i‖ ^ 2 ≤ K ^ 2 *
        ((∑' i, ‖a i‖ ^ 2 * (min (wordWeight (s i ++ t i) ^ 2) (Real.log T ^ 2)) ^ 2) /
          Real.log T ^ 2) := by
  obtain ⟨K, hK, h⟩ := eventually_wordRemainder_cap
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with T hT s t hi a ha
  let W := fun i => wordWeight (s i ++ t i) ^ 2
  let b := fun i => a i ^ 2
  have hb : Summable (fun i => ‖b i‖) := by simpa only [b, norm_pow] using ha
  have hs := capped_second_summable hb (w := W) (fun _ => sq_nonneg _) (sq_nonneg (Real.log T))
  simp only [b, norm_pow] at hs
  have hsum : Summable (fun i => (‖a i‖ * min (W i) (Real.log T ^ 2)) ^ 2) := by
    simpa only [mul_pow] using hs
  obtain ⟨h₁, h₂⟩ := diagonal_fmz_sq_le_of_envelope T s t hi a _ _ hsum (fun _ => hT _)
  refine ⟨h₁, h₂.trans_eq ?_⟩
  simp only [div_pow, mul_pow, W]
  ring

/-- An unconditional weak endpoint. In the variable R = sqrt x this asks only
that R² times the squared coefficient mass above W = R tend to zero. -/
theorem tendsto_diagonal_fmz_of_square_tail {ι : Type*} (s t : ι → PrimeWord)
    (hi : Function.Injective (fun i => wordFrequency (s i ++ t i))) (a : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖ ^ 2))
    (ht : Tendsto (fun x : ℝ => x * ∑' i,
      if x < wordWeight (s i ++ t i) ^ 2 then ‖a i‖ ^ 2 else 0) atTop (𝓝 0)) :
    (∀ᶠ T : ℝ in atTop, Summable (fun i =>
      (a i * wordRemainder T (s i ++ t i)) • pairWordL2 (s i) (t i))) ∧
    Tendsto (fun T : ℝ => ∑' i, (a i * wordRemainder T (s i ++ t i)) •
      pairWordL2 (s i) (t i)) atTop (𝓝 0) := by
  obtain ⟨K, _, h⟩ := eventually_diagonal_fmz_cap (ι := ι)
  have hbound := h.mono fun T hT => hT s t hi a ha
  refine ⟨hbound.mono fun _ hT => hT.1, ?_⟩
  let b := fun i => a i ^ 2
  let W := fun i => wordWeight (s i ++ t i) ^ 2
  have hb : Summable (fun i => ‖b i‖) := by simpa only [b, norm_pow] using ha
  have hw : Tendsto (fun x : ℝ => x * modeTail b W x) atTop (𝓝 0) := by
    simpa only [modeTail, b, norm_pow, W] using ht
  have hc := GeneralFrequencyFMZ.capped_second_weak_tail b W hb (fun _ => sq_nonneg _) hw
  have hL : Tendsto (fun T : ℝ => Real.log T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop
  have hz := (hc.comp hL).const_mul (K ^ 2)
  simp only [Function.comp_def, b, norm_pow, W, mul_zero] at hz
  have hl := squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
    (hbound.mono fun _ hT => hT.2) hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hl

/-- In particular the pure W² assumption is now unconditional. -/
theorem tendsto_diagonal_fmz_pure {ι : Type*} (s t : ι → PrimeWord)
    (hi : Function.Injective (fun i => wordFrequency (s i ++ t i))) (a : ι → ℂ)
    (ha : Summable (fun i => (‖a i‖ * wordWeight (s i ++ t i)) ^ 2)) :
    (∀ᶠ T : ℝ in atTop, Summable (fun i =>
      (a i * wordRemainder T (s i ++ t i)) • pairWordL2 (s i) (t i))) ∧
    Tendsto (fun T : ℝ => ∑' i, (a i * wordRemainder T (s i ++ t i)) •
      pairWordL2 (s i) (t i)) atTop (𝓝 0) :=
  tendsto_diagonal_fmz_L2_of_one_log zero_lt_one uniformSelbergDensity_one s t hi a ha

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.eventually_diagonal_fmz_cap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_diagonal_fmz_cap

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.tendsto_diagonal_fmz_of_square_tail'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_diagonal_fmz_of_square_tail

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.tendsto_diagonal_fmz_pure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_diagonal_fmz_pure

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
