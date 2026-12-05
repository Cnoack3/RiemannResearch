/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SampledRightLandauLine
import RiemannResearch.Analysis.PrimeRectangleRightEnergy
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.MontgomeryPrimeProbeEnergy
import RiemannResearch.Analysis.ProjectedOrdinateMultiplicity

/-! # The horizontal part of the signed argument at actual zero ordinates

The folded argument principle has an exact gamma contribution. After that
contribution is removed, the remaining increment splits into a horizontal
difference and the Euler series on the right vertical line. We take the
horizontal integrals at regular heights first and then take their right limits.
This retains the inclusive upper endpoint even when the query is a zero.
The sampled vertical contribution tends to zero on the microscopic scale.
The remaining horizontal increment must tend to the negative sine-hole mass
to obtain positive-gap pair correlation.

The strategy uses the project's folded argument identity in
`ActualZeroDiscrepancy.discrepancy_sub_eq_zeta_halfContour` and the inclusive
signed Landau contour of `LandauPrimeCountingWindow`. See Titchmarsh,
*The Theory of the Riemann Zeta-Function*, 2nd edition, §§9.3–9.4, for
the classical argument convention. This endpoint convention is the one-sided
limit and preserves analytic multiplicities.
-/

noncomputable section

open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap PrimeCountingWindow ZeroOrdinate

/-- Horizontal edge from the prime side to the critical line, in argument units.
It is first evaluated at regular heights. -/
def horizontalArgumentEdge (t : ℝ) : ℝ :=
  -(1 / Real.pi) * (∫ σ in (1/2 : ℝ)..2,
    logDeriv riemannZeta ((σ : ℂ) + t * Complex.I)).im

/-- The one-sided horizontal reading at a possibly singular ordinate. -/
def inclusiveHorizontalArgument (t : ℝ) : ℝ :=
  limUnder (𝓝[>] t) horizontalArgumentEdge

private def verticalArgument (a b : ℝ) : ℝ :=
  (1 / Real.pi) * (∫ u in a..b, rightLogDerivative u).re

private theorem verticalArgument_eq (a b : ℝ) :
    verticalArgument a b = 2 * (rightLandauLine a b 0).re := by
  rw [rightLandauLine]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have he : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold verticalArgument rightLogDerivative
  ring

private theorem continuous_verticalArgument (a : ℝ) : Continuous (verticalArgument a) := by
  have h : Continuous (fun b : ℝ => ∫ t in a..b, rightLogDerivative t) :=
    intervalIntegral.continuous_primitive
      (fun u v => rightLogDerivative_contDiff.continuous.intervalIntegrable u v) a
  exact continuous_const.mul (Complex.continuous_re.comp h)

private theorem verticalArgument_add (a b c : ℝ) :
    verticalArgument a b + verticalArgument b c = verticalArgument a c := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (rightLogDerivative_contDiff.continuous.intervalIntegrable a b)
    (rightLogDerivative_contDiff.continuous.intervalIntegrable b c)
  unfold verticalArgument
  rw [← h, Complex.add_re, mul_add]

private theorem regular_argument_edges {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hga : RvM.GoodHeight a) (hgb : RvM.GoodHeight b) :
    discrepancy b - discrepancy a =
      horizontalArgumentEdge b - horizontalArgumentEdge a + verticalArgument a b := by
  rw [discrepancy_sub_eq_zeta_halfContour ha hab hga hgb]
  unfold RvM.halfContour horizontalArgumentEdge verticalArgument rightLogDerivative
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re,
    mul_one, mul_zero, add_zero]
  ring

private theorem good_one_horizontal : RvM.GoodHeight 1 := by
  intro ρ hρ he
  have h := one_lt_im_of_positive_zero hρ (by linarith only [he])
  linarith only [he, h]

/-- To the right of any t≥1 the contour is regular and its inclusive count is
constant up to the next ordinate. -/
private theorem eventually_right_regular_count {t : ℝ} (ht : 1 ≤ t) :
    ∀ᶠ u in 𝓝[>] t, RvM.GoodHeight u ∧ (Ncount 0 u : ℝ) = (Ncount 0 t : ℝ) := by
  classical
  obtain ⟨A, hA, hA1, hb⟩ := exists_empty_lower_landau_cutoff
  have hfinite : ∀ᶠ u in 𝓝[>] t, ∀ ρ ∈ cutoff (t + 1), ρ.im ≠ u := by
    apply (Filter.eventually_all_finset _).mpr
    intro ρ _
    rcases le_or_gt ρ.im t with hle | hgt
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hle.trans_lt (show t < u from hu)).ne
    · filter_upwards [(eventually_lt_nhds hgt).filter_mono nhdsWithin_le_nhds] with u hu
      exact hu.ne'
  filter_upwards [self_mem_nhdsWithin, hfinite,
    (eventually_lt_nhds (show t < t + 1 by linarith)).filter_mono nhdsWithin_le_nhds,
    eventually_primeRectangle_eq_count_right hA hb (hA1.le.trans ht)] with u hu hf hs hc
  have htu : t < u := hu
  have hgu : RvM.GoodHeight u := by
    intro ρ hρ he
    have hm : ρ ∈ cutoff (t + 1) := mem_cutoff.mpr
      ⟨hρ, by rw [he]; linarith only [ht, htu], by rw [he]; exact hs.le⟩
    exact hf ρ hm he
  refine ⟨hgu, ?_⟩
  rw [primeRectangle_zero_re_eq_count hA (hA1.le.trans (ht.trans htu.le)) hb hgu] at hc
  exact hc

private theorem horizontalArgumentEdge_tendsto_right {t : ℝ} (ht : 1 ≤ t) :
    Tendsto horizontalArgumentEdge (𝓝[>] t)
      (𝓝 (horizontalArgumentEdge 1 + (discrepancy t - discrepancy 1) - verticalArgument 1 t)) := by
  let f := fun u : ℝ => horizontalArgumentEdge 1 +
    ((Ncount 0 t : ℝ) - smoothCount u - discrepancy 1) - verticalArgument 1 u
  have hc : Continuous f :=
    (continuous_const.add ((continuous_const.sub smoothCount_continuous).sub continuous_const)).sub
      (continuous_verticalArgument 1)
  have he : f =ᶠ[𝓝[>] t] horizontalArgumentEdge := by
    filter_upwards [eventually_right_regular_count ht, self_mem_nhdsWithin] with u hu htu
    have h := regular_argument_edges le_rfl (ht.trans_lt (show t < u from htu))
      good_one_horizontal hu.1
    change (Ncount 0 u : ℝ) - smoothCount u - discrepancy 1 = _ at h
    rw [hu.2] at h
    dsimp only [f]
    linarith only [h]
  exact ((hc.tendsto t).mono_left nhdsWithin_le_nhds).congr' he

/-- The one-sided horizontal value exists, including at an ordinate of any multiplicity. -/
theorem tendsto_inclusiveHorizontalArgument {t : ℝ} (ht : 1 ≤ t) :
    Tendsto horizontalArgumentEdge (𝓝[>] t) (𝓝 (inclusiveHorizontalArgument t)) := by
  have h := horizontalArgumentEdge_tendsto_right ht
  rw [inclusiveHorizontalArgument, h.limUnder_eq]
  exact h

/-- At a regular height the inclusive convention agrees with the ordinary
horizontal integral. -/
theorem inclusiveHorizontalArgument_eq_of_good {t : ℝ} (ht : 1 ≤ t) (hg : RvM.GoodHeight t) :
    inclusiveHorizontalArgument t = horizontalArgumentEdge t := by
  rw [inclusiveHorizontalArgument, (horizontalArgumentEdge_tendsto_right ht).limUnder_eq]
  rcases ht.eq_or_lt with rfl | hlt
  · simp [verticalArgument]
  · linarith only [regular_argument_edges le_rfl hlt good_one_horizontal hg]

open ActualZeroCollisionCertificate

/-- The lower endpoint convention excludes the entire ordinate fiber. -/
def exclusiveHorizontalArgument (t : ℝ) : ℝ :=
  limUnder (𝓝[<] t) horizontalArgumentEdge

private theorem count_eq_height_cutoff_sum {u T : ℝ} (hu : u ≤ T) :
    Ncount 0 u = ∑ ρ ∈ cutoff T, if ρ.im ≤ u then zeroMult ρ else 0 := by
  classical
  have he : (cutoff T).filter (fun ρ => ρ.im ≤ u) = cutoff u := by
    ext ρ
    simp only [Finset.mem_filter, mem_cutoff]
    exact ⟨fun ⟨⟨hz, hp, _⟩, hx⟩ => ⟨hz, hp, hx⟩,
      fun ⟨hz, hp, hx⟩ => ⟨⟨hz, hp, hx.trans hu⟩, hx⟩⟩
  rw [← Finset.sum_filter, he, count_eq_sum]

private theorem eventually_left_regular_count {t T : ℝ} (ht : 1 < t) (htT : t ≤ T) :
    ∀ᶠ u in 𝓝[<] t, 1 < u ∧ RvM.GoodHeight u ∧
      (Ncount 0 u : ℝ) + (actualOrdinateMultiplicity T t : ℝ) = (Ncount 0 t : ℝ) := by
  classical
  have hfinite : ∀ᶠ u in 𝓝[<] t, ∀ ρ ∈ cutoff T, ρ.im < t → ρ.im < u := by
    apply (Filter.eventually_all_finset _).mpr
    intro ρ _
    by_cases h : ρ.im < t
    · filter_upwards [(eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds] with u hu
      exact fun _ => hu
    · exact Eventually.of_forall fun _ he => (h he).elim
  filter_upwards [self_mem_nhdsWithin, hfinite,
    (eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds] with u hu hf h1
  have hut : u < t := hu
  have hgu : RvM.GoodHeight u := by
    intro ρ hρ he
    have hm : ρ ∈ cutoff T := mem_cutoff.mpr
      ⟨hρ, by rw [he]; linarith only [h1], by rw [he]; exact hut.le.trans htT⟩
    exact (hf ρ hm (by rw [he]; exact hut)).ne he
  refine ⟨h1, hgu, ?_⟩
  have hcount : Ncount 0 u + actualOrdinateMultiplicity T t = Ncount 0 t := by
    rw [count_eq_height_cutoff_sum (hut.le.trans htT), count_eq_height_cutoff_sum htT,
      actualOrdinateMultiplicity_eq_height_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ρ hm
    rcases lt_trichotomy ρ.im t with hx | hx | hx
    · simp only [if_pos (hf ρ hm hx).le, if_neg hx.ne, if_pos hx.le, add_zero]
    · simp [hx, hut.not_ge]
    · simp only [if_neg (hut.trans hx).not_ge, if_neg hx.ne', if_neg hx.not_ge, zero_add]
  exact_mod_cast hcount

/-- The left-hand limit differs from the right-hand limit by the number
of occurrences at the ordinate, including horizontally distinct roots. -/
theorem horizontalArgumentEdge_tendsto_left {t T : ℝ} (ht : 1 < t) (htT : t ≤ T) :
    Tendsto horizontalArgumentEdge (𝓝[<] t)
      (𝓝 (inclusiveHorizontalArgument t - (actualOrdinateMultiplicity T t : ℝ))) := by
  let f := fun u : ℝ => horizontalArgumentEdge 1 +
    ((Ncount 0 t : ℝ) - smoothCount u - discrepancy 1) - verticalArgument 1 u -
      (actualOrdinateMultiplicity T t : ℝ)
  have hf : Continuous f :=
    ((continuous_const.add ((continuous_const.sub smoothCount_continuous).sub continuous_const)).sub
      (continuous_verticalArgument 1)).sub continuous_const
  have he : f =ᶠ[𝓝[<] t] horizontalArgumentEdge := by
    filter_upwards [eventually_left_regular_count ht htT] with u hu
    have h := regular_argument_edges le_rfl hu.1 good_one_horizontal hu.2.1
    change (Ncount 0 u : ℝ) - smoothCount u - discrepancy 1 = _ at h
    dsimp only [f]
    linarith only [h, hu.2.2]
  rw [inclusiveHorizontalArgument, (horizontalArgumentEdge_tendsto_right ht.le).limUnder_eq]
  exact ((hf.tendsto t).mono_left nhdsWithin_le_nhds).congr' he

theorem horizontalArgument_jump {t T : ℝ} (ht : 1 < t) (htT : t ≤ T) :
    inclusiveHorizontalArgument t - exclusiveHorizontalArgument t =
      (actualOrdinateMultiplicity T t : ℝ) := by
  rw [exclusiveHorizontalArgument, (horizontalArgumentEdge_tendsto_left ht htT).limUnder_eq]
  ring

theorem horizontalArgument_jump_copy (T : ℝ) (i : Copies T) :
    inclusiveHorizontalArgument (copyOrdinate T i) - exclusiveHorizontalArgument (copyOrdinate T i) =
      (actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ) := by
  obtain ⟨hz, hp, hu⟩ := mem_cutoff.mp i.1.property
  exact horizontalArgument_jump (one_lt_im_of_positive_zero hz hp) hu

/-- Exact signed identity at the inclusive endpoints. The factor two comes
from the folded contour and the angular normalization of the Landau line. -/
theorem discrepancy_sub_eq_horizontal_add_right {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    discrepancy b - discrepancy a = inclusiveHorizontalArgument b - inclusiveHorizontalArgument a +
      2 * (rightLandauLine a b 0).re := by
  unfold inclusiveHorizontalArgument
  rw [(horizontalArgumentEdge_tendsto_right ha).limUnder_eq,
    (horizontalArgumentEdge_tendsto_right hb).limUnder_eq, ← verticalArgument_eq]
  linarith only [verticalArgument_add 1 a b]

/-- The horizontal difference sampled at each actual occurrence and its
clipped forward endpoint, with the original counting normalization. -/
def sampledHorizontalArgument (T q : ℝ) : ℝ :=
  sampledHeightIncrement inclusiveHorizontalArgument T q

theorem sampledArgumentIncrement_eq_horizontal_add_right {T q : ℝ}
    (hT : 1 < T) (hq : 0 ≤ q) :
    sampledArgumentIncrement T q = sampledHorizontalArgument T q + 2 * sampledRightLandauLine T q := by
  let a := copyOrdinate T
  let b := fun i : Copies T => min T (a i + q / unfoldingScale T)
  have hh : 0 ≤ q / unfoldingScale T :=
    div_nonneg hq (div_nonneg (Real.log_pos hT).le (by positivity))
  have he (i : Copies T) : discrepancy (b i) - discrepancy (a i) =
      inclusiveHorizontalArgument (b i) - inclusiveHorizontalArgument (a i) +
        2 * (rightLandauLine (a i) (b i) 0).re := by
    obtain ⟨hz, hp, hu⟩ := mem_cutoff.mp i.1.property
    have ha : 1 ≤ a i := (one_lt_im_of_positive_zero hz hp).le
    exact discrepancy_sub_eq_horizontal_add_right ha
      (le_min hT.le (ha.trans (le_add_of_nonneg_right hh)))
  change (∑ i : Copies T, (discrepancy (b i) - discrepancy (a i))) / unfoldedCutoff T =
    (∑ i : Copies T, (inclusiveHorizontalArgument (b i) - inclusiveHorizontalArgument (a i))) /
      unfoldedCutoff T +
      2 * ((∑ i : Copies T, (rightLandauLine (a i) (b i) 0).re) / unfoldedCutoff T)
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Unconditional limit of the whole trace after separating the horizontal
increment. The vertical Euler line disappears. -/
theorem sampledPrimeTrace_sub_horizontal_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q + primeProbeEnergy T q -
      sampledHorizontalArgument T q) atTop (𝓝 (q - sineGapMass q)) := by
  have h := ((sampledRightLandauLine_tendsto_zero q hq).const_mul 2).add
    (primeProbeEnergy_tendsto hq)
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  rw [sampledArgumentIncrement_eq_horizontal_add_right hT hq]
  ring

/-- At every fixed positive width the outstanding term is the signed
horizontal increment at the sampled zero occurrences. -/
theorem sampledPrimeTrace_tendsto_zero_iff_horizontal {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q + primeProbeEnergy T q) atTop (𝓝 0) ↔
      Tendsto (fun T : ℝ => sampledHorizontalArgument T q) atTop (𝓝 (sineGapMass q - q)) := by
  have h := sampledPrimeTrace_sub_horizontal_tendsto hq
  constructor
  · intro ht
    simpa only [sub_sub_cancel, zero_sub, neg_sub] using ht.sub h
  · intro ht
    simpa only [sub_add_cancel, show q - sineGapMass q + (sineGapMass q - q) = 0 by ring] using
      h.add ht

theorem positiveGapPCC_iff_sampledHorizontalArgument :
    PositiveGapPCC ↔ ∀ q : ℚ, 0 < q →
      Tendsto (fun T : ℝ => sampledHorizontalArgument T q) atTop (𝓝 (sineGapMass q - q)) := by
  rw [positiveGapPCC_iff_primeProbeTrace]
  constructor <;> intro h q hq
  · exact (sampledPrimeTrace_tendsto_zero_iff_horizontal (by exact_mod_cast hq.le)).mp (h q hq)
  · exact (sampledPrimeTrace_tendsto_zero_iff_horizontal (by exact_mod_cast hq.le)).mpr (h q hq)

end RiemannResearch.Analysis.MontgomeryPrimeTrace
