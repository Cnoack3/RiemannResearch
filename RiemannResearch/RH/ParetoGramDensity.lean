import RiemannResearch.RH.ParetoGramWidth
import RiemannResearch.Analysis.ActualZeroAnalyticDiagonal
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.FZCappedFejer
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.BandGamma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Density one from the factor-three width

The first limit is at fixed height (`width_limit`). To pass to the proportion
of all labels, use the RH bound from `AnnularPairs.collision_gap_of_RH` at
gap zero, based on Montgomery's triangular test. No pair correlation
conjecture, simplicity hypothesis or uniform bound on individual orders
enters the equivalence.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.RH.Pareto.GramTransport
open RiemannResearch.Analysis ActualZeroOrdinate ActualZeroCollisionCertificate

/-- A terminal multiple site contributes at least half the double-root width.
Cauchy–Schwarz recovers the mass of the labels, even with unbounded orders. -/
theorem nonsimple_sq_le_width (rh : RiemannHypothesis) (T : ℝ) :
    ((Ncount 0 T : ℝ) - simpleZeroCount T)^2 ≤
      Real.sqrt 2 * width T * (analyticPairCount T : ℝ) := by
  classical
  let S := (cutoff T).filter (fun ρ => ¬ zeroMult ρ = 1)
  have hs : S ⊆ cutoff T := Finset.filter_subset _ _
  have hmass : (Ncount 0 T : ℝ) - simpleZeroCount T = ∑ ρ ∈ S, (zeroMult ρ : ℝ) := by
    have h1 : (∑ ρ ∈ (cutoff T).filter (fun ρ => zeroMult ρ = 1), (zeroMult ρ : ℝ)) =
        (simpleZeroCount T : ℝ) := by
      calc
        _ = ∑ _ρ ∈ (cutoff T).filter (fun ρ => zeroMult ρ = 1), (1:ℝ) := by
          apply Finset.sum_congr rfl
          intro ρ hρ
          rw [(Finset.mem_filter.mp hρ).2,Nat.cast_one]
        _ = _ := by simp [simpleZeroCount]
    rw [count_eq_sum,Nat.cast_sum]
    have hd := Finset.sum_filter_add_sum_filter_not (cutoff T) (fun ρ => zeroMult ρ = 1)
      (fun ρ => (zeroMult ρ : ℝ))
    rw [← hd,h1,add_sub_cancel_left]
  have hinj : Set.InjOn Complex.im (↑S : Set ℂ) := by
    intro x hx y hy h
    exact Complex.ext ((RH_implies_on_line rh (mem_cutoff.mp (hs hx)).1).trans
      (RH_implies_on_line rh (mem_cutoff.mp (hs hy)).1).symm) h
  have hsub : S.image Complex.im ⊆ centers T := by
    intro t ht
    obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hz,hp,hT⟩ := mem_cutoff.mp (hs hρ)
    have he : point ρ.im 0 = ρ := by
      apply Complex.ext <;> simp [RH_implies_on_line rh hz]
    apply mem_centers ⟨hp.le,hT⟩
    rw [orderAt,he]
    have := multiplicity_pos (hs hρ)
    have hn : ¬ zeroMult ρ = 1 := (Finset.mem_filter.mp hρ).2
    omega
  have hsites : (S.card : ℝ) ≤ Real.sqrt 2 * width T := by
    have hcard : S.card ≤ (centers T).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    apply le_trans (show (S.card : ℝ) ≤ (centers T).card by exact_mod_cast hcard)
    rw [width,Finset.mul_sum]
    calc
      _ = ∑ _a ∈ centers T, (1:ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a ha
        have hl : Real.sqrt 2 ≤ 2 * rad a := by
          rw [← radius_two]
          exact mul_le_mul_of_nonneg_left (radius_ge_two (center_spec ha).2.2) (by norm_num)
        have hr : 0 ≤ rad a := Real.sqrt_nonneg _
        have hw : Real.sqrt 2 ≤ 2 * weight T a := by unfold weight; split <;> linarith
        nlinarith only [mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg 2),
          Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hA : (∑ ρ ∈ S, (zeroMult ρ : ℝ)^2) ≤ (analyticPairCount T : ℝ) := by
    rw [analyticPairCount_eq_sum_sq,Nat.cast_sum]
    simp only [Nat.cast_pow]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun ρ => (zeroMult ρ : ℝ))
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  rw [hmass]
  exact hc.trans (mul_le_mul hsites hA (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    ((Nat.cast_nonneg _).trans hsites))

open AnnularPairs MontgomeryPrimeTrace in
private theorem pair_bound (rh : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, (analyticPairCount T : ℝ) / (Ncount 0 T : ℝ) ≤ 2 := by
  filter_upwards [collision_gap_of_RH rh 0 (show (0:ℝ) < 1/6 by norm_num),
    tendsto_count_div_mainTerm.eventually_const_le (show (3:ℝ)/4 < 1 by norm_num),
    eventually_gt_atTop (1:ℝ),eventually_count_pos] with T hc hn ht hpos
  have hh (x y : ℝ) : strictHit T 0 x y = 0 := by
    rw [strictHit,if_neg (fun h => h.1.not_ge h.2)]
  rw [← strict_mean, pairMean] at hc
  simp only [hh,Finset.sum_const_zero,zero_div,mul_zero,add_zero] at hc
  rw [(collision_eq_analyticPairCount_iff T).mpr
    (fun _ hρ => RH_implies_on_line rh (mem_cutoff.mp hρ).1)] at hc
  change 3/4 ≤ (Ncount 0 T : ℝ) / flatBandMass T at hn
  have hp := flatBandMass_pos ht
  rw [div_le_iff₀ hp] at hc
  rw [le_div_iff₀ hp] at hn
  have hN : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hpos
  rw [div_le_iff₀ hN]
  linarith

/-- Under RH, vanishing normalized width is exactly density-one simplicity.
The reverse implication uses the independently proved second moment bound. -/
theorem density_one_iff_width (rh : RiemannHypothesis) :
    Tendsto (fun T : ℝ => (simpleZeroCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
    Tendsto (fun T : ℝ => width T / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro hs
    have hl : Tendsto (fun T : ℝ => Real.sqrt 2 *
        (1 - (simpleZeroCount T : ℝ) / (Ncount 0 T : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa using (h1.sub hs).const_mul (Real.sqrt 2)
    apply squeeze_zero' _ _ hl
    · exact Eventually.of_forall fun T => div_nonneg (width_nonneg _) (Nat.cast_nonneg _)
    filter_upwards [eventually_count_pos] with T hT
    have hn : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hT
    have hc : (simpleZeroCount T : ℝ) ≤ Fintype.card (Roots T) := by
      simp only [simpleZeroCount, Roots, Fintype.card_coe]
      exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    rw [← div_self hn.ne', ← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hn.le
    have hw := width_le_trace T
    rw [trace_eq] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hc _) (Real.sqrt_nonneg _))
  · intro hw
    have hl : Tendsto (fun T : ℝ => Real.sqrt
        (Real.sqrt 2 * (width T / (Ncount 0 T : ℝ)) * 2)) atTop (𝓝 0) := by
      have h := (hw.const_mul (Real.sqrt 2)).mul_const 2
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp h
    have hm : Tendsto (fun T : ℝ => 1 - (simpleZeroCount T : ℝ) / (Ncount 0 T : ℝ))
        atTop (𝓝 0) := by
      apply squeeze_zero' _ _ hl
      · filter_upwards [eventually_count_pos] with T hT
        have hn : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hT
        exact sub_nonneg.mpr ((div_le_one hn).mpr
          (Nat.cast_le.mpr (glss_finite_count_chain T).2.2))
      filter_upwards [eventually_count_pos,pair_bound rh] with T hT hb
      have hn : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hT
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      have hw0 : 0 ≤ Real.sqrt 2 * (width T / (Ncount 0 T : ℝ)) :=
        mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (width_nonneg T) hn.le)
      rw [Real.sq_sqrt (mul_nonneg hw0 (by norm_num))]
      apply le_trans _ (mul_le_mul_of_nonneg_left hb hw0)
      rw [← div_self hn.ne', ← sub_div, div_pow, ← mul_div_assoc (Real.sqrt 2) (width T), div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right (nonsimple_sq_le_width rh T) (sq_nonneg _)
    have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa [sub_sub_cancel] using h1.sub hm

end RiemannResearch.RH.Pareto.GramTransport
