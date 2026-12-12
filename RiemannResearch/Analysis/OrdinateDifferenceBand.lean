/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.OrdinateDifferenceDetector
import RiemannResearch.Analysis.ActualZeroCriticalLineTailFraction
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualInghamMovingBand
import Mathlib.Tactic.Linarith

/-!
# Critical-line density from the short interval of horizontal differences

Only the counting identity from ActualZeroCriticalLineTailFraction is
used. No prior positive proportion or multiplicity estimate is needed.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate.OrdinateAverager
open ActualZeroCollisionCertificate

/-- Equal-height averaging subtracts the analytic diagonal with its exact
reciprocal horizontal multiplicity. The numerator includes the squared
analytic order since the outer sum is over all analytic occurrences. -/
theorem sameHeight_diagonal (T : ℝ) :
    (sameHeight T).separated 0 + realSum T (fun ρ =>
        (zeroMult ρ : ℝ) / (actualOrdinateMultiplicity T ρ.im : ℝ)) =
      (Ncount 0 T : ℝ) := by
  classical
  let K := sameHeight T
  unfold separated pair
  rw [← realSum_add,← realSum_one]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hd : realSum T (fun σ => K.weight ρ.im σ.im * (if ρ = σ then 1 else 0)) =
      (zeroMult ρ : ℝ) / (actualOrdinateMultiplicity T ρ.im : ℝ) := by
    unfold realSum
    rw [Finset.sum_eq_single_of_mem ρ hρ]
    · simp [K,sameHeight,div_eq_mul_inv]
    · intro σ _ hne
      simp [Ne.symm hne]
  apply congrArg ((zeroMult ρ : ℝ) * ·)
  dsimp only
  rw [← hd,← realSum_add]
  apply Eq.trans _ (K.row ρ hρ)
  apply congrArg (realSum T)
  funext σ
  by_cases he : ρ = σ
  · subst σ
    simp [K]
  by_cases hh : ρ.im = σ.im
  · have hr : ρ.re ≠ σ.re := fun hr => he (Complex.ext hr hh)
    have hp := abs_pos.mpr (sub_ne_zero.mpr hr)
    simp [K,he,hp]
  · simp [K,sameHeight,hh]

/-- Exact occurrence sum on the short horizontal interval (0,2d]. -/
def innerPairs {T : ℝ} (K : OrdinateAverager T) (d : ℝ) : ℝ :=
  K.pair (fun ρ σ => if 0 < |ρ.re - σ.re| ∧ |ρ.re - σ.re| ≤ 2*d then 1 else 0)

theorem innerPairs_split {T : ℝ} (K : OrdinateAverager T) {d : ℝ} (hd : 0 ≤ d) :
    K.innerPairs d + K.separated d = K.separated 0 := by
  unfold innerPairs separated
  rw [← K.pair_add]
  apply congrArg K.pair
  funext ρ σ
  by_cases hh : 2*d < |ρ.re - σ.re|
  · have hp := lt_of_le_of_lt (by linarith : 0 ≤ 2*d) hh
    simp [hp,hh,not_le.mpr hh]
  · simp [hh,le_of_not_gt hh]

/-- One normalized difference test is equivalent to critical-line
density one. Neither simple roots nor a bound on crowded rows is assumed. -/
theorem criticalDensity_iff_separated (K : ∀ T, OrdinateAverager T) :
    Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun T : ℝ => (K T).separated 0 / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  let n := fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)
  let a := fun T : ℝ => strictTail T 0 / (Ncount 0 T : ℝ)
  let b := fun T : ℝ => (K T).separated 0 / (Ncount 0 T : ℝ)
  have hp : ∀ᶠ T in atTop, a T + n T = 1 := by
    filter_upwards [eventually_count_pos] with T ht
    dsimp only [a,n]
    rw [← add_div, strictTail_zero_add_onLineCount, div_self (Nat.cast_pos.mpr ht).ne']
  have hb (T : ℝ) : 0 ≤ a T ∧ a T ≤ 2 * b T ∧ b T ≤ 2 * a T := by
    obtain ⟨h₁,h₂⟩ := (K T).separated_bounds 0
    rw [mul_zero] at h₁
    dsimp only [a,b]
    rw [← mul_div_assoc,← mul_div_assoc]
    exact ⟨div_nonneg (strictTail_nonneg _ _) (Nat.cast_nonneg _),
      div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg _),
      div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg _)⟩
  change Tendsto n atTop (𝓝 1) ↔ Tendsto b atTop (𝓝 0)
  constructor
  · intro hn
    have ha : Tendsto a atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1:ℝ))).sub hn
      rw [sub_self] at h
      apply h.congr'
      filter_upwards [hp] with T ht
      linarith only [ht]
    have h := ha.const_mul (2:ℝ)
    rw [mul_zero] at h
    exact squeeze_zero (fun T => by linarith only [(hb T).1,(hb T).2.1])
      (fun T => (hb T).2.2) h
  · intro h
    have h' := h.const_mul (2:ℝ)
    rw [mul_zero] at h'
    have ha : Tendsto a atTop (𝓝 0) :=
      squeeze_zero (fun T => (hb T).1) (fun T => (hb T).2.1) h'
    have hn := (tendsto_const_nhds (x := (1:ℝ))).sub ha
    rw [sub_zero] at hn
    apply hn.congr'
    filter_upwards [hp] with T ht
    linarith only [ht]

theorem criticalDensity_iff_innerPairs (K : ∀ T, OrdinateAverager T)
    (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun T : ℝ => (K T).innerPairs (inghamDensityBandEdge T (g T) - 1/2) /
        (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  let d := fun T => inghamDensityBandEdge T (g T) - 1/2
  have hd : ∀ᶠ T : ℝ in atTop, 0 ≤ d T := by
    filter_upwards [hg.eventually_ge_atTop 0,Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with T ht hl
    dsimp only [d,inghamDensityBandEdge]
    rw [add_sub_cancel_left]
    exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hl))
      (mul_nonneg (by norm_num) ht)) (zero_le_one.trans hl)
  obtain ⟨C,_,hC⟩ := separated_ingham
  have he : Tendsto (fun T => (K T).separated (d T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
    have hz : Tendsto (fun T => C * Real.exp (-(g T))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul C
    apply squeeze_zero' _ _ hz
    · exact Eventually.of_forall fun T => div_nonneg (by
        linarith only [strictTail_nonneg T (2*d T), ((K T).separated_bounds (d T)).1])
        (Nat.cast_nonneg _)
    · filter_upwards [hC,hg.eventually_ge_atTop 0] with T ht h
      exact ht (K T) _ h
  rw [criticalDensity_iff_separated K]
  constructor
  · intro h
    have hx := h.sub he
    rw [sub_zero] at hx
    apply hx.congr'
    filter_upwards [hd] with T ht
    change (K T).separated 0 / (Ncount 0 T : ℝ) - (K T).separated (d T) /
      (Ncount 0 T : ℝ) = (K T).innerPairs (d T) / (Ncount 0 T : ℝ)
    rw [← (K T).innerPairs_split ht,add_div,add_sub_cancel_right]
  · intro h
    have hx := h.add he
    rw [add_zero] at hx
    apply hx.congr'
    filter_upwards [hd] with T ht
    change (K T).innerPairs (d T) / (Ncount 0 T : ℝ) + (K T).separated (d T) /
      (Ncount 0 T : ℝ) = (K T).separated 0 / (Ncount 0 T : ℝ)
    rw [← add_div, (K T).innerPairs_split ht]

#print axioms sameHeight_diagonal
#print axioms criticalDensity_iff_innerPairs

end RiemannResearch.Analysis.ActualZeroOrdinate.OrdinateAverager
