/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic

/-!
# Exceptional frequencies sampled at all positive circle harmonics

For scales in a positive compact interval, each frequency can contribute only
through a proportional interval of harmonic indices. The resulting Lebesgue
bound is independent of the number of harmonics. Summable exceptional bulk
frequency sets therefore give simultaneous eventual avoidance at every harmonic.
The application to horizontal zeta corrections requires its analytic frequency
budget separately. The measure-theoretic last step is the first Borel–Cantelli lemma.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace RiemannResearch.Analysis.OrbitHarmonicSampling

private def speed (c : ℝ) (k : ℕ) : ℝ := c * ((k : ℝ) + 1)

private def band (c A B : ℝ) (k : ℕ) : Set ℝ :=
  Icc (speed c k * A) (speed c k * B)

private theorem speed_pos {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 < speed c k := by
  unfold speed
  positivity

private theorem finite_overlap {c A B : ℝ} (hc : 0 < c) (hA : 0 < A) (hAB : A ≤ B)
    (s : Finset ℕ) (v : ℝ) :
    ∑ k ∈ s, (band c A B k).indicator (fun _ : ℝ => ENNReal.ofReal (speed c k)⁻¹) v
      ≤ ENNReal.ofReal (B / (c * A)) := by
  classical
  let J := s.filter fun k => v ∈ band c A B k
  have heq : ∑ k ∈ s, (band c A B k).indicator
      (fun _ : ℝ => ENNReal.ofReal (speed c k)⁻¹) v =
      ∑ k ∈ J, ENNReal.ofReal (speed c k)⁻¹ := by
    simp [J, Finset.sum_filter, Set.indicator_apply]
  rw [heq]
  by_cases hJ : J.Nonempty
  · let m := J.max' hJ
    have hm : m ∈ J := Finset.max'_mem J hJ
    have hmv : speed c m * A ≤ v := (Finset.mem_filter.mp hm).2.1
    have hv : 0 < v := lt_of_lt_of_le (mul_pos (speed_pos hc m) hA) hmv
    have hcard : J.card ≤ m + 1 := by
      calc
        J.card ≤ (Finset.range (m + 1)).card := Finset.card_le_card (by
          intro k hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' J k hk)))
        _ = m + 1 := Finset.card_range _
    have hcv : (J.card : ℝ) * (c * A) ≤ v := by
      have h' : (J.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcard
      calc
        _ ≤ ((m : ℝ) + 1) * (c * A) := mul_le_mul_of_nonneg_right h' (mul_pos hc hA).le
        _ = speed c m * A := by unfold speed; ring
        _ ≤ v := hmv
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => (inv_pos.mpr (speed_pos hc k)).le)]
    apply ENNReal.ofReal_le_ofReal
    calc
      ∑ k ∈ J, (speed c k)⁻¹ ≤ ∑ k ∈ J, B / v := by
        apply Finset.sum_le_sum
        intro k hk
        have hkv : v ≤ speed c k * B := (Finset.mem_filter.mp hk).2.2
        rw [← one_div, div_le_div_iff₀ (speed_pos hc k) hv]
        linarith [mul_comm (speed c k) B]
      _ = (J.card : ℝ) * (B / v) := by simp
      _ ≤ B / (c * A) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hv (mul_pos hc hA)]
        calc
          _ = ((J.card : ℝ) * (c * A)) * B := by ring
          _ ≤ v * B := mul_le_mul_of_nonneg_right hcv (hA.le.trans hAB)
          _ = B * v := mul_comm _ _
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

/-- Scales whose positive harmonic lies in the exceptional frequency set. -/
def exceptionalScales (c A B : ℝ) (E : Set ℝ) : Set ℝ :=
  {α ∈ Icc A B | ∃ k : ℕ, c * ((k : ℝ) + 1) * α ∈ E}

/-- The measure cost is uniform over all positive harmonic indices. -/
theorem volume_exceptionalScales_le {c A B : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hAB : A ≤ B) {E : Set ℝ} (hE : MeasurableSet E) :
    volume (exceptionalScales c A B E) ≤ ENNReal.ofReal (B / (c * A)) * volume E := by
  classical
  let W (k : ℕ) (v : ℝ) : ℝ≥0∞ :=
    (E ∩ band c A B k).indicator (fun _ => ENNReal.ofReal (speed c k)⁻¹) v
  have hW (k : ℕ) : Measurable (W k) :=
    measurable_const.indicator (hE.inter measurableSet_Icc)
  have hμ (k : ℕ) : volume ((speed c k * ·) ⁻¹' (E ∩ band c A B k)) =
      ∫⁻ v, W k v := by
    rw [Real.volume_preimage_mul_left (speed_pos hc k).ne', abs_of_pos (inv_pos.mpr (speed_pos hc k))]
    exact (lintegral_indicator_const (hE.inter measurableSet_Icc) _).symm
  have hsub : exceptionalScales c A B E ⊆ ⋃ k : ℕ, (speed c k * ·) ⁻¹' (E ∩ band c A B k) := by
    intro α hα
    obtain ⟨hα, k, hk⟩ := hα
    apply mem_iUnion.mpr
    exact ⟨k, hk, mul_le_mul_of_nonneg_left hα.1 (speed_pos hc k).le,
      mul_le_mul_of_nonneg_left hα.2 (speed_pos hc k).le⟩
  calc
    _ ≤ _ := (measure_mono hsub).trans (measure_iUnion_le _)
    _ = ∑' k : ℕ, ∫⁻ v, W k v := tsum_congr hμ
    _ = ∫⁻ v, ∑' k : ℕ, W k v := (lintegral_tsum fun k => (hW k).aemeasurable).symm
    _ ≤ ∫⁻ v : ℝ, E.indicator (fun _ => ENNReal.ofReal (B / (c * A))) v := by
      apply lintegral_mono
      intro v
      change (∑' k : ℕ, W k v) ≤ E.indicator (fun _ => ENNReal.ofReal (B / (c * A))) v
      by_cases hv : v ∈ E
      · rw [Set.indicator_of_mem hv, ENNReal.tsum_eq_iSup_sum]
        apply iSup_le
        intro s
        simpa [W, Set.indicator_apply, hv] using finite_overlap hc hA hAB s v
      · simp [W, Set.indicator_apply, hv]
    _ = _ := lintegral_indicator_const hE _

/-- A summable dyadic exceptional frequency budget is enough for almost every
scale to avoid every positive harmonic simultaneously at every sufficiently large index. -/
theorem ae_eventually_all_harmonics {c A B : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hAB : A ≤ B) (E : ℕ → Set ℝ) (hE : ∀ j, MeasurableSet (E j))
    (hbudget : (∑' j, volume (E j)) ≠ ∞) :
    ∀ᵐ α : ℝ, α ∈ Icc A B → ∀ᶠ j in atTop, ∀ k : ℕ, c * ((k : ℝ) + 1) * α ∉ E j := by
  have hsum : (∑' j, volume (exceptionalScales c A B (E j))) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum fun j =>
      volume_exceptionalScales_le hc hA hAB (hE j))
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbudget
  filter_upwards [ae_eventually_notMem hsum] with α hα hI
  filter_upwards [hα] with j hj k hk
  exact hj ⟨hI, k, hk⟩

/-- Uniform convergence over the harmonics inside a moving band follows from
summable exceptional-frequency budgets at the countably many thresholds 1/(n+1). -/
theorem ae_uniform_harmonic_error {c A B : ℝ} (hc : 0 < c) (hA : 0 < A) (hAB : A ≤ B)
    (domain : ℕ → Set ℝ) (err : ℕ → ℝ → ℝ)
    (hmeas : ∀ n j : ℕ, MeasurableSet {v ∈ domain j | 1 / ((n : ℝ) + 1) ≤ err j v})
    (hbudget : ∀ n : ℕ, (∑' j, volume {v ∈ domain j | 1 / ((n : ℝ) + 1) ≤ err j v}) ≠ ∞) :
    ∀ᵐ α : ℝ, α ∈ Icc A B → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ k : ℕ,
      c * ((k : ℝ) + 1) * α ∈ domain j → err j (c * ((k : ℝ) + 1) * α) < ε := by
  let E (n j : ℕ) := {v ∈ domain j | 1 / ((n : ℝ) + 1) ≤ err j v}
  have h (n : ℕ) := ae_eventually_all_harmonics hc hA hAB (E n) (hmeas n) (hbudget n)
  filter_upwards [ae_all_iff.2 h] with α hα hI ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [hα n hI] with j hj k hk
  apply lt_trans _ hn
  exact lt_of_not_ge (fun hb => hj k ⟨hk, hb⟩)

end RiemannResearch.Analysis.OrbitHarmonicSampling
