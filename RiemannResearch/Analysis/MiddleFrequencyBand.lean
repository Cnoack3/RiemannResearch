/-
Copyright (c) 2026 RiemannResearch contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing a signed triangular frequency band

The finite identities use the masks of `RH/MiddleMollifiedFrequencyBand.md`.
The two triangular moment estimates in that note enter the uniform transfer as
explicit hypotheses. Pair entries are real parts of the physical covariances.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.FrequencyBand

/-- The triangular Fourier multiplier of width `a`. -/
def triangle (a x : ℝ) : ℝ := max 0 (1 - |x| / a)

/-- The plateau has half the width of the outer support. -/
def flatTop (a x : ℝ) : ℝ := 2 * triangle a x - triangle (a / 2) x

private theorem triangle_inside {a x : ℝ} (ha : 0 < a) (hx : |x| ≤ a) :
    triangle a x = 1 - |x| / a :=
  max_eq_right (sub_nonneg.mpr ((div_le_one ha).2 hx))

private theorem triangle_outside {a x : ℝ} (ha : 0 < a) (hx : a ≤ |x|) :
    triangle a x = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div ha).2 hx))

theorem flatTop_eq_one {a x : ℝ} (ha : 0 < a) (hx : |x| ≤ a / 2) :
    flatTop a x = 1 := by
  rw [flatTop, triangle_inside ha (by linarith), triangle_inside (by linarith) hx]
  field_simp [ha.ne']
  ring

theorem flatTop_eq_zero {a x : ℝ} (ha : 0 < a) (hx : a ≤ |x|) :
    flatTop a x = 0 := by
  rw [flatTop, triangle_outside ha hx, triangle_outside (by linarith) (by linarith)]
  ring

theorem flatTop_mem_unit {a x : ℝ} (ha : 0 < a) :
    0 ≤ flatTop a x ∧ flatTop a x ≤ 1 := by
  by_cases h : |x| ≤ a / 2
  · rw [flatTop_eq_one ha h]
    exact ⟨zero_le_one, le_rfl⟩
  by_cases h' : a ≤ |x|
  · rw [flatTop_eq_zero ha h']
    exact ⟨le_rfl, zero_le_one⟩
  rw [flatTop, triangle_inside ha (le_of_not_ge h'),
    triangle_outside (by linarith) (le_of_not_ge h)]
  have hu : |x| / a ≤ 1 := (div_le_one ha).2 (le_of_not_ge h')
  have hl : 1 / 2 ≤ |x| / a := (le_div_iff₀ ha).2 (by linarith)
  constructor <;> linarith

variable {ι : Type*}

/-- Signed sum of the real parts of covariance entries under a frequency mask. -/
def pairSum (B : Finset ι) (freq : ι → ℝ) (cov : ι → ι → ℝ) (mask : ℝ → ℝ) : ℝ :=
  ∑ i ∈ B, ∑ j ∈ B, mask (freq i - freq j) * cov i j

theorem pairSum_flatTop (B : Finset ι) (freq : ι → ℝ) (cov : ι → ι → ℝ) (a : ℝ) :
    pairSum B freq cov (flatTop a) =
      2 * pairSum B freq cov (triangle a) - pairSum B freq cov (triangle (a / 2)) := by
  simp only [pairSum, flatTop, sub_mul, mul_assoc, Finset.mul_sum, Finset.sum_sub_distrib]

theorem pairSum_split (B : Finset ι) (freq : ι → ℝ) (cov : ι → ι → ℝ) (a : ℝ) :
    pairSum B freq cov (fun _ => 1) = pairSum B freq cov (flatTop a) +
      pairSum B freq cov (fun x => 1 - flatTop a x) := by
  simp only [pairSum, sub_mul, one_mul, Finset.sum_sub_distrib]
  ring

/-- On a packet of log-frequency diameter at most the plateau width, every
pair survives with exactly its original coefficient. -/
theorem pairSum_flatTop_eq_full_of_diameter (B : Finset ι) (freq : ι → ℝ)
    (cov : ι → ι → ℝ) {a : ℝ} (ha : 0 < a)
    (hB : ∀ i ∈ B, ∀ j ∈ B, |freq i - freq j| ≤ a / 2) :
    pairSum B freq cov (flatTop a) = pairSum B freq cov (fun _ => 1) := by
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [flatTop_eq_one ha (hB i hi j hj)]

/-- Two triangular budgets transfer a uniform one-sided bound in either
direction. Individual covariance entries may have either sign. -/
theorem uniform_full_iff_remaining (B : ℝ → Finset ι) (freq : ℝ → ι → ℝ)
    (cov : ℝ → ι → ι → ℝ) (a : ℝ → ℝ) {H U V : ℝ}
    (hwide : ∀ S ≥ H, |pairSum (B S) (freq S) (cov S) (triangle (a S))| ≤ U * S)
    (hnarrow : ∀ S ≥ H, |pairSum (B S) (freq S) (cov S) (triangle (a S / 2))| ≤ V * S) :
    (∃ K : ℝ, ∀ S ≥ H, pairSum (B S) (freq S) (cov S) (fun _ => 1) ≤ K * S) ↔
    (∃ K : ℝ, ∀ S ≥ H, pairSum (B S) (freq S) (cov S) (fun x => 1 - flatTop (a S) x)
      ≤ K * S) := by
  constructor <;> rintro ⟨K, hK⟩ <;> refine ⟨K + 2 * U + V, ?_⟩ <;> intro S hS
  all_goals
    obtain ⟨hw₁, hw₂⟩ := abs_le.mp (hwide S hS)
    obtain ⟨hn₁, hn₂⟩ := abs_le.mp (hnarrow S hS)
    have h := pairSum_split (B S) (freq S) (cov S) (a S)
    rw [pairSum_flatTop] at h
    linarith only [h, hK S hS, hw₁, hw₂, hn₁, hn₂]

variable {X : Type*} [MeasurableSpace X]

/-- The real covariance of two summands, including the weight and integration
measure. Taking the restriction of volume gives the physical height interval. -/
def covariance (μ : Measure X) (w : X → ℝ) (u : ι → X → ℂ) (i j : ι) : ℝ :=
  ∫ t, w t * (u i t * (starRingEnd ℂ) (u j t)).re ∂μ

/-- The complete finite sum of physical covariance entries is the weighted
square integral, with no assumption about the signs of individual pairs. -/
theorem weighted_square_eq_pairSum (B : Finset ι) (freq : ι → ℝ) (μ : Measure X)
    (w : X → ℝ) (u : ι → X → ℂ)
    (hint : ∀ i ∈ B, ∀ j ∈ B, Integrable (fun t => w t * (u i t * (starRingEnd ℂ) (u j t)).re) μ) :
    (∫ t, w t * ‖∑ i ∈ B, u i t‖ ^ 2 ∂μ) = pairSum B freq (covariance μ w u) (fun _ => 1) := by
  have hs (t : X) : ‖∑ i ∈ B, u i t‖ ^ 2 =
      ∑ i ∈ B, ∑ j ∈ B, (u i t * (starRingEnd ℂ) (u j t)).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
      apply Finset.sum_congr rfl <;> intro j hj <;> exact mul_comm _ _
  simp_rw [hs, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj => hint i hi j hj))]
  unfold pairSum covariance
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j hj => hint i hi j hj)]
  simp only [one_mul]

/-- A frequency packet inherits an upper bound for its actual squared
integral from the wide triangular upper budget and narrow triangular
nonnegativity. The width is used only for the exact plateau identity. -/
theorem packet_weighted_square_le (B : Finset ι) (freq : ι → ℝ) (μ : Measure X)
    (w : X → ℝ) (u : ι → X → ℂ) {a M : ℝ} (ha : 0 < a)
    (hB : ∀ i ∈ B, ∀ j ∈ B, |freq i - freq j| ≤ a / 2)
    (hint : ∀ i ∈ B, ∀ j ∈ B, Integrable (fun t => w t * (u i t * (starRingEnd ℂ) (u j t)).re) μ)
    (hwide : pairSum B freq (covariance μ w u) (triangle a) ≤ M)
    (hnarrow : 0 ≤ pairSum B freq (covariance μ w u) (triangle (a / 2))) :
    (∫ t, w t * ‖∑ i ∈ B, u i t‖ ^ 2 ∂μ) ≤ 2 * M := by
  rw [weighted_square_eq_pairSum B freq μ w u hint, ← pairSum_flatTop_eq_full_of_diameter
    B freq (covariance μ w u) ha hB, pairSum_flatTop]
  linarith

/-- Summing true packet energies over disjoint supports counts each
coefficient energy once. Covariances between packets are absent from the left. -/
theorem disjoint_packet_squares_le {κ : Type*} [DecidableEq ι]
    (packets : Finset κ) (B : κ → Finset ι) (hdisj : (packets : Set κ).PairwiseDisjoint B)
    (freq : ι → ℝ) (μ : Measure X) (w : X → ℝ) (u : ι → X → ℂ)
    (energy : ι → ℝ) {a M : ℝ} (ha : 0 < a)
    (hB : ∀ k ∈ packets, ∀ i ∈ B k, ∀ j ∈ B k, |freq i - freq j| ≤ a / 2)
    (hint : ∀ k ∈ packets, ∀ i ∈ B k, ∀ j ∈ B k,
      Integrable (fun t => w t * (u i t * (starRingEnd ℂ) (u j t)).re) μ)
    (hwide : ∀ k ∈ packets, pairSum (B k) freq (covariance μ w u) (triangle a)
      ≤ M * ∑ i ∈ B k, energy i)
    (hnarrow : ∀ k ∈ packets, 0 ≤ pairSum (B k) freq (covariance μ w u) (triangle (a / 2))) :
    (∑ k ∈ packets, ∫ t, w t * ‖∑ i ∈ B k, u i t‖ ^ 2 ∂μ) ≤
      2 * M * ∑ i ∈ packets.biUnion B, energy i := by
  calc
    _ ≤ ∑ k ∈ packets, 2 * (M * ∑ i ∈ B k, energy i) :=
      Finset.sum_le_sum (fun k hk => packet_weighted_square_le (B k) freq μ w u ha
        (hB k hk) (hint k hk) (hwide k hk) (hnarrow k hk))
    _ = _ := by rw [Finset.sum_biUnion hdisj]; simp only [← mul_assoc, Finset.mul_sum]

end RiemannResearch.Analysis.FrequencyBand
