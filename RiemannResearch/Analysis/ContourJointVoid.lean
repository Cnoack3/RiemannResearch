import RiemannResearch.Analysis.ContourWindowExclusion
import RiemannResearch.Analysis.DyadicSineFirstIntensity
import RiemannResearch.Probability.JointVoidGrid
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Joint exclusion tests for actual zeta occurrences

Source: the DPP Atlas, “Exact signed contour target”. The windows can
overlap, each can have its own count threshold and all occurrence labels
are retained. The signed contour uses cutoff two on its right edge.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ContourWindowExclusion
open ActualZeroOrdinate AnchoredPrimeStopLoss MontgomeryPositiveGap
open RiemannResearch.Probability.JointVoidGrid

variable {ι : Type*}

theorem joint_enclosed_counts (s : Finset ι) (k : ι → ℕ) (a b r : ι → ℝ)
    (ha : ∀ i ∈ s, 1 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i)
    (hr : ∀ i ∈ s, |r i - reading (a i) (b i)| ≤ 1/6) :
    (∏ i ∈ s, (1 - spread (r i - k i))) = jointEmpty s (fun i => Ncount (a i) (b i) - k i) := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [test_of_enclosure (ha i hi) (hab i hi) (hr i hi) (k i)]
  by_cases hk : k i < Ncount (a i) (b i)
  · simp [hk, emptyCell, Nat.ne_of_gt (Nat.sub_pos_of_lt hk)]
  · simp [hk, emptyCell, Nat.sub_eq_zero_of_le (le_of_not_gt hk)]

open scoped Classical in
theorem joint_contour_indicator (s : Finset ι) (k : ι → ℕ) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 1 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) :
    (∏ i ∈ s, (1 - test (k i) (a i) (b i))) =
      if ∀ i ∈ s, Ncount (a i) (b i) ≤ k i then 1 else 0 := by
  classical
  unfold test
  rw [joint_enclosed_counts s k a b (fun i => reading (a i) (b i)) ha hab (fun _ _ => by norm_num)]
  rw [jointEmpty_eq_indicator]
  simp only [Nat.sub_eq_zero_iff_le]

/-- Uniform height in the dyadic interval. A joint hole means every
specified half-open window contains zero occurrence labels. -/
def dyadicJointHole (T : ℝ) (s : Finset ι) (a b : ι → ℝ) : ℝ :=
  T⁻¹ * ∫ t in Icc T (2*T), jointEmpty s (fun i =>
    Ncount (t + a i / unfoldingScale T) (t + b i / unfoldingScale T))

theorem dyadic_joint_hole_signed (s : Finset ι) (a b : ι → ℝ) (hab : ∀ i ∈ s, a i ≤ b i) :
    ∀ᶠ T : ℝ in atTop, dyadicJointHole T s a b =
      T⁻¹ * ∫ t in Icc T (2*T), ∏ i ∈ s, (1-test 0
        (t + a i / unfoldingScale T) (t + b i / unfoldingScale T)) := by
  classical
  let R := ∑ i ∈ s, |a i|
  have hscale : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  filter_upwards [eventually_ge_atTop (1+R), hscale.eventually_ge_atTop 1] with T hT hL
  have hpos : 0 < unfoldingScale T := zero_lt_one.trans_le hL
  unfold dyadicJointHole
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Icc T (2*T)))] with t ht
  have ha (i : ι) (hi : i ∈ s) : 1 ≤ t + a i / unfoldingScale T := by
    have hR : |a i| ≤ R := Finset.single_le_sum (fun j _ => abs_nonneg (a j)) hi
    have hdiv : |a i / unfoldingScale T| ≤ |a i| := by
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (abs_nonneg (a i))
    have he := neg_abs_le (a i / unfoldingScale T)
    linarith [ht.1]
  have hab' (i : ι) (hi : i ∈ s) : t + a i / unfoldingScale T ≤ t + b i / unfoldingScale T :=
    add_le_add_right (div_le_div_of_nonneg_right (hab i hi) hpos.le) _
  symm
  simpa only [test, Nat.cast_zero, sub_zero, Nat.sub_zero] using
    joint_enclosed_counts s (fun _ => 0) (fun i => t + a i / unfoldingScale T)
      (fun i => t + b i / unfoldingScale T)
      (fun i => reading (t + a i / unfoldingScale T) (t + b i / unfoldingScale T))
      ha hab' (fun _ _ => by norm_num)

end RiemannResearch.Analysis.ContourWindowExclusion
