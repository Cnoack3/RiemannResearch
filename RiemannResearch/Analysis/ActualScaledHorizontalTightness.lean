/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergMicroscopicBands
import RiemannResearch.Analysis.ActualMicroscopicHorizontalConcentration

/-! # Tightness of the occurrence-sampled horizontal mark

For the actual cumulative zero sample the strict event is
`u < log T * |Re ρ - 1/2|`. Ford–Zaharescu, Lemma 2
(https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=7), supplies
the classical analytic density estimate at slope 1/4. The implications here
separate that input from mere tightness and from the stronger assertion of
concentration at zero. All counts include analytic multiplicity.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Probability of exceeding u in units of inverse log-height, for T > 1
with a nonempty cumulative sample. We use the existing finite-count convention
at empty heights. -/
def scaledHorizontalTail (T u : ℝ) : ℝ :=
  strictTail T (u / Real.log T) / (Ncount 0 T : ℝ)

theorem scaledHorizontalTail_eq_copies {T : ℝ} (hT : 1 < T) (u : ℝ) :
    scaledHorizontalTail T u =
      (∑ c : Copies T, if u < Real.log T * |c.1.1.re-1/2| then (1:ℝ) else 0) /
        (Ncount 0 T : ℝ) := by
  rw [scaledHorizontalTail, strictTail_eq_realSum, realSum_eq_copies]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  simp only [div_lt_iff₀ (Real.log_pos hT), mul_comm (Real.log T)]

theorem scaledHorizontalTail_antitone {T : ℝ} (hT : 1 < T) :
    Antitone (scaledHorizontalTail T) := by
  intro u v huv
  rw [scaledHorizontalTail_eq_copies hT, scaledHorizontalTail_eq_copies hT]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro c _
  by_cases h : v < Real.log T * |c.1.1.re-1/2|
  · simp only [if_pos h, if_pos (huv.trans_lt h), le_refl]
  · rw [if_neg h]
    split_ifs <;> norm_num

/-- One constant and height threshold work simultaneously for all u ≥ 0.
Reflection accounts for the factor two. -/
theorem scaledHorizontalTail_exponential {a : ℝ} (h : UniformSelbergDensity a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, 0 ≤ u →
      scaledHorizontalTail T u ≤ C * Real.exp (-(a*u)) := by
  obtain ⟨K,hK,hinc⟩ := h.inclusive_microscopic_tail
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [hinc, eventually_gt_atTop (1:ℝ)] with T hT ht u hu
  have hL := Real.log_pos ht
  have hh := div_le_div_of_nonneg_right
    (strictTail_le_twice_inclusive T (u/Real.log T) (div_nonneg hu hL.le))
    (Nat.cast_nonneg (Ncount 0 T) : 0 ≤ (Ncount 0 T : ℝ))
  calc
    scaledHorizontalTail T u ≤ _ := hh
    _ = 2 * (rightInclusiveCount T (1/2 + u/Real.log T) / (Ncount 0 T : ℝ)) := by ring
    _ ≤ 2 * (K * Real.exp (-(a*u))) := mul_le_mul_of_nonneg_left (hT u hu) (by norm_num)
    _ = _ := by ring

/-- Tightness allows choosing the microscopic width after the probability
tolerance and before the height threshold. -/
def ScaledHorizontalTight : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ T : ℝ in atTop, scaledHorizontalTail T M < ε

theorem scaledHorizontalTight_of_density {a : ℝ} (ha : 0 < a) (hd : UniformSelbergDensity a) :
    ScaledHorizontalTight := by
  obtain ⟨C, hC, htail⟩ := scaledHorizontalTail_exponential hd
  intro ε hε
  have hz : Tendsto (fun M : ℝ => C * Real.exp (-(a*M))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).const_mul C
  obtain ⟨M,hM,hsmall⟩ := ((eventually_ge_atTop (0:ℝ)).and (hz.eventually_lt_const hε)).exists
  exact ⟨M,hM,htail.mono fun T h => (h M hM).trans_lt hsmall⟩

/-- A bounded first moment is a separate sufficient condition. It requires
neither uniform exponential tails nor decay of the scaled mean to zero. -/
theorem scaledHorizontalTight_of_firstMoment {B : ℝ}
    (hB : ∀ᶠ T : ℝ in atTop, displacementMoment T 1 * Real.log T ≤ B) :
    ScaledHorizontalTight := by
  intro ε hε
  let M := (|B|+1)/ε
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M,hM.le,?_⟩
  filter_upwards [hB,eventually_gt_atTop (1:ℝ)] with T hb hT
  have h := (microscopic_moment_tail_sandwich (T:=T) (δ:=M) (w:=1) hT hM (by norm_num) 1).1
  simp only [pow_one] at h
  change M * scaledHorizontalTail T M ≤ _ at h
  apply (mul_lt_mul_iff_right₀ hM).mp
  have he : M * ε = |B|+1 := div_mul_cancel₀ _ hε.ne'
  linarith only [h, hb, le_abs_self B, he]

/-- Every diverging scaled cutoff has negligible exterior mass under tightness. -/
theorem scaledHorizontalTail_moving_vanishes (ht : ScaledHorizontalTight)
    (w : ℝ → ℝ) (hw : Tendsto w atTop atTop) :
    Tendsto (fun T => scaledHorizontalTail T (w T)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,_,hM⟩ := ht ε hε
  filter_upwards [eventually_gt_atTop (1:ℝ),hw.eventually_ge_atTop M,hM] with T hT hW hP
  have hp : 0 ≤ scaledHorizontalTail T (w T) :=
    div_nonneg (strictTail_nonneg _ _) (Nat.cast_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  exact (scaledHorizontalTail_antitone hT hW).trans_lt hP

end RiemannResearch.Analysis.ActualZeroOrdinate
