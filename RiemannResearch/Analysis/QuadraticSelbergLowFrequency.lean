/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergFixedPrime
import RiemannResearch.Analysis.QuadraticSelbergExcess
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergHarmonic
import RiemannResearch.Analysis.QuadraticSelbergParseval
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.SelbergSharp
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The first sine lobe of the localized second von Mangoldt residual

The Mellin expansion bounds the late readings in absolute value by the
sum of their charges up to an arbitrarily small error. On the first
positive lobe of the sine, concavity supplies a positive lower bound
in terms of the second moment. This gives a one-sided test at a single
frequency, including an ordinary prime logarithm if its product with
the total charge is below π. The vanishing estimate remains a hypothesis.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open SelbergSharp

/-- The sine response of the actual residual at a real frequency. -/
def frequencyMean (t : ℝ) (M : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (M + 1), residual j * Real.sin (t * residual j)) /
    ((M + 1 : ℕ) : ℝ)

/-- Upper bounds on arbitrarily late prefixes, with no absolute value. -/
def LowCap (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ M : ℕ in atTop, frequencyMean t M ≤ ε

theorem totalCharge_nonneg : 0 ≤ totalCharge := tsum_nonneg charge_nonneg

theorem eventual_absolute_bound (rh : RiemannHypothesis) {B : ℝ} (hB : totalCharge < B) :
    ∀ᶠ j : ℕ in atTop, |residual j| < B := by
  have ht := (mellin_expansion rh).abs
  rw [abs_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hB))] with j hj
  have hg : |∑' i, cosTerm j i| ≤ totalCharge := by
    rw [← Real.norm_eq_abs]
    have hn := (summable_cosTerm j).norm
    refine (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum ?_ summable_charge)
    intro i
    simp only [cosTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (charge_nonneg i)]
    exact mul_le_of_le_one_right (charge_nonneg _) (Real.abs_cos_le_one _)
  have hu := abs_add_le (residual j - ∑' i, cosTerm j i) (∑' i, cosTerm j i)
  rw [sub_add_cancel] at hu
  linarith only [hu, hg, hj]

private theorem chord_nonnegative {x B t : ℝ} (hx : 0 ≤ x) (hxB : x ≤ B)
    (hB : 0 < B) (ht : 0 < t) (htB : t * B ≤ Real.pi) :
    Real.sin (t * B) / B * x ^ 2 ≤ x * Real.sin (t * x) := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show t * B ∈ Set.Icc 0 Real.pi from ⟨(mul_pos ht hB).le, htB⟩)
    (sub_nonneg.mpr ((div_le_one hB).mpr hxB)) (div_nonneg hx hB.le) (sub_add_cancel _ _)
  have he : x / B * (t * B) = t * x := by
    rw [mul_comm t B, ← mul_assoc, div_mul_cancel₀ _ hB.ne', mul_comm]
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add, he] at h
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h hx)

private theorem sine_chord {x B t : ℝ} (hx : |x| ≤ B) (hB : 0 < B)
    (ht : 0 < t) (htB : t * B ≤ Real.pi) :
    Real.sin (t * B) / B * x ^ 2 ≤ x * Real.sin (t * x) := by
  rcases le_total 0 x with hp | hn
  · exact chord_nonnegative hp ((le_abs_self x).trans hx) hB ht htB
  · rw [abs_of_nonpos hn] at hx
    simpa only [neg_sq, mul_neg, Real.sin_neg, neg_mul, neg_neg] using
      chord_nonnegative (neg_nonneg.mpr hn) hx hB ht htB

theorem frequency_upper {t : ℝ} (ht : 0 < t) (M : ℕ) :
    frequencyMean t M ≤ t * squareMean residual M := by
  unfold frequencyMean squareMean
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show t * residual j ^ 2 = residual j * (t * residual j) by ring]
  rcases le_total 0 (residual j) with hp | hn
  · exact mul_le_mul_of_nonneg_left (Real.sin_le (mul_nonneg ht.le hp)) hp
  · exact mul_le_mul_of_nonpos_left (Real.le_sin (mul_nonpos_of_nonneg_of_nonpos ht.le hn)) hn

/-- A finite initial segment can violate the pointwise sine chord.
Its entire contribution is included in a Cesàro error converging to zero. -/
theorem low_bounds (rh : RiemannHypothesis) {t B : ℝ}
    (ht : 0 < t) (hB : totalCharge < B) (htB : t * B ≤ Real.pi) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop,
      Real.sin (t * B) / B * energy - ε ≤ frequencyMean t M ∧
        frequencyMean t M ≤ t * energy + ε := by
  let c := Real.sin (t * B) / B
  let d := fun j => max (c * residual j ^ 2 - residual j * Real.sin (t * residual j)) 0
  have hd : Tendsto d atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventual_absolute_bound rh hB] with j hj
    exact (max_eq_right (sub_nonpos.mpr
      (sine_chord hj.le (totalCharge_nonneg.trans_lt hB) ht htB))).symm
  have hlow := ((energy_limit rh).const_mul c).sub (cesaro_zero hd)
  rw [sub_zero] at hlow
  filter_upwards [hlow.eventually (lt_mem_nhds (sub_lt_self _ hε)),
    ((energy_limit rh).const_mul t).eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))]
    with M hl hu
  refine ⟨hl.le.trans ?_, (frequency_upper ht M).trans hu⟩
  change c * squareMean residual M -
    (∑ j ∈ Finset.range (M + 1), d j) / ((M + 1 : ℕ) : ℝ) ≤ frequencyMean t M
  unfold squareMean frequencyMean
  rw [← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun j _ => ?_
  exact sub_le_comm.mp (le_max_left _ _)

private theorem nonneg_energy : 0 ≤ energy :=
  tsum_nonneg fun ρ => mul_nonneg (charge_nonneg _)
    ((div_nonneg (charge_nonneg ρ) (by norm_num)).trans (coefficient_lower ρ))

/-- The one-sided test is sharp throughout the open first lobe. -/
theorem low_iff_localized (rh : RiemannHypothesis) {t : ℝ} (ht : 0 < t)
    (hπ : t * totalCharge < Real.pi) :
    LowCap t ↔ DilationCap residual 0 := by
  rw [localized_iff_simple rh, ← energy_zero_iff]
  constructor
  · intro hcap
    obtain ⟨B, hB, hBt⟩ := exists_between
      ((lt_div_iff₀ ht).mpr ((mul_comm totalCharge t).trans_lt hπ))
    have hβ := totalCharge_nonneg.trans_lt hB
    have htB : t * B < Real.pi := (mul_comm t B).trans_lt ((lt_div_iff₀ ht).mp hBt)
    by_contra hne
    have he := lt_of_le_of_ne nonneg_energy (Ne.symm hne)
    let c := Real.sin (t * B) / B * energy
    have hc : 0 < c := mul_pos
      (div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos ht hβ) htB) hβ) he
    obtain ⟨M, hs, hl, _⟩ := ((hcap (c / 4) (by positivity)).and_eventually
      (low_bounds rh ht hB htB.le (show 0 < c / 4 by positivity))).exists
    change c - c / 4 ≤ frequencyMean t M at hl
    linarith only [hc, hs, hl]
  · intro he ε hε
    have h := (energy_limit rh).const_mul t
    rw [he, mul_zero] at h
    exact ((h.eventually (ge_mem_nhds hε)).mono fun M hM =>
      (frequency_upper ht M).trans hM).frequently

/-- This applies to an ordinary prime without changing its frequency whenever
the stated strict inequality on the total charge is available. -/
theorem log_iff_localized (rh : RiemannHypothesis) {p : ℕ} (hp : 1 < p)
    (hπ : Real.log (p : ℝ) * totalCharge < Real.pi) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ M : ℕ in atTop, sineResponse residual p M ≤ ε) ↔
      DilationCap residual 0 :=
  low_iff_localized rh (Real.log_pos (by exact_mod_cast hp : (1 : ℝ) < p)) hπ

private theorem log_two_range : 0 < Real.log 2 ∧ Real.log 2 < Real.pi := by
  refine ⟨Real.log_pos (by norm_num), ?_⟩
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), Real.pi_gt_three]

/-- A fixed rescaling of the logarithm of two which requires no upper
estimate for the total charge. The rescaling uses the zero sum. -/
theorem scaled_two_iff_localized (rh : RiemannHypothesis) :
    LowCap (Real.log 2 / (1 + totalCharge)) ↔ DilationCap residual 0 := by
  have hq := totalCharge_nonneg
  have hpos : 0 < 1 + totalCharge := by positivity
  have h := div_pos log_two_range.1 hpos
  apply low_iff_localized rh h
  refine lt_trans (mul_lt_mul_of_pos_left (show totalCharge < 1 + totalCharge by linarith) h) ?_
  rw [div_mul_cancel₀ _ hpos.ne']
  exact log_two_range.2

/-- A scale computed from the same finite arithmetic prefix as the sine
average. The added one avoids division by zero for a null prefix. -/
def prefixScale (M : ℕ) : ℝ :=
  1 + (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun j => |residual j|)

private theorem reading_le_scale {M j : ℕ} (hj : j ∈ Finset.range (M + 1)) :
    |residual j| ≤ prefixScale M - 1 := by
  rw [prefixScale, add_sub_cancel_left]
  exact Finset.le_sup' (fun i => |residual i|) hj

theorem prefixScale_one (M : ℕ) : 1 ≤ prefixScale M := by
  have h := reading_le_scale (M := M) (j := 0) (Finset.mem_range.mpr (Nat.succ_pos _))
  exact sub_nonneg.mp ((abs_nonneg _).trans h)

/-- A single statistic, evaluated from a finite list of arithmetic readings. -/
def scaledTwo (M : ℕ) : ℝ := frequencyMean (Real.log 2 / prefixScale M) M

/-- Both inequalities hold at every length. The scale on the left retains
the size of the actual prefix. -/
theorem scaledTwo_bounds (M : ℕ) :
    Real.sin (Real.log 2) / prefixScale M * squareMean residual M ≤ scaledTwo M ∧
      scaledTwo M ≤ Real.log 2 * squareMean residual M := by
  have h1 := prefixScale_one M
  have hs := zero_lt_one.trans_le h1
  have ht := div_pos log_two_range.1 hs
  have hid := div_mul_cancel₀ (Real.log 2) hs.ne'
  constructor
  · unfold squareMean scaledTwo frequencyMean
    rw [← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun j hj => ?_
    have hx : |residual j| ≤ prefixScale M :=
      (reading_le_scale hj).trans (sub_le_self _ zero_le_one)
    have hc := sine_chord hx hs ht (hid.trans_le log_two_range.2.le)
    rw [hid] at hc
    exact hc
  · refine (frequency_upper ht M).trans ?_
    have hn : 0 ≤ squareMean residual M := by unfold squareMean; positivity
    exact mul_le_mul_of_nonneg_right (div_le_self log_two_range.1.le h1) hn

/-- RH supplies a uniform finite bound for the scale, so a single
one-sided arithmetic condition detects every positive energy. -/
theorem scaledTwo_iff_localized (rh : RiemannHypothesis) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ M : ℕ in atTop, scaledTwo M ≤ ε) ↔
      DilationCap residual 0 := by
  rw [localized_iff_simple rh, ← energy_zero_iff]
  constructor
  · intro hcap
    by_contra hne
    have he := lt_of_le_of_ne nonneg_energy (Ne.symm hne)
    obtain ⟨B, hb⟩ := residual_bounded rh
    have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
    have hs := Real.sin_pos_of_pos_of_lt_pi log_two_range.1 log_two_range.2
    let c := Real.sin (Real.log 2) / (1 + B)
    have hc : 0 < c := div_pos hs (by positivity)
    have hp := mul_pos hc he
    obtain ⟨M, hm, hl⟩ := ((hcap _ (half_pos hp)).and_eventually
      (((energy_limit rh).const_mul c).eventually (lt_mem_nhds (half_lt_self hp)))).exists
    have hscale : prefixScale M ≤ 1 + B := by
      unfold prefixScale
      exact add_le_add le_rfl (Finset.sup'_le _ _ fun j _ => hb j)
    have hcmp : c ≤ Real.sin (Real.log 2) / prefixScale M :=
      div_le_div_of_nonneg_left hs.le (zero_lt_one.trans_le (prefixScale_one M)) hscale
    have hn : 0 ≤ squareMean residual M := by unfold squareMean; positivity
    exact (not_lt_of_ge hm) (hl.trans_le
      ((mul_le_mul_of_nonneg_right hcmp hn).trans (scaledTwo_bounds M).1))
  · intro he ε hε
    have h := (energy_limit rh).const_mul (Real.log 2)
    rw [he, mul_zero] at h
    exact ((h.eventually (ge_mem_nhds hε)).mono fun M hM =>
      (scaledTwo_bounds M).2.trans hM).frequently

theorem simple_of_scaledTwo (rh : RiemannHypothesis)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ᶠ M : ℕ in atTop, scaledTwo M ≤ ε) :
    Simple :=
  simple_of_localized rh ((scaledTwo_iff_localized rh).mp hc)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.totalCharge_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms totalCharge_nonneg

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.eventual_absolute_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventual_absolute_bound

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.frequency_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frequency_upper

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.low_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms low_bounds

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.low_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms low_iff_localized

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.log_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_iff_localized

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.scaled_two_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaled_two_iff_localized

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.prefixScale_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prefixScale_one

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.scaledTwo_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaledTwo_bounds

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.scaledTwo_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaledTwo_iff_localized

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.simple_of_scaledTwo' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_scaledTwo

end RiemannResearch.Analysis.QuadraticSelbergWindow
