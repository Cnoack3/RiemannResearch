/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ReciprocalWeightedZeroSums
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.SuzukiTailMass
import RiemannResearch.Analysis.SuzukiPotential
import RiemannResearch.Analysis.SuzukiInitialValues
import RiemannResearch.Analysis.SuzukiProbeDensity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The common-zero product on the imaginary axis

Suzuki, https://arxiv.org/html/2612.17242v1, (1.15), Theorem 4.4 and
the proof of Theorem 7.2 motivate the product and the limiting condition.
The product uses actual zeros, each with exponent one less than its
analytic multiplicity. Its convergence and the explicit tail bound
do not require RH. Identification with the canonical system under RH
is a separate input, not a consequence of product convergence.
-/

set_option autoImplicit false
noncomputable section
namespace RiemannResearch.Analysis.SuzukiTailMass

open Real Filter MeasureTheory Set Zeta23 ActualZeroOrdinate ReciprocalWeightedZeros
open scoped Topology

/-- Divide the logarithmic excess among the m labeled copies of each zero. -/
def copyLog (Y : ℝ) (c : PositiveCopies) : ℝ :=
  ((↑(zeroMult c.1.1 - 1) : ℝ) / (zeroMult c.1.1 : ℝ)) * log (1 + Y^2 / height c^2)

theorem copyLog_bounds (Y : ℝ) (c : PositiveCopies) :
    0 ≤ copyLog Y c ∧ copyLog Y c ≤ Y^2 * weight c := by
  have hu : 1 ≤ 1 + Y^2 / height c^2 := le_add_of_nonneg_right (by positivity)
  have hl := log_nonneg hu
  unfold copyLog
  refine ⟨mul_nonneg (by positivity) hl, ?_⟩
  have hm : (↑(zeroMult c.1.1 - 1) : ℝ) / (zeroMult c.1.1 : ℝ) ≤ 1 := by
    have hp : 0 < zeroMult c.1.1 := lt_of_le_of_lt (Nat.zero_le _) c.2.isLt
    rw [div_le_one (by exact_mod_cast hp)]
    exact_mod_cast Nat.sub_le (zeroMult c.1.1) 1
  apply (mul_le_of_le_one_left hl hm).trans
  unfold weight
  rw [← mul_div_assoc, mul_one]
  linarith only [log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hu)]

theorem copyLog_summable (Y : ℝ) : Summable (copyLog Y) :=
  Summable.of_nonneg_of_le (fun c => (copyLog_bounds Y c).1)
    (fun c => (copyLog_bounds Y c).2) (weight_summable.mul_left (Y^2))

theorem copyLog_cutoff (H Y : ℝ) :
    ∑ c ∈ through H, copyLog Y c = log (repeatedProduct H Y) := by
  let f := fun z : ℂ => ((↑(zeroMult z - 1) : ℝ) / (zeroMult z : ℝ)) *
    log (1 + Y^2 / z.im^2)
  change (∑ c ∈ through H, f c.1.1) = _
  rw [sum_through, realSum, repeatedProduct, Real.log_prod (fun _ _ => by positivity)]
  refine Finset.sum_congr rfl ?_
  intro z hz
  have hm : (zeroMult z : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos hz).ne'
  unfold f
  rw [Real.log_pow]
  field_simp

def commonProduct (Y : ℝ) : ℝ := exp (∑' c, copyLog Y c)

theorem repeated_pos (H Y : ℝ) : 0 < repeatedProduct H Y :=
  Finset.prod_pos fun _ _ => by positivity

theorem repeated_tendsto (Y : ℝ) :
    Tendsto (fun H => repeatedProduct H Y) atTop (𝓝 (commonProduct Y)) := by
  have hl : Tendsto (fun s : Finset PositiveCopies => ∑ c ∈ s, copyLog Y c)
      atTop (𝓝 (∑' c, copyLog Y c)) := (copyLog_summable Y).hasSum
  have h := hl.comp tendsto_through
  have he := (Real.continuous_exp.tendsto _).comp h
  simpa only [Function.comp_def, copyLog_cutoff, Real.exp_log (repeated_pos _ _),
    commonProduct] using he

theorem common_log_split (H Y : ℝ) :
    log (commonProduct Y) = log (repeatedProduct H Y) +
      ∑' c, if H < height c then copyLog Y c else 0 := by
  rw [commonProduct, log_exp, partition_sum (copyLog_summable Y) H, copyLog_cutoff]

theorem common_log_bounds (H Y : ℝ) :
    0 ≤ log (commonProduct Y) - log (repeatedProduct H Y) ∧
    log (commonProduct Y) - log (repeatedProduct H Y) ≤ Y^2 * tailMass H := by
  rw [common_log_split, add_sub_cancel_left]
  constructor
  · exact tsum_nonneg fun c => by split <;> first | exact (copyLog_bounds Y c).1 | exact le_rfl
  have h1 : Summable (fun c => if H < height c then copyLog Y c else 0) := by
    refine ((copyLog_summable Y).indicator {c | H < height c}).congr (fun c => ?_)
    by_cases hc : H < height c <;> simp [Set.indicator, hc]
  have h2 : Summable (fun c => if H < height c then weight c else 0) := by
    refine (weight_summable.indicator {c | H < height c}).congr (fun c => ?_)
    by_cases hc : H < height c <;> simp [Set.indicator, hc]
  unfold tailMass
  rw [← tsum_mul_left]
  refine h1.tsum_le_tsum (fun c => ?_) (h2.mul_left (Y^2))
  split
  · exact (copyLog_bounds Y c).2
  · simp

theorem common_log_uniform :
    ∀ᶠ H : ℝ in atTop, ∀ Y : ℝ,
      log (commonProduct Y) - log (repeatedProduct H Y) ≤
        Y^2 * (2 * (log H + 1) / H) := by
  filter_upwards [eventually_tailMass_le] with H h Y
  exact (common_log_bounds H Y).2.trans (mul_le_mul_of_nonneg_left h (sq_nonneg Y))

theorem repeated_le_common (H Y : ℝ) : repeatedProduct H Y ≤ commonProduct Y :=
  (log_le_log_iff (repeated_pos H Y) (exp_pos _)).mp (sub_nonneg.mp (common_log_bounds H Y).1)

/-- Normalized components at a fixed spectral parameter Y = exp T, with
the limiting identification kept separate from the equations. -/
structure PositiveRay (T : ℝ) (c d γ : ℝ → ℝ) : Prop where
  leftAC : ∀ U : ℝ, 0 ≤ U → AbsolutelyContinuousOnInterval c 0 U
  rightAC : ∀ U : ℝ, 0 ≤ U → AbsolutelyContinuousOnInterval d 0 U
  pos : ∀ t : ℝ, 0 ≤ t → 0 < c t ∧ 0 < d t
  equations : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 < γ t ∧
    HasDerivAt c (-exp T * γ t * d t) t ∧ HasDerivAt d (-exp T / γ t * c t) t

variable {T : ℝ} {c d γ : ℝ → ℝ}

theorem PositiveRay.restrict (h : PositiveRay T c d γ) (ht : 0 ≤ T) :
    PositiveFlow T c d γ := by
  refine ⟨h.leftAC T ht,h.rightAC T ht,fun t hx => h.pos t hx.1,?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
    h.equations] with t he
  exact he.2

theorem PositiveRay.decreasing (h : PositiveRay T c d γ) : AntitoneOn c (Ici 0) := by
  intro u hu v hv huv
  have hac : AbsolutelyContinuousOnInterval c u v := by
    apply (h.leftAC v hv).mono
    rw [uIcc_of_le huv, uIcc_of_le hv]
    exact Icc_subset_Icc hu le_rfl
  apply sub_nonpos.mp
  rw [← hac.integral_deriv_eq_sub, intervalIntegral.integral_of_le huv]
  apply integral_nonpos_of_ae
  have hs : Ioc u v ⊆ Ioi (0 : ℝ) := fun _ hx => lt_of_le_of_lt hu hx.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono hs le_rfl) h.equations] with t hm he
  change deriv c t ≤ 0
  rw [he.2.1.deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos T).le) he.1.le)
    (h.pos t (le_trans hu hm.1.le)).2.le

theorem PositiveRay.compare (h : PositiveRay T c d γ)
    (hl : Tendsto c atTop (𝓝 (commonProduct (exp T)))) (H : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    repeatedProduct H (exp T) ≤ c u := by
  apply (repeated_le_common H _).trans
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop u] with v hv
  exact h.decreasing hu (hu.trans hv) hv

theorem ray_collision_floor {K X b H : ℝ} {N : ℕ} {ρ : ℂ} {γ : ℝ → ℝ}
    (hb : 0 < b) (hK : 8 * π ≤ K) (hx : K + N ≤ X)
    (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (tests : ∀ i : ℕ, i < N → ∃ c d : ℝ → ℝ,
      PositiveRay (K+i) c d γ ∧
      Tendsto c atTop (𝓝 (commonProduct (exp (K+i)))) ∧
      c 0 = normalizedXi b (exp (K+i) + 1/2) ∧
      d 0 = deriv (normalizedXi b) (exp (K+i) + 1/2))
    (hg : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 X), 0 < γ t)
    (hγ : IntegrableOn γ (Ioc 0 X))
    (hinv : IntegrableOn (fun t => (γ t)⁻¹) (Ioc 0 X)) :
    exp (-(4 * (max 0 (xiBudget b + log (ρ.im ^ 2)) + 1))) / 20 *
      (log (K+N) - log K) ≤
      ∫ t in Set.Ioc 0 X, γ t * exp (-probeModel (4 * π) t - t) := by
  refine positive_flow_collision_floor hb hK hx hρ hm ?_ hg hγ hinv
  intro i hi
  obtain ⟨c,d,hs,hl,hc,hd⟩ := tests i hi
  have ht : 0 ≤ K + i := by linarith [Nat.cast_nonneg (α := ℝ) i, Real.pi_gt_three]
  exact ⟨c,d,hs.restrict ht,hs.compare hl H ht,hc,hd⟩

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.copyLog_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms copyLog_bounds

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.copyLog_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms copyLog_summable

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.copyLog_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms copyLog_cutoff

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.repeated_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms repeated_tendsto

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.common_log_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms common_log_split

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.common_log_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms common_log_bounds

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.common_log_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms common_log_uniform

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.repeated_le_common' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms repeated_le_common

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.PositiveRay.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PositiveRay.restrict

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.PositiveRay.decreasing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PositiveRay.decreasing

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.PositiveRay.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PositiveRay.compare

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.ray_collision_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ray_collision_floor

end RiemannResearch.Analysis.SuzukiTailMass
