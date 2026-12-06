/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.MontgomeryCauchyGram
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.MontgomeryFixedAnchorFejer
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.RH.ParetoHorizontalZeroBridge
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # A single weighted Fejér criterion for the actual Riemann hypothesis

The outer sum is over distinct positive-height complex zeros. Each anchor
has its full analytic order, and its whole complex-root diagonal is removed.
Both cutoffs grow with the same real parameter. The majorant uses only the
positive part of the existing reciprocal-square series. Its tail controls the
large anchors uniformly in the partner cutoff and the bandwidth. The finite
head retains the individual costs from the fixed-anchor theorem.

The weighted fixed-anchor argument was proposed on 5 December 2026.
The series limit uses Mathlib's counting-measure dominated convergence theorem
in `Mathlib.Analysis.Normed.Group.Tannery`.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryWeightedFejer
open ActualZeroOrdinate ActualZeroHorizontalEnergy ActualZeroCollisionCertificate
open MontgomeryFormFactor MontgomeryPoisson OrdinateCollisionCertificate
open MontgomeryFixedAnchorFejer RiemannResearch.RH.ParetoHorizontalZeroBridge

/-- Restrict the complete strip-zero index to its positive ordinates. -/
abbrev PositiveZero := {z : ActualZero // 0 < (z : ℂ).im}

abbrev point (z : PositiveZero) : ℂ := (z.1 : ℂ)

def reciprocalMass : ℝ := ∑' z : PositiveZero, ordinateInverseSquareTerm z.1

theorem positive_reciprocal_summable :
    Summable (fun z : PositiveZero => ordinateInverseSquareTerm z.1) :=
  ordinateInverseSquareTerm_summable.subtype _

theorem reciprocalMass_nonneg : 0 ≤ reciprocalMass :=
  tsum_nonneg fun z : PositiveZero => ordinateInverseSquareTerm_nonneg z.1

/-- Restricting to positive ordinates sharpens the complete-strip constant. -/
theorem reciprocalMass_le_complete : reciprocalMass ≤ ordinateInverseSquareSum :=
  Summable.tsum_subtype_le ordinateInverseSquareTerm
    {z : ActualZero | 0 < (z : ℂ).im} ordinateInverseSquareTerm_nonneg
    ordinateInverseSquareTerm_summable

private def liftCutoff (T : ℝ) : ↥(cutoff T) ↪ PositiveZero where
  toFun z := ⟨⟨z.1, (mem_cutoff.mp z.2).1⟩, (mem_cutoff.mp z.2).2.1⟩
  inj' _ _ h := Subtype.ext (congrArg point h)

private def anchors (T : ℝ) : Finset PositiveZero :=
  (Finset.univ : Finset ↥(cutoff T)).map (liftCutoff T)

private theorem mem_anchors {T : ℝ} {z : PositiveZero} :
    z ∈ anchors T ↔ (point z).im ≤ T := by
  classical
  constructor
  · intro hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact (mem_cutoff.mp i.2).2.2
  · intro hz
    let i : ↥(cutoff T) := ⟨point z, mem_cutoff.mpr ⟨z.1.2,z.2,hz⟩⟩
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem sum_anchors (T : ℝ) (f : ℂ → ℝ) :
    ∑ z ∈ anchors T, f (point z) = ∑ z ∈ cutoff T, f z := by
  classical
  rw [anchors, Finset.sum_map, ← Finset.sum_attach (cutoff T) f]
  rfl

private theorem prefix_reciprocal_le (T : ℝ) :
    realSum T (fun z => 1/(1+z.im^2)) ≤ reciprocalMass := by
  have hs := positive_reciprocal_summable.sum_le_tsum (anchors T)
    (fun z _ => ordinateInverseSquareTerm_nonneg z.1)
  change (∑ z ∈ anchors T, (zeroMult (point z) : ℝ)/(1+(point z).im^2)) ≤ reciprocalMass at hs
  rw [sum_anchors T (fun z => (zeroMult z : ℝ)/(1+z.im^2))] at hs
  simpa only [realSum, mul_one_div] using hs

theorem cauchy_sinc_le (a y B : ℝ) :
    cauchyWeight (a-y) * sincSquared B (a-y) ≤ 8*(1+a^2)/(1+y^2) := by
  have hs : sincSquared B (a-y) ≤ 1 := by
    unfold sincSquared
    simpa only [sq_abs, one_pow] using
      (sq_le_sq₀ (abs_nonneg (Real.sinc (B*(a-y)/2))) zero_le_one).mpr
        (Real.abs_sinc_le_one _)
  have hi : 1+y^2 ≤ 2*(1+a^2)*(1+(a-y)^2) := by
    nlinarith only [sq_nonneg (2*a-y), mul_nonneg (sq_nonneg a) (sq_nonneg (a-y))]
  apply (mul_le_of_le_one_right (by unfold cauchyWeight; positivity) hs).trans
  unfold cauchyWeight
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [hi, sq_nonneg a]

theorem order_le_heightMass {T : ℝ} {z : ℂ} (hz : z ∈ cutoff T) :
    (zeroMult z : ℝ) ≤ heightMass z.im := by
  classical
  obtain ⟨hv,hp,_⟩ := mem_cutoff.mp hz
  have hm : z ∈ cutoff z.im := mem_cutoff.mpr ⟨hv,hp,le_rfl⟩
  let f := fun y : ℂ => (zeroMult y : ℝ) * (if y.im = z.im then (1:ℝ) else 0)
  have h := Finset.single_le_sum (f := f)
    (fun y (_ : y ∈ cutoff z.im) => by dsimp [f]; split_ifs <;> positivity) hm
  change f z ≤ heightMass z.im at h
  simpa [f] using h

theorem excess_nonneg {T : ℝ} {z : ℂ} (hz : z ∈ cutoff T) (B : ℝ) :
    0 ≤ excess z T B := by
  rw [excess_eq (mem_cutoff.mp hz).2.2 B]
  exact add_nonneg (sub_nonneg.mpr (order_le_heightMass hz)) (remainder_nonneg _ _ _)

/-- Absolute row majorant, valid at every bandwidth. -/
theorem excess_le_reciprocal (z : ℂ) (T B : ℝ) :
    excess z T B ≤ 8*(1+z.im^2)*reciprocalMass := by
  let C := 8*(1+z.im^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  unfold excess
  apply (sub_le_self _ (Nat.cast_nonneg _)).trans
  calc
    _ ≤ realSum T (fun y => (1/(1+y.im^2))*C) := by
      apply realSum_mono
      intro y _
      simpa only [C, div_eq_mul_inv, one_mul, mul_comm] using cauchy_sinc_le z.im y.im B
    _ = realSum T (fun y => 1/(1+y.im^2)) * C := realSum_mul_const _ _ _
    _ ≤ reciprocalMass * C := mul_le_mul_of_nonneg_right (prefix_reciprocal_le T) hC
    _ = _ := mul_comm _ _

/-- Weight of one distinct anchor, including its analytic multiplicity. -/
def anchorWeight (z : ℂ) : ℝ := (zeroMult z : ℝ)/(1+z.im^2)^2

theorem anchorWeight_nonneg (z : ℂ) : 0 ≤ anchorWeight z := by
  unfold anchorWeight
  positivity

def weightedFejer (T : ℝ) : ℝ :=
  ∑ z ∈ cutoff T, anchorWeight z * excess z T (Real.log T)

def cutoffTerm (T : ℝ) (z : PositiveZero) : ℝ :=
  if (point z).im ≤ T then anchorWeight (point z) * excess (point z) T (Real.log T) else 0

def collisionTerm (z : PositiveZero) : ℝ :=
  anchorWeight (point z) * (heightMass (point z).im - zeroMult (point z))

def weightedLimit : ℝ := ∑' z : PositiveZero, collisionTerm z

def majorant (z : PositiveZero) : ℝ := (8*reciprocalMass)*ordinateInverseSquareTerm z.1

theorem majorant_summable : Summable majorant :=
  positive_reciprocal_summable.mul_left _

theorem point_mem_cutoff {T : ℝ} {z : PositiveZero} (h : (point z).im ≤ T) :
    point z ∈ cutoff T := mem_cutoff.mpr ⟨z.1.2,z.2,h⟩

theorem cutoffTerm_bounds (T : ℝ) (z : PositiveZero) :
    0 ≤ cutoffTerm T z ∧ cutoffTerm T z ≤ majorant z := by
  by_cases h : (point z).im ≤ T
  · rw [cutoffTerm, if_pos h]
    refine ⟨mul_nonneg (anchorWeight_nonneg _) (excess_nonneg (point_mem_cutoff h) _), ?_⟩
    calc
      _ ≤ anchorWeight (point z) * (8*(1+(point z).im^2)*reciprocalMass) :=
        mul_le_mul_of_nonneg_left (excess_le_reciprocal _ _ _) (anchorWeight_nonneg _)
      _ = majorant z := by
        unfold anchorWeight majorant ordinateInverseSquareTerm
        have hd : 0 < 1+(point z).im^2 := by positivity
        change (zeroMult (point z) : ℝ)/(1+(point z).im^2)^2 * _ =
          (8*reciprocalMass)*((zeroMult (point z) : ℝ)/(1+(point z).im^2))
        field_simp [hd.ne']
  · rw [cutoffTerm, if_neg h]
    exact ⟨le_rfl, mul_nonneg (mul_nonneg (by norm_num) reciprocalMass_nonneg)
      (ordinateInverseSquareTerm_nonneg z.1)⟩

theorem cutoffTerm_limit (z : PositiveZero) :
    Tendsto (fun T : ℝ => cutoffTerm T z) atTop (𝓝 (collisionTerm z)) := by
  apply ((excess_limit (point z)).const_mul (anchorWeight (point z))).congr'
  filter_upwards [eventually_ge_atTop (point z).im] with T hT
  simp [cutoffTerm,hT]

theorem collisionTerm_bounds (z : PositiveZero) :
    0 ≤ collisionTerm z ∧ collisionTerm z ≤ majorant z :=
  ⟨ge_of_tendsto (cutoffTerm_limit z) (Eventually.of_forall fun T => (cutoffTerm_bounds T z).1),
   le_of_tendsto (cutoffTerm_limit z) (Eventually.of_forall fun T => (cutoffTerm_bounds T z).2)⟩

theorem collisionTerm_summable : Summable collisionTerm :=
  Summable.of_nonneg_of_le (fun z => (collisionTerm_bounds z).1)
    (fun z => (collisionTerm_bounds z).2) majorant_summable

theorem weightedFejer_eq_tsum (T : ℝ) :
    weightedFejer T = ∑' z : PositiveZero, cutoffTerm T z := by
  classical
  rw [tsum_eq_sum (f := cutoffTerm T) (s := anchors T) (fun z hz => by
    simp only [cutoffTerm, if_neg (fun h => hz (mem_anchors.mpr h))])]
  rw [weightedFejer, ← sum_anchors T]
  apply Finset.sum_congr rfl
  intro z hz
  simp [cutoffTerm,mem_anchors.mp hz]

/-- Dominated convergence with simultaneous growing anchor and partner cutoffs. -/
theorem weightedFejer_limit : Tendsto weightedFejer atTop (𝓝 weightedLimit) := by
  have h := tendsto_tsum_of_dominated_convergence majorant_summable cutoffTerm_limit
    (Eventually.of_forall fun T z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cutoffTerm_bounds T z).1]
      exact (cutoffTerm_bounds T z).2)
  exact h.congr (fun T => (weightedFejer_eq_tsum T).symm)

/-- One fixed reflected pair contributes both directed cross terms at every
cutoff containing it, even if further zeros occupy the same ordinate. -/
theorem reflected_pair_le_weightedFejer {T : ℝ} {z : ℂ} (hz : z ∈ cutoff T)
    (hoff : z.re ≠ 1 / 2) : 2 * (zeroMult z : ℝ)^2/(1+z.im^2)^2 ≤ weightedFejer T := by
  classical
  have hn : z ≠ reflect z := by
    intro he
    have h := congrArg Complex.re he
    rw [reflect_re] at h
    exact hoff (by linarith)
  have hn' : (reflect z).re ≠ 1 / 2 := by rw [reflect_re]; intro h; exact hoff (by linarith)
  have hm := zetaSeam.mult_reflect z (mem_cutoff.mp hz).1
  let f := fun y : ℂ => anchorWeight y * excess y T (Real.log T)
  have hsub : ({z,reflect z} : Finset ℂ) ⊆ cutoff T := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hz, reflect_mem hz⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub
    (fun y hy _ => mul_nonneg (anchorWeight_nonneg _) (excess_nonneg hy _))
  change _ ≤ weightedFejer T at hs
  rw [Finset.sum_pair hn] at hs
  have h₁ := mul_le_mul_of_nonneg_left (excess_ge_order_of_off_line hz hoff (Real.log T))
    (anchorWeight_nonneg z)
  have h₂ := mul_le_mul_of_nonneg_left
    (excess_ge_order_of_off_line (reflect_mem hz) hn' (Real.log T))
    (anchorWeight_nonneg (reflect z))
  apply le_trans _ ((add_le_add h₁ h₂).trans hs)
  rw [anchorWeight, anchorWeight, reflect_im, hm]
  exact le_of_eq (by ring)

theorem reflected_pair_le_weightedLimit {z : ℂ} (hz : IsNontrivialZero z) (hp : 0 < z.im)
    (hoff : z.re ≠ 1 / 2) : 2 * (zeroMult z : ℝ)^2/(1+z.im^2)^2 ≤ weightedLimit := by
  apply ge_of_tendsto weightedFejer_limit
  filter_upwards [eventually_ge_atTop z.im] with T hT
  exact reflected_pair_le_weightedFejer (mem_cutoff.mpr ⟨hz,hp,hT⟩) hoff

theorem weightedLimit_eq_zero_iff_RH : weightedLimit = 0 ↔ RiemannHypothesis := by
  rw [← cofinal_fejer_critical_line_iff_RH, cofinal_fejer_critical_line_iff]
  constructor
  · intro h H z hz
    by_contra hoff
    have hv := reflected_pair_le_weightedLimit (mem_cutoff.mp hz).1 (mem_cutoff.mp hz).2.1 hoff
    have hm : 0 < (zeroMult z : ℝ) := Nat.cast_pos.mpr (multiplicity_pos hz)
    rw [h] at hv
    exact (not_lt_of_ge hv) (by positivity)
  · intro hall
    have he (z : PositiveZero) : collisionTerm z = 0 := by
      have hz := point_mem_cutoff (z := z) le_rfl
      simp [collisionTerm, heightMass_of_critical_prefix hz (hall _)]
    simp [weightedLimit,he]

/-- Scalar RH criterion without an occurrence normalization or a simplicity premise. -/
theorem weightedFejer_tendsto_zero_iff_RH :
    Tendsto weightedFejer atTop (𝓝 0) ↔ RiemannHypothesis := by
  constructor
  · intro h
    exact weightedLimit_eq_zero_iff_RH.mp (tendsto_nhds_unique weightedFejer_limit h)
  · intro h
    simpa only [weightedLimit_eq_zero_iff_RH.mpr h] using weightedFejer_limit

/-- Actual reciprocal-square mass of positive zeros strictly above H. -/
def tailTerm (H : ℝ) (z : PositiveZero) : ℝ :=
  if H < (point z).im then ordinateInverseSquareTerm z.1 else 0

def reciprocalTail (H : ℝ) : ℝ := ∑' z : PositiveZero, tailTerm H z

private theorem tailTerm_bounds (H : ℝ) (z : PositiveZero) :
    0 ≤ tailTerm H z ∧ tailTerm H z ≤ ordinateInverseSquareTerm z.1 := by
  unfold tailTerm
  split_ifs
  · exact ⟨ordinateInverseSquareTerm_nonneg _,le_rfl⟩
  · exact ⟨le_rfl,ordinateInverseSquareTerm_nonneg _⟩

theorem tailTerm_summable (H : ℝ) : Summable (tailTerm H) :=
  Summable.of_nonneg_of_le (fun z => (tailTerm_bounds H z).1)
    (fun z => (tailTerm_bounds H z).2) positive_reciprocal_summable

theorem reciprocalTail_nonneg (H : ℝ) : 0 ≤ reciprocalTail H :=
  tsum_nonneg fun z => (tailTerm_bounds H z).1

theorem reciprocalTail_tendsto_zero : Tendsto reciprocalTail atTop (𝓝 0) := by
  have h (z : PositiveZero) : Tendsto (fun H : ℝ => tailTerm H z) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (point z).im] with H hH
    simp [tailTerm, not_lt.mpr hH]
  change Tendsto (fun H : ℝ => ∑' z : PositiveZero, tailTerm H z) atTop (𝓝 0)
  simpa only [tsum_zero] using
    (tendsto_tsum_of_dominated_convergence positive_reciprocal_summable h
      (Eventually.of_forall fun H z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (tailTerm_bounds H z).1]
        exact (tailTerm_bounds H z).2))

/-- The exact omitted reciprocal mass is the full positive mass minus the
finite prefix. This equality also applies when H itself is a zero height. -/
theorem reciprocalTail_add_prefix (H : ℝ) :
    reciprocalTail H + (∑ z ∈ cutoff H, (zeroMult z : ℝ)/(1+z.im^2)) = reciprocalMass := by
  classical
  have hs := positive_reciprocal_summable.tsum_sub (tailTerm_summable H)
  change (∑' z : PositiveZero, (ordinateInverseSquareTerm z.1 - tailTerm H z)) =
    reciprocalMass - reciprocalTail H at hs
  rw [tsum_eq_sum (f := fun z : PositiveZero => ordinateInverseSquareTerm z.1 - tailTerm H z)
    (s := anchors H) (fun z hz => by
    have hh : H < (point z).im := lt_of_not_ge (fun h => hz (mem_anchors.mpr h))
    simp [tailTerm,hh])] at hs
  have he : (∑ z ∈ anchors H, (ordinateInverseSquareTerm z.1 - tailTerm H z)) =
      ∑ z ∈ cutoff H, (zeroMult z : ℝ)/(1+z.im^2) := by
    rw [← sum_anchors H (fun z => (zeroMult z : ℝ)/(1+z.im^2))]
    apply Finset.sum_congr rfl
    intro z hz
    simp [tailTerm,not_lt.mpr (mem_anchors.mp hz),ordinateInverseSquareTerm]
  linarith only [he,hs]

/-- Limit of the rows with anchors at or below H. -/
def prefixCollision (H : ℝ) : ℝ :=
  ∑ z ∈ cutoff H, anchorWeight z * (heightMass z.im - zeroMult z)

/-- Only the finitely many retained anchors require a local inverse-gap cost. -/
def prefixCost (H : ℝ) : ℝ := ∑ z ∈ cutoff H, anchorWeight z * cost z.im

def prefixRemainder (H T : ℝ) : ℝ :=
  ∑ z ∈ cutoff H, anchorWeight z * remainder z.im T (Real.log T)

def outerTail (H T : ℝ) : ℝ :=
  ∑ z ∈ cutoff T \ cutoff H, anchorWeight z * excess z T (Real.log T)

/-- Exact finite decomposition, including both nonnegative errors. -/
theorem weightedFejer_split {H T : ℝ} (hHT : H ≤ T) :
    weightedFejer T = prefixCollision H + prefixRemainder H T + outerTail H T := by
  classical
  let f := fun z : ℂ => anchorWeight z * excess z T (Real.log T)
  have he := Finset.sum_sdiff (f := f) (ActualZeroCoshMass.cutoff_subset_of_le hHT)
  have hh : ∑ z ∈ cutoff H, f z = prefixCollision H + prefixRemainder H T := by
    unfold prefixCollision prefixRemainder
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    dsimp only [f]
    rw [excess_eq ((mem_cutoff.mp hz).2.2.trans hHT), mul_add]
  change outerTail H T + (∑ z ∈ cutoff H, f z) = weightedFejer T at he
  rw [hh] at he
  linarith only [he]

theorem outerTail_bounds (H T : ℝ) :
    0 ≤ outerTail H T ∧ outerTail H T ≤ (8*reciprocalMass)*reciprocalTail H := by
  classical
  let f := fun z : ℂ => anchorWeight z * excess z T (Real.log T)
  have hp (z : ℂ) (hz : z ∈ cutoff T \ cutoff H) : 0 ≤ f z :=
    mul_nonneg (anchorWeight_nonneg _) (excess_nonneg (Finset.mem_sdiff.mp hz).1 _)
  refine ⟨Finset.sum_nonneg hp, ?_⟩
  have he : outerTail H T = ∑ z ∈ anchors T, if H < (point z).im then f (point z) else 0 := by
    rw [sum_anchors T (fun z => if H < z.im then f z else 0), ← Finset.sum_filter]
    have hset : (cutoff T).filter (fun z => H < z.im) = cutoff T \ cutoff H := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_sdiff,mem_cutoff, ← not_le]
      tauto
    rw [hset]
    rfl
  rw [he]
  calc
    _ ≤ ∑ z ∈ anchors T, (8*reciprocalMass)*tailTerm H z := by
      apply Finset.sum_le_sum
      intro z hz
      have h := (cutoffTerm_bounds T z).2
      rw [cutoffTerm, if_pos (mem_anchors.mp hz)] at h
      by_cases hh : H < (point z).im
      · simpa only [if_pos hh,tailTerm,majorant,f] using h
      · simp [hh,tailTerm]
    _ = (8*reciprocalMass) * ∑ z ∈ anchors T, tailTerm H z := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ((tailTerm_summable H).sum_le_tsum (anchors T)
      fun z _ => (tailTerm_bounds H z).1) (mul_nonneg (by norm_num) reciprocalMass_nonneg)

theorem prefixRemainder_bounds (H : ℝ) {T : ℝ} (ht : 1 < T) :
    0 ≤ prefixRemainder H T ∧ prefixRemainder H T ≤ prefixCost H/(Real.log T)^2 := by
  refine ⟨Finset.sum_nonneg fun z _ =>
    mul_nonneg (anchorWeight_nonneg _) (remainder_nonneg _ _ _), ?_⟩
  rw [prefixRemainder,prefixCost,Finset.sum_div]
  apply Finset.sum_le_sum
  intro z _
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left
    (remainder_bound z.im T (Real.log_pos ht)) (anchorWeight_nonneg z)

/-- Compare the growing observable with the fixed-height collision sum.
Only the finite head pays its own logarithmic resolution cost. -/
theorem weightedFejer_truncation {H T : ℝ} (hHT : H ≤ T) (ht : 1 < T) :
    0 ≤ weightedFejer T - prefixCollision H ∧
      weightedFejer T - prefixCollision H ≤
        prefixCost H/(Real.log T)^2 + (8*reciprocalMass)*reciprocalTail H := by
  rw [weightedFejer_split hHT]
  obtain ⟨ha,hb⟩ := prefixRemainder_bounds H ht
  obtain ⟨hc,hd⟩ := outerTail_bounds H T
  constructor <;> linarith

theorem weightedLimit_truncation (H : ℝ) :
    0 ≤ weightedLimit - prefixCollision H ∧
      weightedLimit - prefixCollision H ≤ (8*reciprocalMass)*reciprocalTail H := by
  have he := weightedFejer_limit.sub_const (prefixCollision H)
  have hv : Tendsto (fun T : ℝ => prefixCost H/(Real.log T)^2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).pow 2).const_mul (prefixCost H)
  have hb := hv.add_const ((8*reciprocalMass)*reciprocalTail H)
  rw [zero_add] at hb
  constructor
  · apply ge_of_tendsto he
    filter_upwards [eventually_ge_atTop H,eventually_gt_atTop (1:ℝ)] with T hT ht
    exact (weightedFejer_truncation hT ht).1
  · apply le_of_tendsto_of_tendsto he hb
    filter_upwards [eventually_ge_atTop H,eventually_gt_atTop (1:ℝ)] with T hT ht
    exact (weightedFejer_truncation hT ht).2

/-- An absolute finite-height error with just one copy of the reciprocal tail. -/
theorem weightedFejer_error {H T : ℝ} (hHT : H ≤ T) (ht : 1 < T) :
    |weightedFejer T - weightedLimit| ≤
      prefixCost H/(Real.log T)^2 + (8*reciprocalMass)*reciprocalTail H := by
  obtain ⟨a,b⟩ := weightedFejer_truncation hHT ht
  obtain ⟨c,d⟩ := weightedLimit_truncation H
  obtain ⟨e,f⟩ := prefixRemainder_bounds H ht
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/--
info:
'RiemannResearch.Analysis.MontgomeryWeightedFejer.majorant_summable'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms majorant_summable

/--
info:
'RiemannResearch.Analysis.MontgomeryWeightedFejer.weightedFejer_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weightedFejer_limit

/--
info:
'RiemannResearch.Analysis.MontgomeryWeightedFejer.reflected_pair_le_weightedLimit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflected_pair_le_weightedLimit

/--
info:
'RiemannResearch.Analysis.MontgomeryWeightedFejer.weightedFejer_tendsto_zero_iff_RH'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weightedFejer_tendsto_zero_iff_RH

/--
info:
'RiemannResearch.Analysis.MontgomeryWeightedFejer.weightedFejer_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weightedFejer_error

end RiemannResearch.Analysis.MontgomeryWeightedFejer
