/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ProjectedOrdinateMultiplicity
import RiemannResearch.Analysis.GUEGapRigidity
import RiemannResearch.Analysis.GLSSZeroCounts
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted horizontal multiplicities and shifted positive gaps

For the HMH convention see Goldston, Lee, Schettler and Suriajaya, §7,
https://arxiv.org/abs/2503.15449. We keep the excess unnormalised and
allow a fixed weight at each ordinate. Every fixed positive weight retains
a permanent contribution from a single double zero.

The response uses Montgomery's weight and the difference of two squared
sinc functions. See H. L. Montgomery, The pair correlation of zeros of the
zeta function (1973), formula (1) and the theorem following it. The fixed
shift limit is an explicit analytic hypothesis here. The subsequent lower
comparison for the positive pair statistic is a separate open obligation.
-/

noncomputable section
open Filter Zeta23 Asymptotics
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.WeightedHorizontalMultiplicity
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- One weight on each of the two occurrences in an ordered pair. -/
def defect (g : ℝ → ℝ) (H : ℝ) : ℝ :=
  ∑ x ∈ actualOrdinateSupport H,
    g x ^ 2 * (((actualOrdinateMultiplicity H x) ^ 2 : ℕ) -
      (actualOrdinateMultiplicity H x : ℝ))

private theorem sq_sub (m : ℕ) :
    ((m ^ 2 : ℕ) : ℝ) - (m : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
  rw [OrdinateCollisionCertificate.multiplicity_square_decomposition, Nat.cast_add]
  ring

theorem defect_eq_sum (g : ℝ → ℝ) (H : ℝ) :
    defect g H = ∑ x ∈ actualOrdinateSupport H, g x ^ 2 *
      ((actualOrdinateMultiplicity H x * (actualOrdinateMultiplicity H x - 1) : ℕ) : ℝ) := by
  simp only [defect, sq_sub]

theorem defect_nonneg (g : ℝ → ℝ) (H : ℝ) : 0 ≤ defect g H := by
  rw [defect_eq_sum]
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- At unit weight the exact difference is N* - N, before division by N. -/
theorem defect_one (H : ℝ) :
    defect (fun _ => 1) H = (actualCollision H : ℝ) - Ncount 0 H := by
  rw [actualCollision_eq_sum_multiplicity_sq, actualCount_eq_sum_ordinateMultiplicity]
  simp only [defect, one_pow, one_mul, Nat.cast_sum, Finset.sum_sub_distrib]

/-- HMH uses the unit-weight excess divided by the occurrence count. -/
theorem hmh_iff_normalized_defect :
    ((fun T : ℝ => ∑ x ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T x : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ))) ↔
    Tendsto (fun T : ℝ => defect (fun _ => 1) T / Ncount 0 T) atTop (𝓝 0) := by
  rw [horizontalMultiplicity_iff_excess_ratio]
  have he (T : ℝ) : defect (fun _ => 1) T =
      (OrdinateCollisionCertificate.occurrenceExcess (copyOrdinate T) : ℝ) := by
    rw [defect_one, actualCollision,
      OrdinateCollisionCertificate.occurrenceCollision_eq_card_add_excess,
      card_copies, Nat.cast_add]
    ring
  simp only [he]

theorem defect_mono (g : ℝ → ℝ) : Monotone (defect g) := by
  intro H K h
  have hcut : cutoff H ⊆ cutoff K := by
    intro z hz
    obtain ⟨hz', hp, hH⟩ := mem_cutoff.mp hz
    exact mem_cutoff.mpr ⟨hz', hp, hH.trans h⟩
  have hs : actualOrdinateSupport H ⊆ actualOrdinateSupport K := by
    rw [← GUEGapRigidity.image_eq_support, ← GUEGapRigidity.image_eq_support]
    exact Finset.image_subset_image hcut
  have hm (x : ℝ) : actualOrdinateMultiplicity H x ≤ actualOrdinateMultiplicity K x := by
    rw [actualOrdinateMultiplicity_eq_height_sum, actualOrdinateMultiplicity_eq_height_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hcut fun _ _ _ => Nat.zero_le _
  rw [defect_eq_sum, defect_eq_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.mul_le_mul (hm x) (Nat.sub_le_sub_right (hm x) 1))) (sq_nonneg _)

/-- No enlargement of the cutoff can dilute an earlier repeated height. -/
theorem two_copies_persist (g : ℝ → ℝ) {H K x : ℝ} (h : H ≤ K)
    (hx : x ∈ actualOrdinateSupport H) (hm : 2 ≤ actualOrdinateMultiplicity H x) :
    2 * g x ^ 2 ≤ defect g K := by
  refine le_trans ?_ (defect_mono g h)
  rw [defect_eq_sum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun y => g y ^ 2 *
    ((actualOrdinateMultiplicity H y * (actualOrdinateMultiplicity H y - 1) : ℕ) : ℝ))
    (fun _ _ => by positivity) hx)
  rw [mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have htwo := Nat.mul_le_mul hm (Nat.sub_le_sub_right hm 1)
  exact_mod_cast (show 2 ≤ actualOrdinateMultiplicity H x *
    (actualOrdinateMultiplicity H x - 1) from htwo)

theorem defect_zero_iff {g : ℝ → ℝ} (hg : ∀ x, 0 < g x) (H : ℝ) :
    defect g H = 0 ↔ ∀ ρ ∈ cutoff H, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 := by
  rw [← actualCollision_eq_count_iff, actualCollision_eq_count_add_excess, defect_eq_sum]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)]
  have hzero := Finset.sum_eq_zero_iff_of_nonneg
    (s := actualOrdinateSupport H)
    (f := fun x => actualOrdinateMultiplicity H x * (actualOrdinateMultiplicity H x - 1))
    (fun _ _ => Nat.zero_le _)
  rw [Nat.add_eq_left, hzero]
  simp only [mul_eq_zero, sq_eq_zero_iff, (hg _).ne', false_or, Nat.cast_eq_zero]

/-- A vanishing unnormalised weighted excess characterizes global simplicity
and RH. No pair law is used. -/
theorem defect_tendsto_zero_iff {g : ℝ → ℝ} (hg : ∀ x, 0 < g x) :
    Tendsto (defect g) atTop (𝓝 0) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global]
  constructor
  · intro h H
    apply (defect_zero_iff hg H).mp
    exact le_antisymm (ge_of_tendsto h
      ((eventually_ge_atTop H).mono fun _ hK => defect_mono g hK)) (defect_nonneg g H)
  · intro h
    have hz : defect g = fun _ => 0 := funext fun H => (defect_zero_iff hg H).mpr (h H)
    rw [hz]
    exact tendsto_const_nhds

def weight (x : ℝ) : ℝ := 4 / (4 + x ^ 2)

def test (u : ℝ) : ℝ :=
  Real.sinc (Real.pi * u / 4) ^ 2 - Real.sinc (Real.pi * u / 2) ^ 2

/-- Both signs of the shift, but only strictly positive measured gaps. -/
def shifted (T d : ℝ) : ℝ :=
  let L := Real.log T / (2 * Real.pi)
  (∑ i : Copies T, ∑ j : Copies T,
    let v := copyOrdinate T i - copyOrdinate T j
    if 0 < v then weight v * (test (L * (v - d)) + test (L * (v + d))) else 0) / (T * L)

/-- The fixed shift input needed from Montgomery's theorem. -/
def FixedShiftLimit : Prop :=
  ∀ d : ℝ, Tendsto (fun T => 12 * (2 * weight d - shifted T d)) atTop
    (𝓝 (if d = 0 then (1 : ℝ) else 0))

/-- The height H is held fixed while the observation height T grows. -/
def comparison (g : ℝ → ℝ) (H T : ℝ) : ℝ :=
  (∑ x ∈ actualOrdinateSupport H, ∑ y ∈ actualOrdinateSupport H,
    (g x * actualOrdinateMultiplicity H x) * (g y * actualOrdinateMultiplicity H y) *
      (12 * (2 * weight (x - y) - shifted T (x - y)))) -
  ∑ x ∈ actualOrdinateSupport H, g x ^ 2 * actualOrdinateMultiplicity H x

theorem comparison_tendsto (hl : FixedShiftLimit) (g : ℝ → ℝ) (H : ℝ) :
    Tendsto (comparison g H) atTop (𝓝 (defect g H)) := by
  have hlim := tendsto_finsetSum (actualOrdinateSupport H) fun x _ =>
    tendsto_finsetSum (actualOrdinateSupport H) fun y _ =>
      (hl (x - y)).const_mul
        ((g x * actualOrdinateMultiplicity H x) * (g y * actualOrdinateMultiplicity H y))
  have heq : (∑ x ∈ actualOrdinateSupport H, ∑ y ∈ actualOrdinateSupport H,
      (g x * actualOrdinateMultiplicity H x) * (g y * actualOrdinateMultiplicity H y) *
        (if x - y = 0 then (1 : ℝ) else 0)) -
      (∑ x ∈ actualOrdinateSupport H, g x ^ 2 * actualOrdinateMultiplicity H x) =
      defect g H := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [sub_eq_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hx,
      Nat.cast_pow]
    ring
  rw [← heq]
  exact hlim.sub_const _

/-- A frequent one-sided comparison, with arbitrarily small error and
cofinal H, would suffice. Its validity is separate from the fixed shift limit. -/
theorem comparison_iff_global (hl : FixedShiftLimit) {g : ℝ → ℝ} (hg : ∀ x, 0 < g x) :
    (∀ ε : ℝ, 0 < ε → ∀ A : ℝ, ∃ H ≥ A, ∃ᶠ T in atTop, comparison g H T < ε) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global]
  constructor
  · intro h A
    apply (defect_zero_iff hg A).mp
    refine le_antisymm (le_of_not_gt fun hp => ?_) (defect_nonneg g A)
    obtain ⟨H, hH, hf⟩ := h (defect g A / 2) (half_pos hp) A
    have hlt := (half_lt_self hp).trans_le (defect_mono g hH)
    obtain ⟨T, ht, ht'⟩ := (hf.and_eventually
      ((comparison_tendsto hl g H).eventually (lt_mem_nhds hlt))).exists
    exact (not_lt_of_ge (le_of_lt ht')) ht
  · intro h ε he A
    refine ⟨A, le_rfl, Filter.Eventually.frequently ?_⟩
    have ht := comparison_tendsto hl g A
    rw [(defect_zero_iff hg A).mpr (h A)] at ht
    exact ht.eventually (gt_mem_nhds he)

/-- info: 'RiemannResearch.Analysis.WeightedHorizontalMultiplicity.hmh_iff_normalized_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hmh_iff_normalized_defect
/-- info: 'RiemannResearch.Analysis.WeightedHorizontalMultiplicity.two_copies_persist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_copies_persist
/-- info: 'RiemannResearch.Analysis.WeightedHorizontalMultiplicity.defect_tendsto_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_tendsto_zero_iff
/-- info: 'RiemannResearch.Analysis.WeightedHorizontalMultiplicity.comparison_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comparison_tendsto
/-- info: 'RiemannResearch.Analysis.WeightedHorizontalMultiplicity.comparison_iff_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comparison_iff_global

end RiemannResearch.Analysis.WeightedHorizontalMultiplicity
