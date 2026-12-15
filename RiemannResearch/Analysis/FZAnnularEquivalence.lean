import RiemannResearch.Analysis.FZAnnularWindow
import RiemannResearch.Analysis.FZMeshEnergy
import RiemannResearch.Analysis.FZShiftedDistribution
import Mathlib.Tactic

/-!
# Equivalence of the annular tests and local weighted mass

The dependence on a stack is inessential for a linear bound. The precise
part removed by the shifted square is retained in the finite identity.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric MeromorphicOn

def FullAnnularBound (α c : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1, fullAnnuli α c T z ≤ C * T

def clippedRow (α c T z : ℝ) (j : ℤ) :=
  min (annularRow T c (radiusCut 1 1 c T 0) (node α z j) (halfWidth α T))
    (Real.exp (thinMark c T))

def ClippedAnnularBound (α c : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1,
    ∑ j ∈ nodes α T z, clippedRow α c T z j ≤ C * T

def AllStackBound (α c : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1, ∀ m : ℕ,
    ∑ j ∈ nodes α T z, annularExcess α c T z m j ≤ C * T

theorem clipped_sum_identity (α c T z : ℝ) (m : ℕ) (J : Finset ℤ) :
    ∑ j ∈ J, clippedRow α c T z j =
      (∑ j ∈ J, annularExcess α c T z m j) +
        ∑ j ∈ J, min (clippedRow α c T z j) (Real.exp (2 * Real.log (shiftedLevel α T z m j))) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change clippedRow α c T z j = max 0 (clippedRow α c T z j -
    Real.exp (2 * Real.log (shiftedLevel α T z m j))) + _
  rcases le_total (clippedRow α c T z j) (Real.exp (2 * Real.log (shiftedLevel α T z m j)))
    with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left h, zero_add]
  rw [max_eq_right (sub_nonneg.mpr h), min_eq_right h, sub_add_cancel]

theorem clipped_of_annularComparison {α c : ℝ} (ha : 0 < α)
    (hp : AnnularComparison α c) : ClippedAnnularBound α c := by
  obtain ⟨H₀, B, _, hB, hb⟩ := shiftedLevel_sum ha
  obtain ⟨H, ⟨C, hC, he⟩, hH⟩ := (hp.and_eventually (eventually_ge_atTop H₀)).exists
  refine ⟨C + B, by positivity, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T ht hT
  intro z hz
  obtain ⟨m, hm, _, hs⟩ := ht z hz
  have hr : blockRange H₀ T m := fun i hi => hH.trans (hm i hi)
  rw [clipped_sum_identity α c T z m, add_mul]
  exact add_le_add hs ((Finset.sum_le_sum fun _ _ => min_le_right _ _).trans (hb T hT m hr z))

def phaseFactor (W : ℝ) := min ((1 + W)^2) ((⌈2 * W⌉₊ : ℝ) * (9 / 4))

theorem phaseWindow_covered {T W A : ℝ} (ht : 1 < T) (hl : 1 < Real.log T)
    (hw : 0 < W) (α c : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (hm : ∀ y ∈ Icc (0 : ℝ) 1, (∑ i, softWeight α c T y i) ≤ A) :
    phaseWindow α c T z W ≤ phaseFactor W * A := by
  let Y (k : ℕ) := z + ((k : ℝ) + 1 / 2 - W) / Real.log T
  let f (k : ℕ) (i : Copies T) := cell (Real.log T) (point α T i) (Y k) (tilt T c i)
  have h0 (k : ℕ) (i : Copies T) : 0 ≤ f k i := cell_nonneg _ _ _ (Real.exp_nonneg _)
  unfold phaseFactor
  rcases le_total ((1 + W)^2) ((⌈2 * W⌉₊ : ℝ) * (9 / 4)) with h|h
  · rw [min_eq_left h]
    exact (phaseWindow_le_soft ht hw.le α c z).trans
      (mul_le_mul_of_nonneg_left (hm z hz) (sq_nonneg _))
  rw [min_eq_right h]
  refine le_trans (b := ∑ k ∈ Finset.range ⌈2 * W⌉₊, ∑ i, f k i) ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · rename_i hi
      obtain ⟨k, hk, he⟩ := phase_cover hl hw hi
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => f j i) (fun j _ => h0 j i) hk)
      change tilt T c i ≤ cell _ _ (Y k) _
      rw [cell, if_pos he]
    exact Finset.sum_nonneg fun k _ => h0 k i
  refine le_trans (b := ∑ _ ∈ Finset.range ⌈2 * W⌉₊, 9 / 4 * A) (Finset.sum_le_sum fun k _ => ?_)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc])
  have hy : Int.fract (Y k) ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm _ hy) (by norm_num : (0 : ℝ) ≤ 9 / 4))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change f k i ≤ 9 / 4 * soft (Real.log T) (point α T i) (Int.fract (Y k)) (tilt T c i)
  rw [soft, offset_fract]
  exact cell_le_soft (Real.log_pos ht).le (Real.exp_nonneg _)

theorem fullAnnuli_explicit {α c A : ℝ} (ha : 0 < α) (hc : 0 ≤ c)
    (hm : LocalMass α c A) :
    ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1,
      fullAnnuli α c T z ≤ annularFactor (outerScale α) c *
        (phaseFactor (2 * α * outerScale α) * (A * (T + 2)) + lowerCost α) := by
  have hK := outerScale_pos ha
  have h := tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_id
  filter_upwards [fullAnnuli_le_window ha hc, h.eventually hm, eventually_ge_atTop (2 : ℝ),
    h.eventually (Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 : ℝ)))]
    with T he ht hT hL
  intro z hz
  refine (he z hz).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl)
    (annularFactor_nonneg hK.le c))
  exact phaseWindow_covered (by linarith : 1 < T + 2) hL (by positivity) α c hz ht

theorem full_of_localMass {α c A : ℝ} (ha : 0 < α) (hc : 0 ≤ c)
    (hm : LocalMass α c A) : FullAnnularBound α c := by
  let W := 2 * α * outerScale α
  have hF := annularFactor_nonneg (outerScale_pos ha).le c
  have hb := lowerCost_nonneg α
  have hw : 0 ≤ phaseFactor W := by unfold phaseFactor; positivity
  refine ⟨annularFactor (outerScale α) c * (phaseFactor W * (2 * |A|) + lowerCost α),
    by positivity, ?_⟩
  filter_upwards [fullAnnuli_explicit ha hc hm, eventually_ge_atTop (2 : ℝ)] with T he ht
  intro z hz
  have hA : A * (T + 2) ≤ (2 * |A|) * T := by
    linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg A),
      mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith : 0 ≤ T + 2)]
  refine (he z hz).trans ?_
  rw [mul_assoc (annularFactor _ _), add_mul, mul_assoc (phaseFactor W)]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hA hw)
    (le_mul_of_one_le_right hb (by linarith))) hF

theorem clipped_of_full {α c : ℝ} (h : FullAnnularBound α c) : ClippedAnnularBound α c := by
  obtain ⟨C, hC, he⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [he] with T ht
  intro z hz
  exact (Finset.sum_le_sum fun j _ => min_le_left _ _).trans (ht z hz)

theorem annular_nonneg {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) :
    ∀ᶠ T : ℝ in atTop, ∀ z : ℝ, ∀ j : ℤ,
      0 ≤ annularRow T c (radiusCut 1 1 c T 0) (node α z j) (halfWidth α T) := by
  have hk := outerScale_pos ha
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (thinRadius_tendsto c).eventually_le_const (by norm_num : (0 : ℝ)<1 / 8),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (8 * outerScale α))] with T ht hd hL
  have hl := Real.log_pos ht
  have he : outerScale α / Real.log T < 1 / 8 := by rw [div_lt_iff₀ hl];linarith
  intro z j
  exact (tubeMass_nonneg _ _ _ _ _).trans (tubeMass_le_annularRow ht hc
    (by unfold halfWidth; positivity) (by rw [outerScale_eq ha ht];linarith))

theorem excess_le_clipped {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) :
    ∀ᶠ T : ℝ in atTop, ∀ z : ℝ, ∀ m : ℕ, ∀ j : ℤ,
      annularExcess α c T z m j ≤ clippedRow α c T z j := by
  filter_upwards [annular_nonneg ha hc] with T h
  intro z m j
  exact max_le (le_min (h z j) (Real.exp_nonneg _)) (sub_le_self _ (Real.exp_nonneg _))

theorem allStacks_of_clipped {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c)
    (h : ClippedAnnularBound α c) : AllStackBound α c := by
  obtain ⟨C, hC, he⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, excess_le_clipped ha hc] with T ht hT
  intro z hz m
  exact (Finset.sum_le_sum fun j _ => hT z m j).trans (ht z hz)

theorem annularComparison_of_allStacks {α c : ℝ} (h : AllStackBound α c) :
    AnnularComparison α c := by
  obtain ⟨C, hC, he⟩ := h
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH
  refine ⟨C, hC, ?_⟩
  filter_upwards [he] with T ht
  intro z hz
  obtain ⟨m, hm, hend⟩ := full_block_range hH T
  exact ⟨m, hm, hend, ht z hz m⟩

theorem annularComparison_of_localMass {α c A : ℝ} (ha : 0 < α) (hc : 0 ≤ c)
    (hm : LocalMass α c A) : AnnularComparison α c :=
  annularComparison_of_allStacks (allStacks_of_clipped ha hc
    (clipped_of_full (full_of_localMass ha hc hm)))

theorem annularComparison_iff_clipped {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) :
    AnnularComparison α c ↔ ClippedAnnularBound α c :=
  ⟨clipped_of_annularComparison ha, fun h =>
    annularComparison_of_allStacks (allStacks_of_clipped ha hc h)⟩

theorem annularComparison_iff_allStacks {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) :
    AnnularComparison α c ↔ AllStackBound α c :=
  ⟨fun h => allStacks_of_clipped ha hc (clipped_of_annularComparison ha h),
    annularComparison_of_allStacks⟩

theorem annularComparison_iff_localMass {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) (hc' : c < 1) :
    AnnularComparison α c ↔ ∃ A : ℝ, LocalMass α c A :=
  ⟨localMass_of_annularComparison ha hc hc', fun ⟨_, h⟩ => annularComparison_of_localMass ha hc h⟩

theorem annularComparison_iff_full {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) (hc' : c < 1) :
    AnnularComparison α c ↔ FullAnnularBound α c :=
  ⟨fun h => by
    obtain ⟨_, h'⟩ := localMass_of_annularComparison ha hc hc' h
    exact full_of_localMass ha hc h',
   fun h => (annularComparison_iff_clipped ha hc).mpr (clipped_of_full h)⟩


/-- The exact saving over the empty stack is at most its energy.
The cutoff does not depend on c, z, or the subset being charged. -/
theorem annular_stack_saving :
    ∃ H B : ℝ, 1 < H ∧ 0 < B ∧ ∀ T : ℝ, 1 < T →
      ∀ m : ℕ, blockRange H T m → ∀ α c z : ℝ, ∀ J : Finset ℤ,
      (∑ j ∈ J, annularExcess α c T z 0 j) - (∑ j ∈ J, annularExcess α c T z m j) =
        (∑ j ∈ J, min (annularExcess α c T z 0 j) (shiftedStack α T z m j)) ∧
      (∑ j ∈ J, min (annularExcess α c T z 0 j) (shiftedStack α T z m j)) ≤ B * T := by
  obtain ⟨H, B, hH, hB, he⟩ := shiftedStack_sum
  refine ⟨H, B, hH, hB, ?_⟩
  intro T ht m hm α c z J
  refine ⟨?_, (Finset.sum_le_sum fun _ _ => min_le_right _ _).trans (he T ht m hm α z J)⟩
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs := stack_nonneg hH hm α z j
  have h0 : Real.exp (2 * Real.log (shiftedLevel α T z 0 j)) = 1 := by
    simp [shiftedLevel, shiftedStack]
  rw [annularExcess, annularExcess, h0, shiftedLevel_identity hH hm]
  generalize min _ (Real.exp (thinMark c T)) = x
  rcases le_total x 1 with hx | hx
  · rw [max_eq_left (by linarith : x - 1 ≤ 0),
      max_eq_left (by linarith : x - (1 + shiftedStack α T z m j) ≤ 0), min_eq_left hs]
    ring
  rw [max_eq_right (by linarith : 0 ≤ x - 1)]
  rcases le_total (x - 1) (shiftedStack α T z m j) with h | h
  · rw [max_eq_left (by linarith), min_eq_left h, sub_zero]
  rw [max_eq_right (by linarith), min_eq_right h]
  ring


theorem annularComparison_iff_empty {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) :
    AnnularComparison α c ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1,
        ∑ j ∈ nodes α T z, annularExcess α c T z 0 j ≤ C * T := by
  constructor
  · intro h
    obtain ⟨C, hC, he⟩ := (annularComparison_iff_allStacks ha hc).mp h
    refine ⟨C, hC, ?_⟩
    filter_upwards [he] with T ht
    exact fun z hz => ht z hz 0
  rintro ⟨C, hC, he⟩
  apply (annularComparison_iff_clipped ha hc).mpr
  refine ⟨C + (α + 3), by positivity, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T ht hT
  intro z hz
  rw [clipped_sum_identity α c T z 0, add_mul]
  refine add_le_add (ht z hz) ?_
  have h0 (j : ℤ) : Real.exp (2 * Real.log (shiftedLevel α T z 0 j)) = 1 := by
    simp [shiftedLevel, shiftedStack]
  simp_rw [h0]
  refine (Finset.sum_le_sum fun j _ => min_le_right (clippedRow α c T z j) 1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact nodes_card hT ha z

/-- Across a logarithmic phase mesh the improvement over no shifted
energy costs O(T) in total, even on different node sets at each phase. -/
theorem annular_mesh_saving :
    ∃ H C : ℝ, 1 < H ∧ 0 < C ∧ ∀ T : ℝ, 1 < T →
      ∀ m : ℕ, blockRange H T m → ∀ D : ℝ, 1 ≤ D → ∀ N : ℕ, 0 < N →
      (N : ℝ) ≤ D * Real.log T → ∀ α c : ℝ, ∀ J : ℕ → Finset ℤ,
      (∑ l ∈ Finset.range N,
        ((∑ j ∈ J l, annularExcess α c T (phaseMesh N l) 0 j) -
          ∑ j ∈ J l, annularExcess α c T (phaseMesh N l) m j)) ∈ Icc 0 (C * D^2 * T) := by
  classical
  obtain ⟨H, _, hH, _, hs⟩ := annular_stack_saving
  obtain ⟨K, C, hK, hC, hm⟩ := meshStack_sum
  refine ⟨max H K, C, hH.trans_le (le_max_left _ _), hC, ?_⟩
  intro T ht m hr D hd N hn hN α c J
  have hr₁ : blockRange H T m := fun i hi => (le_max_left _ _).trans (hr i hi)
  have hr₂ : blockRange K T m := fun i hi => (le_max_right _ _).trans (hr i hi)
  let A := (Finset.range N).biUnion J
  constructor
  · refine Finset.sum_nonneg fun l _ => ?_
    rw [(hs T ht m hr₁ α c (phaseMesh N l) (J l)).1]
    exact Finset.sum_nonneg fun j _ => le_min (le_max_left _ _)
      (stack_nonneg hH hr₁ _ _ _)
  refine le_trans ?_ (hm T ht m hr₂ D hd N hn hN α A)
  refine Finset.sum_le_sum fun l hl => ?_
  rw [(hs T ht m hr₁ α c (phaseMesh N l) (J l)).1]
  have hj : J l ⊆ A := fun j h => Finset.mem_biUnion.mpr ⟨l, hl, h⟩
  exact (Finset.sum_le_sum fun j _ => min_le_right _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hj (fun _ _ _ => stack_nonneg hH hr₁ _ _ _))


/-- For c ≥ 1 the cap is at most one eventually. The original
comparison is then automatic, including at the zero denominator c = 1. -/
theorem annularComparison_of_one_le {α c : ℝ} (ha : 0 < α) (hc : 1 ≤ c) :
    AnnularComparison α c := by
  apply (annularComparison_iff_empty ha (zero_le_one.trans hc)).mpr
  refine ⟨0, le_rfl, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with T ht
  intro z _
  have hv : thinMark c T ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg ht) (sub_nonpos.mpr hc)
  rw [zero_mul]
  refine le_of_eq (Finset.sum_eq_zero fun j _ => annularExcess_high ?_)
  simp only [shiftedLevel, shiftedStack, Finset.range_zero, Finset.sum_empty, add_zero,
    Real.log_one, zero_div, Real.exp_zero]
  linarith

#print axioms fullAnnuli_explicit
#print axioms annularComparison_of_one_le
#print axioms annular_mesh_saving
#print axioms annular_stack_saving
#print axioms annularComparison_iff_localMass
#print axioms annularComparison_iff_full

end RiemannResearch.Analysis.FZInterval
