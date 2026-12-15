import RiemannResearch.Analysis.FZAnnularOuter
import RiemannResearch.Analysis.FZAnnularTransfer
import Mathlib.Tactic

/-!
# Boundary ordinates and widened phase arcs

The closed outer disks can run past the original height interval on both
ends. Positive ordinates are counted at T + 2. In the fixed finite lower
interval only critical-line zeros can remain once the grid shrinks.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric MeromorphicOn

def lowerZeros (α : ℝ) := (zerosIn_finite (-(1 / α) - 2) 0).toFinset

def lowerCost (α : ℝ) := ∑ u ∈ lowerZeros α, (zeroMult u : ℝ)

def phaseWindow (α c T z W : ℝ) :=
  ∑ i : Copies T, if Real.log T * |offset (point α T i) z| ≤ W then tilt T c i else 0

def fullAnnuli (α c T z : ℝ) :=
  ∑ j ∈ nodes α T z, annularRow T c (radiusCut 1 1 c T 0) (node α z j) (halfWidth α T)

theorem lowerCost_nonneg (α : ℝ) : 0 ≤ lowerCost α :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem lower_isolated (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ lowerZeros α, |u.re - 1 / 2| < ε → u.re = 1 / 2 := by
  classical
  let s := (lowerZeros α).filter (fun u => u.re ≠ 1 / 2)
  rcases s.eq_empty_or_nonempty with he|hne
  · refine ⟨1, one_pos, fun u hu _ => ?_⟩
    by_contra hn
    have h : u ∈ s := Finset.mem_filter.mpr ⟨hu, hn⟩
    simp [he] at h
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image s (fun u => |u.re - 1 / 2|) hne
  refine ⟨|v.re - 1 / 2|, abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hv).2), ?_⟩
  intro u hu hl
  by_contra hn
  exact hl.not_ge (hmin u (Finset.mem_filter.mpr ⟨hu, hn⟩))

theorem outer_strip {T δ t K : ℝ} {n : ℤ} {u : ℂ}
    (hl : 0 < Real.log T) (hn : n ∈ horizontalGrid T δ)
    (hd : dist u (center T t n) ≤ K / Real.log T) :
    |u.re - 1 / 2| ≤ δ + (K + 1) / Real.log T := by
  obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
  have hh := (Int.lt_floor_add_one (-(Real.log T * δ))).trans_le
    (add_le_add_left (Int.cast_le.mpr hn₁) 1)
  have hh' := (Int.cast_le.mpr hn₂).trans (Int.floor_le (Real.log T * δ))
  obtain ⟨h₁, h₂⟩ := abs_le.mp (outer_coordinates hl hd).1
  rw [← sub_le_iff_le_add', le_div_iff₀ hl]
  rcases le_total 0 (u.re - 1 / 2) with hp|hp
  · rw [abs_of_nonneg hp]
    linarith
  · rw [abs_of_nonpos hp]
    linarith

theorem outerRow_le_window {α c T : ℝ} (ha : 0 < α) (hc : 0 ≤ c)
    (hT : 2 ≤ T) (z : ℝ) :
    realSum (T + 2) (outerRow α c T z) ≤ phaseWindow α c (T + 2) z (2 * α * outerScale α) := by
  have ht : 1 < T := by linarith
  have hl := Real.log_pos ht
  have hl' := Real.log_pos (show 1 < T + 2 by linarith)
  have hK := outerScale_pos ha
  have hU : Real.log (T + 2) ≤ 2 * Real.log T := by
    have h := Real.log_le_log (show 0 < T + 2 by linarith) (show T + 2 ≤ T^2 by nlinarith)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  rw [realSum_eq_copies, phaseWindow]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : offset (point α (T + 2) i) z =
      α * i.1.1.im - (⌊α * i.1.1.im - z + 1 / 2⌋ + z) := by
    let y := α * i.1.1.im
    change offset (Int.fract y) z = y - (⌊y - z + 1 / 2⌋ + z)
    rw [offset, show Int.fract y - z + 1 / 2 = y - z + 1 / 2 - ⌊y⌋ by rw [Int.fract]; ring,
      Int.fract_sub_intCast, Int.fract]
    ring
  rw [he, outerRow]
  split
  · rename_i hh
    have hx := (le_div_iff₀ hl).mp hh
    have hw (b : ℝ) (hb : 0 ≤ b) (h : b * Real.log T ≤ α * outerScale α) :
        Real.log (T + 2) * b ≤ 2 * α * outerScale α := by
      linarith only [h, mul_le_mul_of_nonneg_right hU hb]
    rw [if_pos (hw _ (abs_nonneg _) hx), tilt, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) (by linarith : T ≤ T + 2)) hc) (abs_nonneg _)
  · unfold tilt
    split <;> positivity

set_option maxHeartbeats 800000 in
-- Combine both endpoint estimates and the finite-support comparison in one calculation.
theorem fullAnnuli_le_window {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) :
    ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1, fullAnnuli α c T z ≤
      annularFactor (outerScale α) c *
        (phaseWindow α c (T + 2) z (2 * α * outerScale α) + lowerCost α) := by
  classical
  obtain ⟨ε, hε, he⟩ := lower_isolated α
  let K := outerScale α
  have hk : 0 < K := outerScale_pos ha
  let d := min (ε / 3) (1 / 8)
  have hd : 0 < d := by unfold d; positivity
  have hdε : d ≤ ε / 3 := min_le_left _ _
  have hd' : d ≤ 1 / 8 := min_le_right _ _
  filter_upwards [eventually_ge_atTop (2 : ℝ), (thinRadius_tendsto c).eventually_le_const hd,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop ((K + 1) / d)),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (2 * α * K))] with T ht hδ hL hL'
  have hT : 1 < T := by linarith
  have hl := Real.log_pos hT
  have hr : (K + 1) / Real.log T < d := by
    rw [div_lt_iff₀ hl]
    linarith [(div_lt_iff₀ hd).mp hL]
  have hr' : K / Real.log T < d :=
    (div_le_div_of_nonneg_right (by linarith : K ≤ K + 1) hl.le).trans_lt hr
  have hw : α * K / Real.log T < 1 / 2 := by rw [div_lt_iff₀ hl]; linarith
  let δ := radiusCut 1 1 c T 0
  have hδ' : δ ≤ d := hδ
  have hs : δ + 2 * (1 / Real.log T + halfWidth α T) < 1 / 2 := by
    rw [outerScale_eq ha hT]
    change δ + K / Real.log T < 1 / 2
    linarith
  intro z hz
  let B := (lowerZeros α).filter fun u => u.re = 1 / 2
  let S := cutoff (T + 2) ∪ B
  have hS (j : ℤ) (hj : j ∈ nodes α T z) (n : ℤ) (hn : n ∈ horizontalGrid T δ)
      (u : ℂ) (hu : dist u (center T (node α z j) n) ≤ K / Real.log T)
      (hu0 : riemannZeta u = 0) : u ∈ S := by
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_filter.mp hj
    obtain ⟨h₁, h₂⟩ := abs_le.mp (outer_coordinates hl hu).2
    have htj : node α z j ≤ T + 1 := (le_abs_self _).trans hj₂
    rcases lt_or_ge 0 u.im with hi|hi
    · exact Finset.mem_union_left _ (mem_cutoff_iff_zeta.mpr ⟨hu0, hi, by linarith⟩)
    have hlo : -(1 / α) ≤ node α z j := by
      rw [node, ← neg_div]
      have hji : (-1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj₁).1
      exact div_le_div_of_nonneg_right (by linarith [hz.1]) ha.le
    have hx := outer_strip hl hn hu
    have hm : |u.re - 1 / 2| < 1 / 2 := by linarith
    obtain ⟨h₃, h₄⟩ := abs_lt.mp hm
    have hb : u ∈ lowerZeros α := (zerosIn_finite (-(1 / α) - 2) 0).mem_toFinset.mpr
      ⟨⟨hu0, by linarith, by linarith⟩, by linarith, hi⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, he u hb (by linarith)⟩)
  refine (annular_sum_le_outer ha hc hT hw hs S hS).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (annularFactor_nonneg hk.le c)
  have hdis : Disjoint (cutoff (T + 2)) B := by
    refine Finset.disjoint_left.mpr fun u hu hb => ?_
    have hu' : u ∈ lowerZeros α := (Finset.mem_filter.mp hb).1
    exact (mem_cutoff.mp hu).2.1.not_ge ((zerosIn_finite (-(1 / α) - 2) 0).mem_toFinset.mp hu').2.2
  rw [show S = cutoff (T + 2) ∪ B from rfl, Finset.sum_union hdis]
  refine add_le_add (outerRow_le_window ha hc ht z) ?_
  refine le_trans (b := ∑ u ∈ B, (zeroMult u : ℝ)) (Finset.sum_le_sum fun u hu => ?_) ?_
  · have hu' : u.re = 1 / 2 := (Finset.mem_filter.mp hu).2
    unfold outerRow
    split <;> simp [hu']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.cast_nonneg _)

/-- At most ceil(2W) closed unit arcs suffice, including both ends.
The centers are allowed to cross the cut at zero. -/
theorem phase_cover {L W x z : ℝ} (hL : 1 < L) (hW : 0 < W)
    (h : L * |offset x z| ≤ W) :
    ∃ k ∈ Finset.range ⌈2 * W⌉₊,
      L * |offset x (z + ((k : ℝ) + 1 / 2 - W) / L)| ≤ 1 / 2 := by
  let y := L * offset x z + W
  have ht : |L * offset x z| ≤ W := by rwa [abs_mul, abs_of_pos (zero_lt_one.trans hL)]
  have h0 : 0 ≤ y := by unfold y; linarith [(abs_le.mp ht).1]
  have h2 : y ≤ (⌈2 * W⌉₊ : ℝ) := by
    unfold y; linarith [(abs_le.mp ht).2, Nat.le_ceil (2 * W)]
  let k := min ⌊y⌋₊ (⌈2 * W⌉₊-1)
  have hn : 0 < ⌈2 * W⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hl : (k : ℝ) ≤ y :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le h0)
  have hu : y ≤ (k : ℝ) + 1 := by
    unfold k
    rcases le_total ⌊y⌋₊ (⌈2 * W⌉₊-1) with hh|hh
    · rw [min_eq_left hh]; exact (Nat.lt_floor_add_one _).le
    rw [min_eq_right hh, Nat.cast_sub hn, Nat.cast_one]
    linarith
  exact ⟨k, Finset.mem_range.mpr (by unfold k;omega), offset_shift hL
    (abs_le.mpr (by unfold y at hl hu; constructor <;> linarith))⟩

theorem phaseWindow_le_soft {T W : ℝ} (hT : 1 < T) (hW : 0 ≤ W) (α c z : ℝ) :
    phaseWindow α c T z W ≤ (1 + W)^2 * ∑ i, softWeight α c T z i := by
  have hl := Real.log_pos hT
  rw [phaseWindow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change _ ≤ (1 + W)^2 * (tilt T c i / (1 + Real.log T * |offset (point α T i) z|)^2)
  split
  · rename_i hi
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (tilt T c i)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) (Real.exp_nonneg _)
  unfold tilt
  positivity

end RiemannResearch.Analysis.FZInterval
