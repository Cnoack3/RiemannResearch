/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotScaleCorner
import RiemannResearch.Analysis.ConreyBaluyotBalancedScale
import RiemannResearch.Analysis.ConreyBaluyotFlexibleScale
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotMovingGain
import RiemannResearch.Analysis.ConreyBaluyotProductSplit
import RiemannResearch.Analysis.ConreyBaluyotFreezeShifts
import RiemannResearch.Analysis.ConreyBaluyotCRTDiscrepancy
import RiemannResearch.Analysis.ConreyBaluyotFirstDepth
import RiemannResearch.Analysis.ConreyBaluyotWeightedBox
import RiemannResearch.Analysis.ConreyBaluyotMovingEulerTail
import RiemannResearch.Analysis.ConreyBaluyotProductHead
import RiemannResearch.Analysis.ConreyBaluyotWeightedResidue
import RiemannResearch.Analysis.ActualSelbergNearExcessCriterion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Signed product cutoffs at a general Mellin scale

Keep the product remainder with its sign and retain the full power of the
depth in the weighted Fourier estimate. The shorter corner keeps both
Möbius signs and the same two divisor cutoffs as the original corner.

Source: the signed-sum question at slope 9/8. The starting finite CRT
decomposition and normalization are those of ConreyBaluyotScaleCorner.
-/
noncomputable section
open Filter Set
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

/-- Cut only the product coordinate. Neither divisor sign is changed. -/
def scalePrefix (T : ℝ) (k : ℕ) (y : ℝ) (H : ℕ) : ℝ :=
  let N := scaleLength T y
  residueRows T (movingSigma T k) y N (9*N) (min (eulerProductCut T N) ⌊T * H⌋₊)

/-- The old depth before rounding. -/
def cornerCost (T : ℝ) (k : ℕ) (y a : ℝ) : ℝ :=
  64 * (scaleLength T y : ℝ)^2 * k / (T * Real.exp ((2 - a) * k))

/-- Preserve the complete signed prefix and its discarded remainder. -/
theorem scaleRows_split (T : ℝ) (k : ℕ) (y : ℝ) (H : ℕ) :
    let N := scaleLength T y
    let X := eulerProductCut T N
    let M := min X ⌊T * H⌋₊
    let s := 2 * movingSigma T k
    scaleRows T k y = scalePrefix T k y H +
      ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
        mellinRealCoeff (movingSigma T k) y d * mellinRealCoeff (movingSigma T k) y e *
        (residueError T s (9*N) X d e - residueError T s (9*N) M d e) := by
  intro N X M s
  rw [← sub_eq_iff_eq_add']
  simp only [scaleRows, scalePrefix, residueRows, N, M, X, s, mul_sub, Finset.sum_sub_distrib]

namespace ScaleFits
variable {T y : ℝ} {k : ℕ} (h : ScaleFits T k y)
include h

theorem full_clip :
    (eulerProductCut T (scaleLength T y) : ℝ) ≤ T * ((9 * scaleLength T y : ℕ) : ℝ) := by
  have ht := h.height
  have hv : (⌈8*T⌉₊ : ℝ) ≤ 9*T := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*T), ht]
  unfold eulerProductCut
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) (scaleLength T y))]

/-- Keep the full power 2σ of the splitting depth in the Fourier tail. -/
theorem prefix_tail_power (a : ℝ) {H : ℕ} (hH : 1 ≤ H) :
    |scaleRows T k y - scalePrefix T k y H| * (H : ℝ) ^ (2 * movingSigma T k) ≤
      400 * cornerCost T k y a * Real.exp (-a * k) := by
  let N := scaleLength T y
  let σ := movingSigma T k
  have ht : 1 < T := by linarith only [h.height]
  have ht0 := zero_lt_one.trans ht
  have hH0 : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hy : 0 < y := by linarith only [h.sizes.1]
  have hp : T ^ (-(2 * σ)) * (T * Real.exp ((2 - a) * k)) = Real.exp (-a * k) := by
    rw [← mul_assoc, moving_exponential_power ht, ← Real.exp_add]
    congr 1
    ring
  unfold scaleRows scalePrefix
  dsimp only
  rcases le_total ⌊T * H⌋₊ (eulerProductCut T N) with he|he
  · rw [min_eq_right he]
    apply (mul_le_mul_of_nonneg_right
      (residueRows_weighted_box ht0 h.sizes.2.2.2.2.2.1 hy h.weight_lower N hH he h.full_clip)
      (by positivity : 0 ≤ (H : ℝ) ^ (2 * movingSigma T k))).trans
    rw [Real.mul_rpow ht0.le hH0.le, Real.rpow_neg hH0.le]
    have hs : (H : ℝ) ^ (2 * movingSigma T k) ≠ 0 := by positivity
    calc
      _ = T ^ (-(2 * σ)) * (31680 * N * y * (2 * σ - 1) * reciprocalMass N ^ 2) := by
        unfold σ
        field_simp <;> ring
      _ ≤ T ^ (-(2 * σ)) * (400 * (64 * (N : ℝ) ^ 2 * k)) :=
        mul_le_mul_of_nonneg_left h.weighted_corner_cost (by positivity)
      _ = _ := by
        rw [← hp]
        unfold cornerCost N
        field_simp <;> ring
  · rw [min_eq_left he, sub_self, abs_zero, zero_mul]
    unfold cornerCost
    positivity

theorem prefix_bound (H : ℕ) :
    |scalePrefix T k y H| ≤
      4 * H * (8 * y ^ (-2 * ((k : ℝ) / Real.log T)) + 8 * Real.exp (-2 * (k : ℝ))) +
      32 * Real.log T ^ 4 := by
  let N := scaleLength T y
  let M := min (eulerProductCut T N) ⌊T * H⌋₊
  have ht := h.height
  have ht1 : 1 < T := by linarith
  have ht0 := zero_lt_one.trans ht1
  obtain ⟨hy, _, hn, hnt, _, hs, hs1⟩ := h.sizes
  have hy0 : 0 < y := by linarith
  have hM : (M : ℝ) ≤ T * H :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hj : (M : ℝ) ≤ T * ((9 * N : ℕ) : ℝ) :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans h.full_clip
  have hf := (firstPole_at_scale ht1 h.depth hy h.strike h.cap hnt (Nat.le_ceil _)).2
  change |residueRows T (movingSigma T k) y N (9 * N) M| ≤ _
  rw [← sub_eq_iff_eq_add'.mpr (divisorShifts_decomp (by linarith : 2 ≤ T)
    (movingSigma T k) y N hj)]
  apply (abs_sub _ _).trans
  exact add_le_add ((divisorShifts_prefix (J := 9 * N) ht hs (by linarith) hy0 hn hM).trans
    (mul_le_mul_of_nonneg_left hf (by positivity))) ((principalRows_prefix ht0 hs hy0 N hj).trans
      (split_poles (by linarith only [h.log_large]) h.depth hs hn hnt))

end ScaleFits

/-- Smallest positive integer (before clipping to the product length)
that pays the Fourier tail at the prescribed rate. -/
def powerDepth (T : ℝ) (k : ℕ) (y a : ℝ) : ℕ :=
  max 1 ⌈cornerCost T k y a ^ (1 / (2 * movingSigma T k))⌉₊

def shortCorner (T : ℝ) (k : ℕ) (y a : ℝ) : ℝ :=
  let N := scaleLength T y
  let M := min (eulerProductCut T N) ⌊T * powerDepth T k y a⌋₊
  cornerRows T (movingSigma T k) y N (9*N) M (cornerCut T k y a)

theorem ScaleFits.powerDepth_iff {T y : ℝ} {k : ℕ} (h : ScaleFits T k y) (a : ℝ)
    {H : ℕ} (hH : 1 ≤ H) :
    powerDepth T k y a ≤ H ↔ cornerCost T k y a ≤ (H : ℝ) ^ (2 * movingSigma T k) := by
  have ht := h.height
  have hx : 0 ≤ cornerCost T k y a := by unfold cornerCost; positivity
  have hs : 0 < 2 * movingSigma T k := by linarith only [h.sizes.2.2.2.2.2.1]
  rw [powerDepth, max_le_iff, and_iff_right hH, Nat.ceil_le, one_div]
  exact Real.rpow_inv_le_iff_of_pos hx (Nat.cast_nonneg H) hs

theorem ScaleFits.powerDepth_le {T y : ℝ} {k : ℕ} (h : ScaleFits T k y) (a : ℝ) :
    powerDepth T k y a ≤ cornerDepth T k (scaleLength T y) a := by
  let H := cornerDepth T k (scaleLength T y) a
  have hH : 1 ≤ H := le_max_left _ _
  apply (h.powerDepth_iff a hH).mpr
  have he : cornerCost T k y a ≤ (H : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  apply he.trans
  exact Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr hH)
    (by linarith only [h.sizes.2.2.2.2.2.1])

theorem ScaleFits.short_approx {T y : ℝ} {k : ℕ} (h : ScaleFits T k y) (a : ℝ) :
    |scaleRows T k y - shortCorner T k y a| ≤ 1168 * Real.exp (-a * k) := by
  let H := powerDepth T k y a
  let N := scaleLength T y
  let M := min (eulerProductCut T N) ⌊T * H⌋₊
  have ht : 1 < T := by linarith only [h.height]
  have ht0 := zero_lt_one.trans ht
  have hy : 0 < y := by linarith only [h.sizes.1]
  have hH : 1 ≤ H := le_max_left _ _
  have hH0 : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hn := (h.powerDepth_iff a hH).mp le_rfl
  have h1 : |scaleRows T k y - scalePrefix T k y H| ≤ 400 * Real.exp (-a * k) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (H : ℝ) ^ (2 * movingSigma T k))
    apply (h.prefix_tail_power a hH).trans
    rw [mul_right_comm (400 : ℝ)]
    gcongr
  have h2 : |scalePrefix T k y H - shortCorner T k y a| ≤ 768 * Real.exp (-a * k) := by
    obtain ⟨_,_,_,_,_,hs,hs1⟩ := h.sizes
    apply (residueRows_corner ht0 hs (by linarith) hy h.weight_lower N (9*N) M
      (cornerCut T k y a)).trans
    have hc : (cornerCut T k y a : ℝ) ≤ T * Real.exp ((2 - a) * k) / y :=
      Nat.floor_le (by positivity)
    have hb : T ^ (-(2 * movingSigma T k)) * (T * Real.exp ((2 - a) * k)) =
        Real.exp (-a * k) := by
      rw [← mul_assoc, moving_exponential_power ht, ← Real.exp_add]
      congr 1
      ring
    rw [← hb]
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hy).mp hc)
      (by positivity : 0 ≤ T ^ (-(2 * movingSigma T k)))]
  apply (abs_sub_le _ (scalePrefix T k y H) _).trans
  linarith only [h1,h2]

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.ScaleFits.prefix_tail_power' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScaleFits.prefix_tail_power

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.ScaleFits.short_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScaleFits.short_approx

end RiemannResearch.Analysis.ConreyBaluyot
