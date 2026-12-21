import RiemannResearch.Analysis.MontgomeryFejerGapMass
import RiemannResearch.Analysis.MontgomeryFejerArithmeticGrid
import RiemannResearch.Analysis.FejerBandwidthAverage
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding the actual arithmetic grid by interpolation

Source: RH_MELLIN_FEJER_GRID.md §8. Only the discrete energy is interpolated.
The two endpoints stay in the permitted physical bandwidth interval.
-/

noncomputable section
namespace RiemannResearch.Analysis.MontgomeryFormFactor
open FejerBandwidthAverage

/-- At least one adjacent rational bandwidth incurs only quadratic loss. -/
theorem exists_grid_neighbor {T W v : ℝ} (hT : 1 < T)
    {M q : ℕ} (hM : 0 < M) (hq : 0 < q)
    (hl : W + 1 / (q : ℝ) ≤ v) (hu : v + 1 / (q : ℝ) ≤ 2 * W) :
    ∃ k ∈ rationalBandwidthGrid W q,
      fejerArithmeticGridEnergy T (((k : ℝ) / (q : ℝ)) / Real.log T) M ≤
        fejerArithmeticGridEnergy T (v / Real.log T) M + fejerGapMass T / (12 * (q : ℝ) ^ 2) := by
  let n : ℤ := ⌊v * (q : ℝ)⌋
  let x := (n : ℝ) / (q : ℝ)
  let y := ((n + 1 : ℤ) : ℝ) / (q : ℝ)
  have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hx : x ≤ v := (div_le_iff₀ hp).mpr (Int.floor_le _)
  have hy : v ≤ y := (le_div_iff₀ hp).mpr (by
    rw [Int.cast_add, Int.cast_one]
    exact (Int.lt_floor_add_one _).le)
  have hd : y - x = 1 / (q : ℝ) := by
    dsimp [x, y]
    rw [Int.cast_add, Int.cast_one, ← sub_div, add_sub_cancel_left]
  have kx : n ∈ rationalBandwidthGrid W q := (mem_rationalBandwidthGrid_iff hq _).mpr
    (show x ∈ Set.Icc W (2 * W) from ⟨by linarith, by linarith⟩)
  have ky : n + 1 ∈ rationalBandwidthGrid W q := (mem_rationalBandwidthGrid_iff hq _).mpr
    (show y ∈ Set.Icc W (2 * W) from ⟨by linarith, by linarith⟩)
  let a := (y - v) * (q : ℝ)
  let b := (v - x) * (q : ℝ)
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hy) hp.le
  have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hx) hp.le
  have hq1 : (y - x) * (q : ℝ) = 1 := by rw [hd, div_mul_cancel₀ _ hp.ne']
  have hab : a + b = 1 := by dsimp [a, b]; linarith only [hq1]
  have hv : a * x + b * y = v := by
    dsimp [a, b]
    linear_combination v * hq1
  have hs : a * b ≤ 1 / 4 := by nlinarith only [sq_nonneg (a - b), congrArg (fun t : ℝ => t ^ 2) hab]
  let Y := fun z : ℝ => fejerArithmeticGridEnergy T (z / Real.log T) M
  have hc : a * Y x + b * Y y ≤ Y v + fejerGapMass T / (12 * (q : ℝ) ^ 2) := by
    have h := physical_grid_chord hT hM ha hb hab x y
    dsimp only at h
    rw [hv] at h
    refine h.trans (add_le_add le_rfl ?_)
    have hle := mul_le_mul_of_nonneg_right hs
      (mul_nonneg (sq_nonneg (x - y)) (fejerGapMass_nonneg T))
    rw [show (x - y) ^ 2 = (1 / (q : ℝ)) ^ 2 by rw [← hd]; ring] at hle ⊢
    convert mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ 1 / 3 by norm_num) using 1 <;> ring
  rcases le_total (Y x) (Y y) with he | he
  · refine ⟨n, kx, le_trans ?_ hc⟩
    change Y x ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left he hb, congrArg (fun t : ℝ => t * Y x) hab]
  · refine ⟨n + 1, ky, le_trans ?_ hc⟩
    change Y y ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left he ha, congrArg (fun t : ℝ => t * Y y) hab]

end RiemannResearch.Analysis.MontgomeryFormFactor
