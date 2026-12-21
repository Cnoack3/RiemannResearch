import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer tests for rational Fejér denominators

Source: user-provided trimmed-interval estimate. The tests optimize numerical
upper bounds. Failure of a test does not imply failure of recovery.
-/

noncomputable section
namespace RiemannResearch.Analysis.FejerBandwidthAverage

/-- Numerical upper bound from discarding one grid step at each end. -/
def trimmedCost (D t q : ℝ) : ℝ :=
  1 / 2 + 1 / (4 * (1 - 2 / t)) + D / (12 * q ^ 2)

/-- Equality in the numerical test is allowed because the analytic bound is strict. -/
theorem trimmedCost_le_one_iff {D t q : ℝ} (ht : 2 < t) (hq : 0 < q) :
    trimmedCost D t q ≤ 1 ↔ D * (t - 2) ≤ 3 * q ^ 2 * (t - 4) := by
  have ht0 : 0 < t := by linarith
  have h2 : 0 < t - 2 := by linarith
  unfold trimmedCost
  rw [show 1 / (4 * (1 - 2 / t)) = t / (4 * (t - 2)) by
    rw [show 1 - 2 / t = (t - 2) / t by field_simp]
    field_simp]
  field_simp
  constructor <;> intro h <;> linarith only [h]

/-- The simple sufficient rule, in a form which also uses the excluded diagonal. -/
theorem trimmedCost_le_one_of_eight {D t q : ℝ} (ht : 8 ≤ t) (hq : 0 < q)
    (hd : D ≤ 2 * q ^ 2) : trimmedCost D t q ≤ 1 := by
  rw [trimmedCost_le_one_iff (by linarith : 2 < t) hq]
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ t - 2 by linarith),
    mul_le_mul_of_nonneg_right ht (sq_nonneg q)]

/-- Exact integer rounding of the cubic test at the worst permitted bandwidth. -/
theorem trimmedCost_three_iff {D q : ℕ} (hq : 0 < q) :
    trimmedCost D (3 * (q : ℝ)) q ≤ 1 ↔ D + 2 * q + 2 ≤ 3 * q ^ 2 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < 3 * (q : ℝ) - 2 := by linarith
  rw [trimmedCost_le_one_iff (by linarith : 2 < 3 * (q : ℝ)) (by positivity)]
  constructor
  · intro h
    by_contra! hh
    have h' : 3 * q ^ 2 ≤ D + 2 * q + 1 := by omega
    have hr : 3 * (q : ℝ) ^ 2 ≤ D + 2 * (q : ℝ) + 1 := by exact_mod_cast h'
    linarith only [h, hq1, mul_le_mul_of_nonneg_right hr hp.le]
  · intro h
    have h2 : (2 : ℝ) ≤ q := by
      have : 2 ≤ q := by
        by_contra! hu
        have : q = 1 := by omega
        subst q
        omega
      exact_mod_cast this
    have hr : (D : ℝ) + 2 * q + 2 ≤ 3 * (q : ℝ) ^ 2 := by exact_mod_cast h
    linarith only [h2, mul_le_mul_of_nonneg_right hr hp.le]

/-- Closed form of the least positive integer certified at W = 3. -/
theorem trimmedCost_ceiling_iff {D q : ℕ} (hq : 0 < q) :
    trimmedCost D (3 * (q : ℝ)) q ≤ 1 ↔
      ⌈(1 + Real.sqrt (3 * (D : ℝ) + 7)) / 3⌉₊ ≤ q := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [trimmedCost_three_iff hq, Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 3),
    add_comm (1 : ℝ) (Real.sqrt _), ← le_sub_iff_add_le, Real.sqrt_le_iff]
  constructor
  · intro h
    have hh : (D : ℝ) + 2 * q + 2 ≤ 3 * (q : ℝ) ^ 2 := by exact_mod_cast h
    constructor <;> linarith
  · intro h
    have hh : (D : ℝ) + 2 * q + 2 ≤ 3 * (q : ℝ) ^ 2 := by linarith only [h.2]
    exact_mod_cast hh

/-- Keeping more physical bandwidth can only improve the original certificate. -/
theorem trimmedCost_anti {D t u q : ℝ} (ht : 2 < t) (hu : t ≤ u) :
    trimmedCost D u q ≤ trimmedCost D t q := by
  have ht0 : 0 < t := by linarith
  have h : 2 / u ≤ 2 / t := div_le_div_of_nonneg_left (by norm_num) ht0 hu
  have hp : 0 < 1 - 2 / t := sub_pos.mpr ((div_lt_one ht0).mpr ht)
  unfold trimmedCost
  exact add_le_add (add_le_add le_rfl
    (one_div_le_one_div_of_le (by positivity) (by linarith only [h]))) le_rfl

/-- Error envelope on the entire grid hull in numerator coordinates.
Here t = qW, k = ceil(t), l = floor(2t). -/
def hullCost (D t q k l : ℝ) : ℝ :=
  t ^ 2 / (2 * k * l) + t / (4 * (l - k)) + D / (18 * q ^ 2)

/-- Comparison with the trimmed-interval estimate, valid even for a short grid. -/
theorem hullCost_le_trimmedCost {D t q k l : ℝ} (ht : 2 < t) (hq : 0 < q)
    (hd : 0 ≤ D) (hk : t ≤ k) (hku : k ≤ t + 1) (hl : 2 * t ≤ l + 1) :
    hullCost D t q k l ≤ trimmedCost D t q := by
  have ht0 : 0 < t := by linarith
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < l := by linarith
  have h1 : t ^ 2 / (2 * k * l) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul hk (by linarith : t ≤ l) ht0.le hk0.le]
  have h2 : t / (4 * (l - k)) ≤ 1 / (4 * (1 - 2 / t)) := by
    have he : 0 < 1 - 2 / t := sub_pos.mpr ((div_lt_one ht0).mpr ht)
    have hw : 0 < l - k := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show t * (4 * (1 - 2 / t)) = 4 * (t - 2) by field_simp]
    linarith
  exact add_le_add (add_le_add h1 h2)
    (div_le_div_of_nonneg_left hd (by positivity) (by nlinarith [sq_nonneg q]))

/-- Geometry of the grid, including the first possible two-cell loss.
The odd integer endpoint at q = 1 is covered by the integer inequalities. -/
theorem hull_geometry {t : ℝ} {q : ℕ} (hq : 0 < q) (ht : 7 * (q : ℝ) ≤ 2 * t) :
    (7 : ℝ) * q ≤ (⌊2 * t⌋ : ℝ) ∧
    3 * (q : ℝ) ≤ (⌊2 * t⌋ : ℝ) - (⌈t⌉ : ℝ) ∧
    2 * t ≤ 2 * ((⌊2 * t⌋ : ℝ) - (⌈t⌉ : ℝ)) + 3 := by
  have h : 7 * (q : ℤ) ≤ ⌊2 * t⌋ := Int.le_floor.mpr (by push_cast; exact ht)
  have h' : 2 * ⌈t⌉ < ⌊2 * t⌋ + 3 := by
    have : (2 : ℝ) * (⌈t⌉ : ℝ) < (⌊2 * t⌋ : ℝ) + 3 := by
      linarith only [Int.ceil_lt_add_one t, Int.lt_floor_add_one (2 * t)]
    exact_mod_cast this
  have hw : 3 * (q : ℤ) ≤ ⌊2 * t⌋ - ⌈t⌉ := by omega
  have hu : 2 * (⌈t⌉ : ℝ) ≤ (⌊2 * t⌋ : ℝ) + 2 := by
    exact_mod_cast (show 2 * ⌈t⌉ ≤ ⌊2 * t⌋ + 2 by omega)
  exact ⟨by exact_mod_cast h, by exact_mod_cast hw,
    by linarith only [hu, Int.lt_floor_add_one (2 * t)]⟩

/-- Exact threshold for the envelope with the count-only curvature bound.
This equivalence concerns the upper bound and makes no converse claim about the floor. -/
theorem hullCost_le_one_iff {t : ℝ} {q N : ℕ} (hq : 0 < q)
    (ht : 7 * (q : ℝ) ≤ 2 * t) :
    hullCost ((N : ℝ) * (N - 1 : ℝ)) t q ⌈t⌉ ⌊2 * t⌋ ≤ 1 ↔ N ≤ 3 * q := by
  let k := (⌈t⌉ : ℝ)
  let l := (⌊2 * t⌋ : ℝ)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have ht0 : 0 < t := by linarith
  have hk : t ≤ k := Int.le_ceil _
  have hl : l ≤ 2 * t := Int.floor_le _
  have hl' : 2 * t < l + 1 := Int.lt_floor_add_one _
  obtain ⟨h1, h2, h3⟩ := hull_geometry hq ht
  change 7 * (q : ℝ) ≤ l at h1
  change 3 * (q : ℝ) ≤ l - k at h2
  change 2 * t ≤ 2 * (l - k) + 3 at h3
  have hk0 : 0 < k := ht0.trans_le hk
  have hl0 : 0 < l := by linarith
  have hd : 0 < l - k := by linarith
  change t ^ 2 / (2 * k * l) + t / (4 * (l - k)) +
    (N : ℝ) * (N - 1 : ℝ) / (18 * (q : ℝ) ^ 2) ≤ 1 ↔ _
  constructor
  · intro hc
    have ha : t / (4 * k) ≤ t ^ 2 / (2 * k * l) := by
      field_simp
      linarith
    have hb : 1 / 2 ≤ t / (4 * k) + t / (4 * (l - k)) := by
      field_simp
      nlinarith only [sq_nonneg (l - 2 * k), mul_le_mul_of_nonneg_right hl hl0.le]
    have he : (N : ℝ) * (N - 1 : ℝ) ≤ 9 * (q : ℝ) ^ 2 := by
      have hy : (N : ℝ) * (N - 1 : ℝ) / (18 * (q : ℝ) ^ 2) ≤ 1 / 2 := by linarith only [hc, ha, hb]
      linarith only [(div_le_iff₀ (by positivity)).mp hy]
    by_contra! hn
    have hn' : 3 * (q : ℝ) + 1 ≤ N := by exact_mod_cast (show 3 * q + 1 ≤ N by omega)
    nlinarith only [he, hq0, mul_le_mul hn' (by linarith : 3 * (q : ℝ) ≤ (N : ℝ) - 1)
      (by positivity) (Nat.cast_nonneg N)]
  · intro hn
    have ha : t ^ 2 / (2 * k * l) ≤ 1 / 4 + 1 / (28 * q) := by
      calc
        _ ≤ t / (2 * l) := by field_simp; linarith
        _ ≤ 1 / 4 + 1 / (4 * l) := by field_simp; linarith
        _ ≤ _ := add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hb : t / (4 * (l - k)) ≤ 1 / 4 + 1 / (8 * q) := by
      field_simp
      linarith only [h2, mul_le_mul_of_nonneg_left h3 hq0.le]
    have hc : (N : ℝ) * (N - 1 : ℝ) / (18 * (q : ℝ) ^ 2) ≤ 1 / 2 - 1 / (6 * q) := by
      have hn' : (N : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast hn
      have hp : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hm := mul_nonneg (sub_nonneg.mpr hn')
        (show 0 ≤ 3 * (q : ℝ) + N - 1 by linarith [Nat.cast_nonneg (α := ℝ) N])
      field_simp
      linarith only [hm]
    have he : 1 / (28 * (q : ℝ)) + 1 / (8 * q) ≤ 1 / (6 * q) := by
      field_simp
      norm_num
    linarith only [ha, hb, hc, he]

end RiemannResearch.Analysis.FejerBandwidthAverage
