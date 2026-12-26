import RiemannResearch.Analysis.PrescribedHardyDescendants
import RiemannResearch.Analysis.HardySignPairBudget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A pair of band-limited bounds for the unit-cell six-moment problem

The applied input is the restricted-support theorem in Lagarias and Rodgers,
https://arxiv.org/abs/1905.12123, Theorem 2.4. The external Fourier argument
is recorded in THEOREM_CATALOG_SIX_MOMENT_20261226.md. Here we certify
the pointwise comparisons, cost inequalities and implication from the
individual moment bounds to a positive lower bound at prescribed offsets.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy
open MontgomeryPositiveGap

private theorem low_polynomial {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1 / 2) :
    1 - x ≤ ((1 - 2 * x ^ 2 / 3) * (1 - 12 * x ^ 2 / 25)) ^ 2 := by
  let u := 1 - 2 * x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : u ≤ 1 := by dsimp [u]; linarith
  let Q := 5856 - 484 * u - 975 * u ^ 2 + 69 * u ^ 3 + 63 * u ^ 4 - 9 * u ^ 5
  have hq : 0 ≤ Q := by
    dsimp only [Q]
    linarith [pow_le_one₀ hu hu' (n := 2),pow_le_one₀ hu hu' (n := 5),
      show 0 ≤ u ^ 3 by positivity, show 0 ≤ u ^ 4 by positivity]
  have he : ((1 - 2 * x ^ 2 / 3) * (1 - 12 * x ^ 2 / 25)) ^ 2 - (1 - x) =
      x * (850 + 5880 * u + u ^ 2 * Q) / 11250 := by
    dsimp only [Q,u]
    ring
  rw [← sub_nonneg,he]
  positivity

private theorem high_polynomial {y : ℝ} (hy : 0 ≤ y) (hb : y ≤ 1 / 2) :
    y * (2 - y) ^ 2 ≤
      ((1 + y) * (1 - 2 * y ^ 2 / 3) * (1 - 19 * (1 - y) ^ 2 / 40)) ^ 2 := by
  let u := 4 * y - 1
  have hu : |u| ≤ 1 := by dsimp [u]; rw [abs_le]; constructor <;> linarith
  have h (n : ℕ) : -1 ≤ u ^ n ∧ u ^ n ≤ 1 :=
    abs_le.mp (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu)
  let Q := 705710229 - 375415784 * u - 40221070 * u ^ 2 + 14849004 * u ^ 3 +
    2870594 * u ^ 4 - 209000 * u ^ 5 - 57171 * u ^ 6 + 722 * u ^ 7 + 361 * u ^ 8
  have hq : 0 ≤ Q := by
    dsimp only [Q]
    linarith [(abs_le.mp hu).2,(h 2).2,(h 3).1,(h 4).1,(h 5).2,(h 6).2,(h 7).1,(h 8).1]
  have he : ((1 + y) * (1 - 2 * y ^ 2 / 3) * (1 - 19 * (1 - y) ^ 2 / 40)) ^ 2 -
      y * (2 - y) ^ 2 = (18846625 + 7475090 * u + u ^ 2 * Q) / 3774873600 := by
    dsimp only [Q,u]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (add_nonneg (by linarith [(abs_le.mp hu).1]) (by positivity)) (by norm_num)

/-- Interior formula for the inverse transform of
(1 + (21/40) cos(2πu)) on the interval [-1/2,1/2]. -/
def unitRoot (x : ℝ) : ℝ :=
  Real.sinc (Real.pi * x) * (1 - 19 * x ^ 2 / 40) / (1 - x ^ 2)

theorem unit_majorant {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    1 - x ≤ unitRoot x ^ 2 := by
  rcases hx.eq_or_lt with h|hp
  · subst x
    norm_num [unitRoot]
  have hp2 : 0 < 1 - x ^ 2 := by nlinarith
  have hu : 0 < 1 - 19 * x ^ 2 / 40 := by linarith
  have hπ : 0 < Real.pi * x := by positivity
  unfold unitRoot
  rw [Real.sinc_of_ne_zero hπ.ne']
  rcases le_or_gt x (1 / 2) with hb|hb
  · refine (low_polynomial hx hb).trans (pow_le_pow_left₀
      (mul_nonneg (by linarith) (by linarith)) ?_ 2)
    rw [le_div_iff₀ hp2]
    have h1 : (1 - x ^ 2) * (1 - 2 * x ^ 2 / 3) ≤
        Real.sin (Real.pi * x) / (Real.pi * x) := by
      rw [le_div_iff₀ hπ,mul_comm]
      exact sin_bound hx hx'.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hu.le)
    linarith [mul_le_mul_of_nonneg_left
      (show 1 - 12 * x ^ 2 / 25 ≤ 1 - 19 * x ^ 2 / 40 by nlinarith)
      (show 0 ≤ (1 - x ^ 2) * (1 - 2 * x ^ 2 / 3) from mul_nonneg hp2.le (by linarith))]
  · let y := 1 - x
    have hy : 0 < y := by dsimp [y]; linarith
    have hy' : y ≤ 1 / 2 := by dsimp [y]; linarith
    have hl : (1 + y) * (1 - 2 * y ^ 2 / 3) / (2 - y) ≤
        Real.sin (Real.pi * x) / (Real.pi * x) / (1 - x ^ 2) := by
      have hsin := sin_bound hy.le (show y ≤ 1 by linarith)
      rw [show Real.pi * y = Real.pi - Real.pi * x by dsimp [y]; ring,
        Real.sin_pi_sub] at hsin
      rw [le_div_iff₀ hp2, le_div_iff₀ hπ]
      refine le_trans (le_of_eq ?_) hsin
      dsimp [y]
      have hxy : 0 < 2 - (1 - x) := by linarith
      field_simp
      ring
    have h2 := high_polynomial hy.le hy'
    rw [show 1 - y = x by dsimp [y]; ring] at h2
    rw [show Real.sin (Real.pi * x) / (Real.pi * x) * (1 - 19 * x ^ 2 / 40) /
        (1 - x ^ 2) = Real.sin (Real.pi * x) / (Real.pi * x) / (1 - x ^ 2) *
        (1 - 19 * x ^ 2 / 40) by ring]
    have hl' : 0 ≤ (1 + y) * (1 - 2 * y ^ 2 / 3) / (2 - y) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by linarith)
    refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg hl' hu.le)
      (mul_le_mul_of_nonneg_right hl hu.le) 2)
    rw [div_mul_eq_mul_div, div_pow,le_div_iff₀ (pow_pos (by linarith : 0 < 2 - y) 2)]
    exact h2

private theorem reciprocal_step {c d r z : ℝ} (_hc : 0 ≤ c) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (hd : 0 ≤ d) (he : d ≤ c + r) :
    1 - z * r ≤ (1 + c * z) / (1 + d * z) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right he hz, show 0 ≤ z ^ 2 * r * d by positivity]

private theorem tail_upper {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    (∏ j ∈ Finset.range n, (1 - x ^ 2 / ((j : ℝ) + 2) ^ 2)) ≤
      1 / (1 + (7 / 12 - 1 / ((n : ℝ) + 2)) * x ^ 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.prod_range_one]
    norm_num
    field_simp
    nlinarith [sq_nonneg (x ^ 2)]
  | succ n hn ih =>
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    let c := 7 / 12 - 1 / ((n : ℝ) + 2)
    let d := 7 / 12 - 1 / ((n : ℝ) + 1 + 2)
    have hc : 0 ≤ c := by
      dsimp [c]
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      linarith
    have hd : 0 ≤ d := by
      dsimp [d]
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      linarith
    have he : d ≤ c + 1 / ((n : ℝ) + 2) ^ 2 := by
      dsimp [c,d]
      field_simp
      nlinarith
    have h1 : 0 ≤ 1 - x ^ 2 / ((n : ℝ) + 2) ^ 2 := by
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      nlinarith
    rw [Finset.prod_range_succ, Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right ih h1).trans ?_
    have h2 := reciprocal_step hc (sq_nonneg x) (by positivity) hd he
    rw [← div_eq_mul_one_div] at h2
    refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (1 + c * x ^ 2))).trans ?_
    change 1 / (1 + c * x ^ 2) * ((1 + c * x ^ 2) / (1 + d * x ^ 2)) ≤ 1 / (1 + d * x ^ 2)
    field_simp
    exact le_rfl

theorem sinc_upper {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    Real.sinc (Real.pi * x) ≤ (1 - x ^ 2) / (1 + 5 / 9 * x ^ 2) := by
  rcases hx.eq_or_lt with h|hp
  · subst x
    norm_num
  have hπ : 0 < Real.pi * x := by positivity
  rw [Real.sinc_of_ne_zero hπ.ne',div_le_iff₀ hπ,mul_comm _ (Real.pi * x)]
  apply le_of_tendsto (Real.tendsto_euler_sin_prod x)
  filter_upwards [eventually_ge_atTop 35] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 34 ≤ (m : ℝ) := by exact_mod_cast (show 34 ≤ m by omega)
  have hc : 5 / 9 ≤ 7 / 12 - 1 / ((m : ℝ) + 2) := by
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, zero_add, one_pow, div_one, Nat.cast_succ, add_assoc,
    show (1 : ℝ) + 1 = 2 by norm_num]
  apply mul_le_mul_of_nonneg_left _ hπ.le
  rw [mul_comm _ (1 - x ^ 2),div_eq_mul_one_div (1 - x ^ 2)]
  refine mul_le_mul_of_nonneg_left ((tail_upper hx hx'.le m (by omega)).trans ?_) (by nlinarith)
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_right hc (sq_nonneg x)) 1)

theorem unit_minorant {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    21 / 25 * (1 + x) * (Real.sinc (Real.pi * x) / (1 - x ^ 2)) ^ 2 < 1 := by
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hs : 0 ≤ Real.sinc (Real.pi * x) := by
    rcases hx.eq_or_lt with h|h
    · subst x
      simp
    rw [Real.sinc_of_ne_zero (by positivity)]
    have hl := sin_bound hx hx'.le
    exact div_nonneg (le_trans (mul_nonneg (by positivity)
      (mul_nonneg hx2.le (by linarith))) hl) (by positivity)
  have hu : Real.sinc (Real.pi * x) / (1 - x ^ 2) ≤ 1 / (1 + 5 / 9 * x ^ 2) := by
    rw [div_le_iff₀ hx2, mul_comm _ (1 - x ^ 2), ← div_eq_mul_one_div]
    exact sinc_upper hx hx'
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg hs hx2.le) hu 2) (by positivity)) ?_
  rw [div_pow,one_pow,← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x - 189 / 500),sq_nonneg (x ^ 2)]

def unitCost : ℝ := 1 / 3 - (21 / 40) / Real.pi ^ 2 +
  (21 / 40) ^ 2 * (1 / 2 - 1 / (4 * Real.pi ^ 2))

def shiftCost (q : ℝ) : ℝ := 21 / 25 *
  (1 - (q ^ 2 - 2) / (2 * Real.pi ^ 2 * q ^ 2 * (q ^ 2 - 1)))

theorem unitCost_lt : unitCost < 103 / 250 := by
  have hpi := Real.pi_lt_d2
  have hp := Real.pi_pos
  unfold unitCost
  field_simp
  nlinarith

theorem shiftCost_ge {q : ℝ} (hq : 2 ≤ q) : 749 / 900 ≤ shiftCost q := by
  have h2 : 4 ≤ q ^ 2 := by nlinarith
  have hπ : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hu : (q ^ 2 - 2) / (2 * Real.pi ^ 2 * q ^ 2 * (q ^ 2 - 1)) ≤ 1 / 108 := by
    have h3 : 0 < q ^ 2 - 1 := by linarith
    rw [div_le_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_right hπ (show 0 ≤ q ^ 2 * (q ^ 2 - 1) by positivity)
    linarith [mul_nonneg (show 0 ≤ q ^ 2 - 3 by linarith) (show 0 ≤ q ^ 2 - 4 by linarith)]
  unfold shiftCost
  linarith

/-- The exact signed six-moment quantity for two equal-width windows. -/
def six (T a b δ : ℝ) : ℝ :=
  contrast T a (a + δ) b (b + δ) - moment T a (a + δ) - moment T b (b + δ)

/-- These inequalities are required only to fixed accuracy. They are derived
from the external restricted-support theorem on paper. -/
def UnitComparison (a b : ℝ) : Prop :=
  ∀ᶠ T : ℝ in atTop,
    moment T a (a + 1) ≤ unitCost + 1 / 20000 ∧
    moment T b (b + 1) ≤ unitCost + 1 / 20000 ∧
    shiftCost (b - a) - 1 / 20000 ≤ contrast T a (a + 1) b (b + 1)

theorem six_unit {a b : ℝ} (hq : 2 ≤ b - a) (h : UnitComparison a b) :
    ∀ᶠ T : ℝ in atTop, 1 / 125 ≤ six T a b 1 := by
  filter_upwards [h] with T hT
  unfold six
  linarith [hT.1,hT.2.1,hT.2.2,unitCost_lt,shiftCost_ge hq]

theorem unit_flips (j : Fin 2 → ℤ) (hj : j 0 + 2 ≤ j 1)
    (h : UnitComparison (left 0 (j 0)) (left 0 (j 1))) :
    ∀ᶠ T : ℝ in atTop, 1 / 125 ≤ (heightMeasure T).real (flips T 0 j) := by
  have hq : 2 ≤ left 0 (j 1) - left 0 (j 0) := by
    have h' : (j 0 : ℝ) + 2 ≤ j 1 := by exact_mod_cast hj
    simp only [left,width,pow_zero,mul_one]
    linarith
  have he (i : ℤ) : left 0 i + 1 = right 0 i := by simp [left,right,width]
  filter_upwards [six_unit hq h,six_moment_lower 0 j (by omega)] with T hl hu
  unfold six at hl
  rw [he,he] at hl
  exact hl.trans hu

end RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy
