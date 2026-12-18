import RiemannResearch.Analysis.PrimeAiryWindows
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryCells
open RiemannResearch.Analysis.PrimeAiryWindows

/-!
# Terminal cells and remote strips in a single tilt

The one-cell tail assumptions below use the inequalities of
KSZ.Work.LAT11.box and KSZ.Work.LAT11.two_box_upper in the AI-generated
lattice project prompted by Kołodziejek, Sorensen and Zeng,
https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/blob/73720f858a73670f0093dbc481926fa3c3893da9/Lean/KSZ/Work/LAT11.lean .
All constants are converted to fixed base units, all time gaps are
between T/4 and T, and the two signs of a strip are grouped. The
external project is not a dependency. This file proves the additional
uniform comparison over all scales, both sources and arbitrary endpoints.
-/

def center (B : ℝ) (i : ℕ) := (i : ℝ) - (B + 1)
def bins (B : ℝ) := Finset.range ⌈2 * B + 3⌉₊

theorem cover_terminal {B y : ℝ} (_hb : 1 ≤ B) (hy : |y| ≤ B + 1) :
    ∃ i ∈ bins B, |center B i| ≤ B + 2 ∧ |y - center B i| ≤ 1 := by
  obtain ⟨h1,h2⟩ := abs_le.mp hy
  let i := ⌊y + (B + 1)⌋₊
  have hi : (i : ℝ) ≤ y + (B + 1) := Nat.floor_le (by linarith)
  have hj : y + (B + 1) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨i, Finset.mem_range.mpr ?_, ?_, ?_⟩
  · have hlt : (i : ℝ) < (⌈2 * B + 3⌉₊ : ℝ) := by
      linarith [Nat.le_ceil (2 * B + 3)]
    exact_mod_cast hlt
  · unfold center
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · unfold center
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem bin_count {B C : ℝ} (hb : 1 ≤ B) (hc : 6 ≤ C) :
    ((bins B).card : ℝ) ≤ C * B ^ 2 := by
  rw [bins, Finset.card_range]
  have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * B + 3)
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg B), sq_nonneg (B - 1)]

/-- A row includes any number of feasible triples, indexed by p. The
scale t is the cube root of its duration, and the three scores are
divided by t. The functions a and b are the affine terms for the two
consecutive segments at terminal velocity correction u. -/
structure Row (Ω : Type*) where
  valid : ℕ → Prop
  t : ℝ
  ht : 1 ≤ t
  l : ℝ
  r : ℝ
  Z : ℝ
  hl : 1 / 4 ≤ l
  hi : l ≤ 1 / 2
  hr : r ^ 3 = l ^ 2
  y : ℕ → ℝ
  z : ℕ → ℝ
  bounded : ∀ p, valid p → |z p| ≤ Z
  whole : Ω → ℕ → ℝ
  left : Ω → ℕ → ℝ
  right : Ω → ℕ → ℝ
  a : ℝ → ℕ → ℝ
  b : ℝ → ℕ → ℝ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {C c K : ℝ} {J : ℕ}

def Row.need (R : Row Ω) (B : ℝ) (p : ℕ) :=
  R.valid p ∧ |R.y p| ≤ B + 1 ∧ R.r * B ≤ |R.z p|

def Row.loss (R : Row Ω) (ω : Ω) (p : ℕ) :=
  (R.whole ω p - R.left ω p - R.right ω p) * R.t

def Row.width (R : Row Ω) (B : ℝ) := ⌈R.Z + B + 3⌉₊

def Row.strip (R : Row Ω) (p : ℕ) (u : ℝ) (m : ℕ) :=
  |(|R.z p - R.l * u|) - (m : ℝ)| ≤ 1

omit [MeasurableSpace Ω] in
theorem Row.cover_strip (R : Row Ω) {B u : ℝ} {p : ℕ}
    (hp : R.valid p) (hu : |u| ≤ B + 2) :
    ∃ m < R.width B, R.strip p u m := by
  let d := |R.z p - R.l * u|
  have hx : d ≤ R.Z + B + 2 := by
    have he := abs_sub (R.z p) (R.l * u)
    rw [abs_mul, abs_of_nonneg (by linarith [R.hl] : 0 ≤ R.l)] at he
    unfold d
    linarith [R.bounded p hp, mul_le_of_le_one_left (abs_nonneg u) (by linarith [R.hi] : R.l ≤ 1)]
  have hd : (⌊d⌋₊ : ℝ) ≤ d := Nat.floor_le (abs_nonneg _)
  have hi : (⌊d⌋₊ : ℝ) < (⌈R.Z + B + 3⌉₊ : ℝ) := by
    linarith [Nat.le_ceil (R.Z + B + 3)]
  refine ⟨⌊d⌋₊, ?_, ?_⟩
  · unfold width
    exact_mod_cast hi
  · change |d - (⌊d⌋₊ : ℝ)| ≤ 1
    have := Nat.lt_floor_add_one d
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Translating the strip center to the earlier site costs at most
one unit of the transverse coordinate. -/
theorem strip_offset {d : ℝ} {m : ℕ} (h : |(|d|) - (m : ℝ)| ≤ 1) :
    ∃ x : ℝ, |x| ≤ 2 ∧ |d - x| = (m : ℝ) := by
  by_cases hd : 0 ≤ d
  · rw [abs_of_nonneg hd] at h
    refine ⟨d - m, by linarith, ?_⟩
    rw [sub_sub_cancel, abs_of_nonneg (Nat.cast_nonneg _)]
  · rw [abs_of_neg (lt_of_not_ge hd)] at h
    refine ⟨d + m, ?_, ?_⟩
    · rw [show -d - (m : ℝ) = -(d + m) by ring, abs_neg] at h
      linarith
    · rw [show d - (d + m) = -(m : ℝ) by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

/-- At each terminal center u and each absolute strip m, a fixed
collection of boxes suffices. The m = 0 event includes the lower bound
for the entire segment. No joint probability bound is assumed. -/
structure Cells (μ : Measure Ω) (C c K : ℝ) (J : ℕ) where
  hC : 6 ≤ C
  hk : 1 ≤ K
  row : ℕ → Row Ω
  D : ℕ → ℕ → ℕ → Set Ω
  meas : ∀ j < J, ∀ i ∈ bins (radius K j), ∀ m < (row j).width (radius K j),
    MeasurableSet (D j i m)
  tail : ∀ j < J, ∀ i ∈ bins (radius K j), ∀ m < (row j).width (radius K j),
    μ.real (D j i m) ≤ C * Real.exp (-(c * (radius K j + (m : ℝ))))
  one : ∀ j < J, ∀ i ∈ bins (radius K j), ∀ ω ∉ D j i 0, ∀ p,
    let R := row j
    let B := radius K j
    let u := center B i
    R.valid p → |R.y p - u| ≤ 1 →
      -(C * B) ≤ R.whole ω p - (R.a u p + R.b u p)
  two : ∀ j < J, ∀ i ∈ bins (radius K j), ∀ m < (row j).width (radius K j),
    ∀ ω ∉ D j i m, ∀ p,
    let R := row j
    let B := radius K j
    let u := center B i
    R.valid p → |R.y p - u| ≤ 1 → R.strip p u m →
      R.left ω p - R.a u p ≤ C * (B + (m : ℝ)) - c * (m : ℝ) ^ 2 ∧
      R.right ω p - R.b u p ≤ C * (B + (m : ℝ)) - c * (m : ℝ) ^ 2

def Cells.strips (U : Cells μ C c K J) : Strips μ C c K J where
  cells j := bins (radius K j)
  count j _ := (U.row j).width (radius K j)
  fail := U.D
  card _ _ := bin_count (U.hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) U.hC
  measurable := U.meas
  tail := U.tail

omit [IsProbabilityMeasure μ] in
/-- Build the tilted score comparison for every feasible outside
visit from fixed-box inequalities. No union over targets or sites. -/
theorem Cells.frame (U : Cells μ C c K J) {ω : Ω} (ok : U.strips.clean ω)
    (j : ℕ) (hj : j < J) (p : ℕ) (hp : (U.row j).need (radius K j) p) :
    Nonempty (Tilt C c (radius K j) (U.row j).t ((U.row j).loss ω p)) := by
  let R := U.row j
  let B := radius K j
  have hb : 1 ≤ B := U.hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  obtain ⟨i, hi, hu, hy⟩ := cover_terminal hb hp.2.1
  let u := center B i
  obtain ⟨m, hm, hs⟩ := R.cover_strip hp.1 hu
  have ha := U.one j hj i hi ω (ok j hj i hi 0 (lt_of_le_of_lt (Nat.zero_le m) hm))
    p hp.1 hy
  obtain ⟨hd,he⟩ := U.two j hj i hi m hm ω (ok j hj i hi m hm) p hp.1 hy hs
  obtain ⟨x,hx,ex⟩ := strip_offset (d := R.z p - R.l * u) hs
  refine ⟨⟨x, u, R.z p, R.l, R.r, R.whole ω p, R.left ω p, R.right ω p, R.a u p,
    R.b u p, (m : ℝ), rfl, R.hl, R.hi, R.hr, hx, hu, hp.2.2, ha, ?_, ?_⟩⟩
  · rw [← sq_abs (R.z p - R.l * u - x), ex]
    exact hd
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact he

theorem Cells.uniform (U : Cells μ C c K J) (hc : 0 < c) (hw : Large C c K) :
    ∃ F : Set Ω, MeasurableSet F ∧
      μ.real F ≤ cost (inflate C c) c / K * Real.exp (-(c / 2 * K)) ∧
      ∀ ω ∉ F, ∀ j < J, ∀ p, (U.row j).need (radius K j) p →
        c / 6400 * (U.row j).t * radius K j ^ 2 ≤ (U.row j).loss ω p := by
  have hC : 0 ≤ C := by linarith [U.hC]
  obtain ⟨F,hF,hb,hclean⟩ := U.strips.uniform hC hc U.hk
  refine ⟨F,hF,hb,?_⟩
  intro ω hω j hj p hp
  obtain ⟨T⟩ := U.frame (hclean ω hω) j hj p hp
  have hs : K ≤ radius K j := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact T.gap hc hC ⟨hw.1.trans hs, hw.2.trans (mul_le_mul_of_nonneg_left hs hc.le)⟩
    (zero_le_one.trans (U.row j).ht)

omit [IsProbabilityMeasure μ] in
/-- To supply one event of Cells, take the two segment tests for
each sign of the strip center and, for m = 0, the whole-box test.
An unused slot can be the empty set. -/
theorem group_five {B : ℝ} {m : ℕ} (bad : ℕ → Set Ω)
    (hmeas : ∀ i < 5, MeasurableSet (bad i))
    (htail : ∀ i < 5, μ.real (bad i) ≤ C / 5 * Real.exp (-(c * (B + (m : ℝ))))) :
    MeasurableSet (⋃ i ∈ Finset.range 5, bad i) ∧
    μ.real (⋃ i ∈ Finset.range 5, bad i) ≤ C * Real.exp (-(c * (B + (m : ℝ)))) := by
  refine ⟨MeasurableSet.biUnion (Finset.range 5).countable_toSet
    (fun i hi => hmeas i (Finset.mem_range.mp hi)), ?_⟩
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i hi => htail i (Finset.mem_range.mp hi))).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  norm_num
  ring_nf
  linarith

/-- Fixed-unit conversion of the two-box upper estimate, for
T = t³, displacement β t² m, and score multiplier γ. -/
theorem normalize_upper {t β γ B V P C₀ c₀ : ℝ} {m : ℕ}
    (ht : 0 < t) (hγ : 0 < γ) (hb : 0 ≤ B)
    (hC : γ * C₀ ≤ C) (hc : c ≤ γ * c₀ * β ^ 2)
    (h : V - P ≤ C₀ * (B + (m : ℝ)) * t - c₀ * (β * t ^ 2 * m) ^ 2 / t ^ 3) :
    γ * V / t - γ * P / t ≤ C * (B + (m : ℝ)) - c * (m : ℝ) ^ 2 := by
  have e : γ * (C₀ * (B + (m : ℝ)) * t - c₀ * (β * t ^ 2 * m) ^ 2 / t ^ 3) / t =
      γ * C₀ * (B + (m : ℝ)) - γ * c₀ * β ^ 2 * (m : ℝ) ^ 2 := by
    field_simp
  rw [← sub_div, ← mul_sub]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hγ.le) ht.le).trans ?_
  rw [e]
  exact sub_le_sub (mul_le_mul_of_nonneg_right hC (by positivity))
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _))


end RiemannResearch.Analysis.PrimeAiryCells
