import RiemannResearch.Analysis.PrimeAiryCut
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Filter MeasureTheory Set Topology
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryWindows
open RiemannResearch.Analysis.PrimeAiryCut

/-!
# Nested tilted boxes for the prime-phase lattice program

Source: KPZ_Simultaneous_Scaling, pp. 2–4, and the box and global
estimates in Lemmas 4.2–4.3 of the AI-generated lattice manuscript
prompted by Kołodziejek, Sorensen and Zeng, revision 73720f85,
https://github.com/EvSorensen/DL-convergence-generalized-lattice-models .
The analytic estimates for one box are input. We also give a direct
proof of the split deficit using a single affine tilt for all three
scores, which avoids a uniform sharp expansion in the remote region.
-/

/-- B = K + j. An extra doubling dominates the cubic Taylor loss.
Time is measured in cube-root units. -/
theorem cubic_step {B t u : ℝ} (hb : 32 ≤ B) (ht : 0 < t) (hu : 0 < u)
    (dbl : 2 * t ^ 3 ≤ u ^ 3) :
    (B + 1) ^ 3 / u ≤ B ^ 3 / t := by
  have hbu : (B + 1) ^ 3 ≤ (9 / 8 : ℝ) * B ^ 3 := by
    have h : 0 ≤ B - 32 := by linarith
    nlinarith [sq_nonneg (B - 32), pow_nonneg h 3]
  have htu : (9 / 8 : ℝ) * t ≤ u := by
    by_contra! h
    have hh : u ^ 3 ≤ (9 / 8 * t) ^ 3 := by gcongr
    linarith [pow_pos ht 3]
  rw [div_le_div_iff₀ hu ht]
  linarith [mul_le_mul_of_nonneg_right hbu ht.le,
    mul_le_mul_of_nonneg_left htu (pow_nonneg (by linarith : 0 ≤ B) 3)]

def radius (K : ℝ) (j : ℕ) := K + (j : ℝ)

theorem cubic_uniform {K : ℝ} {t : ℕ → ℝ} {J : ℕ}
    (hk : 32 ≤ K) (ht : ∀ i ≤ J, 0 < t i)
    (dbl : ∀ i < J, 2 * (t i) ^ 3 ≤ t (i + 1) ^ 3) :
    ∀ i ≤ J, (radius K i) ^ 3 / t i ≤ K ^ 3 / t 0 := by
  intro i
  induction i with
  | zero => simp [radius]
  | succ i ih =>
    intro hi
    have hi' : i < J := hi
    rw [show radius K i.succ = radius K i + 1 by simp [radius, add_assoc]]
    exact (cubic_step (by unfold radius; linarith [Nat.cast_nonneg (α := ℝ) i])
      (ht i hi'.le) (ht _ hi) (dbl i hi')).trans (ih hi'.le)

theorem cubic_vanish {K : ℝ} {t : ℕ → ℕ → ℝ} {J : ℕ → ℕ}
    (hk : 32 ≤ K) (h0 : Tendsto (fun n => t n 0) atTop atTop)
    (ht : ∀ᶠ n in atTop, ∀ i ≤ J n, 0 < t n i)
    (dbl : ∀ᶠ n in atTop, ∀ i < J n, 2 * (t n i) ^ 3 ≤ t n (i + 1) ^ 3)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ≤ J n, radius K i ^ 3 / t n i < ε := by
  filter_upwards [ht, dbl, (tendsto_const_nhds.div_atTop (a := K ^ 3) h0).eventually
    (gt_mem_nhds he)] with n hp hd h i hi
  exact lt_of_le_of_lt (cubic_uniform hk hp hd i hi) h

/-- From a tilted-plane box, its tangency error, and the cubic shape
remainder. All constants are in fixed base units. -/
theorem sharp_cell {U plane shape q t B C : ℝ}
    (hb : 1 ≤ B) (hc : 0 ≤ C)
    (box : |U - plane| ≤ C * B)
    (tangent : |plane - shape| ≤ C)
    (taylor : |shape + q| ≤ C * (B ^ 3 / t)) (small : B ^ 3 / t ≤ 1) :
    |U + q| ≤ 3 * C * B := by
  have h := mul_le_mul_of_nonneg_left small hc
  have hl := mul_le_mul_of_nonneg_left hb hc
  rw [abs_le] at box tangent taylor ⊢
  constructor <;> linarith

/-- The actual earlier radius multiplier r is l^(2/3). -/
theorem radius_gain {l r : ℝ} (hl : 1 / 4 ≤ l) (hi : l ≤ 1 / 2)
    (hr : r ^ 3 = l ^ 2) : l + 1 / 20 ≤ r := by
  have hr0 : 0 ≤ r := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) h.le
    nlinarith [sq_nonneg (l - 1 / 4)]
  have : 6/5 * l ≤ r := by
    by_contra! h
    have h3 : r ^ 3 ≤ (6/5 * l) ^ 3 := by gcongr
    linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg l),
      sq_nonneg (l - 1 / 4)]
  linarith

theorem displaced {x z y₀ l r B : ℝ} (hb : 120 ≤ B) (hl : 1 / 4 ≤ l)
    (hi : l ≤ 1 / 2) (hr : r ^ 3 = l ^ 2) (hx : |x| ≤ 2)
    (hy : |y₀| ≤ B + 2) (hz : r * B ≤ |z|) :
    B / 40 ≤ |z - l * y₀ - x| := by
  have ha := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ l)
  have hh := mul_le_mul_of_nonneg_right (radius_gain hl hi hr) (by linarith : 0 ≤ B)
  have hu : |z| ≤ |z - l * y₀ - x| + |x| + |l * y₀| := by
    calc
      _ = |(z - l * y₀ - x + x) + l * y₀| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ l)] at hu
  linarith

/-- Linearizing the logarithmic loss costs a constant multiple of B. -/
theorem absorb {C c B : ℝ} (hc : 0 < c) (hcB : C ≤ c * B)
    (hC : 0 ≤ C) (w : ℝ) :
    C * (B + |w|) - c * w ^ 2 ≤ 2 * C * B - c / 2 * w ^ 2 := by
  apply le_of_mul_le_mul_left _ hc
  nlinarith [sq_nonneg (c * |w| - C), mul_le_mul_of_nonneg_left hcB hC,
    congrArg (fun t : ℝ => c ^ 2 * t) (sq_abs w)]

/-- One raw comparison. The two centering terms can be arbitrary.
Changing the affine plane does not incur a Taylor remainder. -/
structure Tilt (C c B t score : ℝ) where
  x : ℝ
  u : ℝ
  z : ℝ
  l : ℝ
  r : ℝ
  whole : ℝ
  left : ℝ
  right : ℝ
  firstPlane : ℝ
  lastPlane : ℝ
  lastMove : ℝ
  base : score = (whole - left - right) * t
  hl : 1 / 4 ≤ l
  hi : l ≤ 1 / 2
  hr : r ^ 3 = l ^ 2
  hx : |x| ≤ 2
  hu : |u| ≤ B + 2
  outside : r * B ≤ |z|
  box : -(C * B) ≤ whole - (firstPlane + lastPlane)
  before : left - firstPlane ≤ C * (B + |z - l * u - x|) - c * (z - l * u - x) ^ 2
  after : right - lastPlane ≤ C * (B + |lastMove|) - c * lastMove ^ 2

def Large (C c B : ℝ) : Prop := 120 ≤ B ∧ 32000 * C ≤ c * B

theorem Tilt.gap {C c B t score : ℝ} (h : Tilt C c B t score)
    (hc : 0 < c) (hC : 0 ≤ C) (hB : Large C c B) (ht : 0 ≤ t) :
    c / 6400 * t * B ^ 2 ≤ score := by
  obtain ⟨hb, hbig⟩ := hB
  have hcb : C ≤ c * B := by linarith
  have hd := displaced hb h.hl h.hi h.hr h.hx h.hu h.outside
  have hd2 : (B/40)^2 ≤ (h.z - h.l*h.u - h.x)^2 := by
    rw [← sq_abs (h.z - _ - _)]
    exact pow_le_pow_left₀ (by linarith : 0 ≤ B / 40) hd 2
  have ha := h.before.trans (absorb hc hcb hC _)
  have hu := h.after.trans (absorb hc hcb hC _)
  rw [h.base, mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ ht
  have hh := mul_le_mul_of_nonneg_left hd2 hc.le
  linarith [h.box, mul_le_mul_of_nonneg_right hbig (by linarith : 0 ≤ B),
    mul_nonneg hc.le (sq_nonneg h.lastMove)]

/-- A polynomial majorant with no large-argument threshold. -/
theorem exp_four {v : ℝ} (hv : 0 ≤ v) :
    v ^ 4 * Real.exp (-v) ≤ 256 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h1 : v / 4 ≤ Real.exp (v / 4) := by linarith [Real.add_one_le_exp (v / 4)]
  have h2 : (v / 4) ^ 4 ≤ Real.exp (v / 4) ^ 4 := by gcongr
  rw [← Real.exp_nat_mul, show (↑(4:ℕ) : ℝ) * (v / 4) = v by norm_num; ring] at h2
  linarith

def bill (A : ℝ) (B : ℝ) := A * (1 / B - 1 / (B + 1))

theorem telescope (A K : ℝ) (J : ℕ) :
    (∑ j ∈ Finset.range J, bill A (radius K j)) =
      A * (1 / K - 1 / (K + (J : ℝ))) := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [radius, bill, Nat.cast_succ, ← add_assoc]
    ring

theorem paid {A K : ℝ} (ha : 0 ≤ A) (hk : 0 < K) (J : ℕ) :
    (∑ j ∈ Finset.range J, bill A (radius K j)) ≤ A / K := by
  rw [telescope, mul_sub, ← mul_div_assoc, mul_one]
  exact sub_le_self _ (by positivity)

/-- Simultaneous control of all cells at a scale, allowing quadratic
growth of their number. -/
theorem pay_cells {B C c : ℝ} (hb : 1 ≤ B) (hC : 0 ≤ C) (hc : 0 < c) :
    C * B ^ 2 * Real.exp (-(c * B)) ≤ bill (512 * C / c ^ 4) B := by
  have hp : 0 < B := by linarith
  have he := exp_four (mul_nonneg hc.le hp.le)
  have he' : B ^ 4 * Real.exp (-(c*B)) ≤ 256 / c ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hh : 1 / (2 * B ^ 2) ≤ 1 / B - 1 / (B + 1) := by
    field_simp
    linarith
  have hj := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 512 * C / c ^ 4)
  refine le_trans ?_ hj
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 2 * C) using 1 <;> ring

/-- Conditional cost of one step. At most 2 t^3 vertices can be hit,
where t is the cube root of the number of layers. -/
theorem pay_path {B t d : ℝ} (hb : 1 ≤ B) (ht : 1 ≤ t) (hd : 0 < d) :
    2 * t ^ 3 * Real.exp (-(d * t * B ^ 2)) ≤ bill (1024 / d ^ 4) B := by
  have hp : 0 < B := by linarith
  have hq : 0 < t := by linarith
  have h1 : t ^ 3 * B ^ 2 ≤ (t * B ^ 2) ^ 4 := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ ht (by decide : 3 ≤ 4))
      (show B ^ 2 ≤ (B ^ 2)^4 by
        simpa using (pow_le_pow_right₀ (one_le_pow₀ hb : 1 ≤ B ^ 2) (by decide : 1 ≤ 4)))
      (by positivity) (by positivity)
  have h2 := exp_four (by positivity : 0 ≤ d * t * B ^ 2)
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.exp (-(d * t * B ^ 2)))
  have h4 : (t * B ^ 2)^4 * Real.exp (-(d * t * B ^ 2)) ≤ 256 / d ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hh : 1 / (2 * B ^ 2) ≤ 1 / B - 1 / (B + 1) := by
    field_simp
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1024 / d ^ 4))
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left (h3.trans h4) (by norm_num : (0:ℝ) ≤ 4) using 1 <;> ring

/-- The event cost is uniform in the number of scales and includes
all simultaneous source choices, endpoint cells and time pairs. -/
structure Boxes {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C c K : ℝ) (J : ℕ) where
  cells : ℕ → Finset ℕ
  bad : ℕ → ℕ → Set Ω
  card : ∀ j < J, ((cells j).card : ℝ) ≤ C * radius K j ^ 2
  measurable : ∀ j < J, ∀ i ∈ cells j, MeasurableSet (bad j i)
  tail : ∀ j < J, ∀ i ∈ cells j, μ.real (bad j i) ≤ C * Real.exp (-(c * radius K j))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {K C c : ℝ} {J : ℕ}

def Boxes.failure (D : Boxes μ C c K J) :=
  ⋃ j ∈ Finset.range J, ⋃ i ∈ D.cells j, D.bad j i

theorem Boxes.measurable_failure (D : Boxes μ C c K J) : MeasurableSet D.failure := by
  refine MeasurableSet.biUnion (Finset.range J).countable_toSet fun j hj => ?_
  exact MeasurableSet.biUnion (D.cells j).countable_toSet
    (D.measurable j (Finset.mem_range.mp hj))

def cost (C c : ℝ) := 512 * (C * C) / (c / 2) ^ 4

theorem Boxes.uniform [IsProbabilityMeasure μ] (D : Boxes μ C c K J)
    (hC : 0 ≤ C) (hc : 0 < c) (hk : 1 ≤ K) :
    μ.real D.failure ≤ cost C c / K * Real.exp (-(c/2 * K)) := by
  have hk' : 0 < K := by linarith
  have hc' : 0 < c / 2 := by linarith
  have hcost : 0 ≤ cost C c := by unfold cost; positivity
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (paid hcost hk' J)
    (Real.exp_pos (-(c/2*K))).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  let B := radius K j
  have hbk : K ≤ B := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hb : 1 ≤ B := hk.trans hbk
  calc
    _ ≤ ∑ _i ∈ D.cells j, C * Real.exp (-(c * B)) :=
      (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum (D.tail j hj'))
    _ = ((D.cells j).card : ℝ) * (C * Real.exp (-(c * B))) := by simp
    _ ≤ C * B ^ 2 * (C * Real.exp (-(c * B))) :=
      mul_le_mul_of_nonneg_right (D.card j hj') (by positivity)
    _ = (C * C * B ^ 2 * Real.exp (-(c/2 * B))) * Real.exp (-(c/2 * B)) := by
      rw [mul_assoc (C*C*B^2), ← Real.exp_add,
        show -(c/2 * B) + -(c/2 * B) = -(c*B) by ring]
      ring
    _ ≤ _ := by
      have hx : Real.exp (-(c/2 * B)) ≤ Real.exp (-(c/2 * K)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hbk hc'.le))
      have hpay := pay_cells hb (mul_nonneg hC hC) hc'
      exact mul_le_mul hpay hx (Real.exp_pos _).le ((by positivity : 0 ≤ C*C*B^2 *
        Real.exp (-(c/2*B))).trans hpay)

theorem Boxes.good (D : Boxes μ C c K J) {ω : Ω} (hω : ω ∉ D.failure)
    (j : ℕ) (hj : j < J) (i : ℕ) (hi : i ∈ D.cells j) : ω ∉ D.bad j i := by
  intro bad
  exact hω (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, mem_iUnion₂.mpr ⟨i, hi, bad⟩⟩)

/-- The moving compact estimate with an exponentially small exceptional
set. An index p can encode the time pair and an arbitrary pair of sites. -/
theorem sharp_windows [IsProbabilityMeasure μ] {P : Type*}
    (D : Boxes μ C c K J) (hC : 0 ≤ C) (hc : 0 < c) (hk : 32 ≤ K)
    (t : ℕ → ℝ) (ht : ∀ i ≤ J, 0 < t i)
    (dbl : ∀ i < J, 2 * (t i) ^ 3 ≤ t (i + 1) ^ 3) (big : K ^ 3 / t 0 ≤ 1)
    (inside : ℕ → P → Prop) (score : Ω → ℕ → P → ℝ) (q : ℕ → P → ℝ)
    (cover : ∀ j < J, ∀ p, inside j p → ∃ i ∈ D.cells j, ∃ plane shape : ℝ,
      (∀ ω ∉ D.bad j i, |score ω j p - plane| ≤ C * radius K j) ∧
      |plane - shape| ≤ C ∧
      |shape + q j p| ≤ C * (radius K j ^ 3 / t j)) :
    ∃ F : Set Ω, MeasurableSet F ∧ μ.real F ≤ cost C c / K * Real.exp (-(c/2 * K)) ∧
      ∀ ω ∉ F, ∀ j < J, ∀ p, inside j p → |score ω j p + q j p| ≤ 3 * C * radius K j := by
  refine ⟨D.failure, D.measurable_failure, D.uniform hC hc (by linarith), ?_⟩
  intro ω hω j hj p hp
  obtain ⟨i, hi, plane, shape, hbox, htan, hrem⟩ := cover j hj p hp
  exact sharp_cell (by unfold radius; linarith [Nat.cast_nonneg (α := ℝ) j]) hC
    (hbox ω (D.good hω j hj i hi)) htan hrem ((cubic_uniform hk ht dbl j hj.le).trans big)

/-- One prefix transition in a fixed environment. For every later
vertex of interest we keep the actual conditional weights of the
earlier outside vertices. The score includes the polymer exponent. -/
structure Prefix (C c B later early : ℝ) where
  t : ℝ
  ht : 1 ≤ t
  sites : Finset ℕ
  p : ℕ → ℝ
  out : ℕ → Bool
  nn : ∀ y ∈ sites, 0 ≤ p y
  one : ∑ y ∈ sites, p y = 1
  atLate : (∑ y ∈ sites, if out y = true then p y else 0) = later
  exit : ℕ → ℝ
  prob : ∀ y ∈ sites, exit y ≤ 1
  conditional : (∑ y ∈ sites, p y * exit y) = early
  visits : ℕ → Finset ℕ
  cap : ∀ y ∈ sites, out y ≠ true → ((visits y).card : ℝ) ≤ 2 * t ^ 3
  charge : ℕ → ℕ → ℝ
  loss : ℕ → ℕ → ℝ
  split : ∀ y ∈ sites, out y ≠ true → ∑ z ∈ visits y, charge y z = exit y
  visit : ∀ y ∈ sites, out y ≠ true → ∀ z ∈ visits y, charge y z ≤ Real.exp (-(loss y z))
  frame : ∀ y ∈ sites, out y ≠ true → ∀ z ∈ visits y, Tilt C c B t (loss y z)

def pathCost (c : ℝ) := 1024 / (c / 6400) ^ 4

theorem Prefix.step {B late early : ℝ} (P : Prefix C c B late early)
    (hc : 0 < c) (hC : 0 ≤ C) (hb : Large C c B) :
    early ≤ late + bill (pathCost c) B := by
  have ht : 0 < P.t := lt_of_lt_of_le zero_lt_one P.ht
  have hd : 0 < c / 6400 := by positivity
  have h1 : 1 ≤ B := by linarith [hb.1]
  have costle := pay_path h1 P.ht hd
  rw [← P.conditional]
  refine earlier P.sites P.p P.exit (fun y => P.out y = true) late _ P.nn P.one
    (le_trans (by positivity) costle) P.prob ?_ P.atLate.le
  intro y hy ho
  rw [← P.split y hy ho]
  refine le_trans ?_ costle
  calc
    _ ≤ ∑ _z ∈ P.visits y, Real.exp (-(c / 6400 * P.t * B ^ 2)) := by
      refine Finset.sum_le_sum fun z hz => (P.visit y hy ho z hz).trans ?_
      exact Real.exp_le_exp.mpr (neg_le_neg ((P.frame y hy ho z hz).gap hc hC hb ht.le))
    _ = ((P.visits y).card : ℝ) * Real.exp (-(c / 6400 * P.t * B ^ 2)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (P.cap y hy ho) (Real.exp_pos _).le

def Wide (C c K : ℝ) : Prop := Large C c K ∧ pathCost c / K ≤ 1 / 2

theorem Wide.atRadius (h : Wide C c K) (hc : 0 < c) (j : ℕ) :
    Large C c (radius K j) := by
  have hh : K ≤ radius K j := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact ⟨h.1.1.trans hh, h.1.2.trans (mul_le_mul_of_nonneg_left hh hc.le)⟩

/-- Data before localization. In particular no lower bound on the
total weight in the initial window is required. -/
structure Frozen (C c K : ℝ) (s : Finset ℕ) (A B : ℕ → ℝ) (X Y : ℝ) where
  J : ℕ
  mass : ℕ → ℝ
  terminal : mass J = 0
  step : ∀ j < J, Prefix C c (radius K j) (mass (j + 1)) (mass j)
  w : ℕ → ℝ
  nn : ∀ z ∈ s, 0 ≤ w z
  identity : ∑ z ∈ s, w z * Real.exp (A z) = (1 - mass 0) * Real.exp X
  competitor : (∑ z ∈ s, w z * Real.exp (B z)) ≤ Real.exp Y

theorem Frozen.retains {s : Finset ℕ} {A B : ℕ → ℝ} {X Y : ℝ}
    (F : Frozen C c K s A B X Y) (hC : 0 ≤ C) (hc : 0 < c) (hw : Wide C c K) :
    Retains s A B X Y := by
  have hk : 0 < K := by linarith [hw.1.1]
  have ha : 0 ≤ pathCost c := by unfold pathCost; positivity
  have h0 := chain F.mass (fun j => bill (pathCost c) (radius K j)) F.terminal
    (fun j hj => (F.step j hj).step hc hC (hw.atRadius hc j))
    ((paid ha hk F.J).trans hw.2)
  refine ⟨F.w, F.nn, ?_, F.competitor⟩
  rw [F.identity]
  linarith [mul_le_mul_of_nonneg_right h0 (Real.exp_pos X).le]

/-- A scalar interpolation vertex, prior to the localization estimate.
The two Frozen data sets may use different maximizers. -/
structure Vertex (C c K a r b osc value : ℝ) where
  window : Finset ℕ
  A : ℕ → ℝ
  B : ℕ → ℝ
  X : ℝ
  Y : ℝ
  H : ℝ
  first : Frozen C c K window A B X Y
  second : Frozen C c K window B A Y X
  diff : ∀ z ∈ window, |r * (B z - A z) - b| ≤ osc
  lower : max X (Y - a / r) ≤ H
  upper : H ≤ max X (Y - a / r) + Real.log 2
  value_eq : value = r * (H - X)

theorem Vertex.produced {a r b osc value δ : ℝ} (V : Vertex C c K a r b osc value)
    (hC : 0 ≤ C) (hc : 0 < c) (hw : Wide C c K) (ho : osc ≤ δ) :
    Produced a r b δ value :=
  ⟨V.window, V.A, V.B, V.X, V.Y, V.H, V.first.retains hC hc hw,
    V.second.retains hC hc hw, fun z hz => (V.diff z hz).trans ho,
    ⟨V.lower, V.upper⟩, V.value_eq⟩

/-- At fixed terminal cell, index both signs of the intermediate
transverse strip by its absolute integer center. The number of strips
can grow without any bound in n. The m=0 event can include the whole
score. Only individual one-box and two-box tails are used. -/
structure Strips {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C c K : ℝ) (J : ℕ) where
  cells : ℕ → Finset ℕ
  count : ℕ → ℕ → ℕ
  fail : ℕ → ℕ → ℕ → Set Ω
  card : ∀ j < J, ((cells j).card : ℝ) ≤ C * radius K j ^ 2
  measurable : ∀ j < J, ∀ i ∈ cells j, ∀ m < count j i, MeasurableSet (fail j i m)
  tail : ∀ j < J, ∀ i ∈ cells j, ∀ m < count j i,
    μ.real (fail j i m) ≤ C * Real.exp (-(c * (radius K j + (m : ℝ))))

def inflate (C c : ℝ) := C / (1 - Real.exp (-c))

theorem le_inflate (hC : 0 ≤ C) (hc : 0 < c) : C ≤ inflate C c := by
  have hx : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold inflate
  rw [le_div_iff₀ (by linarith)]
  linarith [mul_nonneg hC (Real.exp_pos (-c)).le]

theorem strips_sum (hC : 0 ≤ C) (hc : 0 < c) (B : ℝ) (l : ℕ) :
    (∑ m ∈ Finset.range l, C * Real.exp (-(c * (B + (m : ℝ))))) ≤
      inflate C c * Real.exp (-(c * B)) := by
  let f := fun m : ℕ => inflate C c * Real.exp (-(c * (B + (m : ℝ))))
  have e (m : ℕ) : C * Real.exp (-(c * (B + (m : ℝ)))) = f m - f (m + 1) := by
    have hx : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    unfold f inflate
    rw [Nat.cast_add, Nat.cast_one, show -(c * (B + ((m : ℝ)+1))) =
      -(c * (B + (m : ℝ))) + (-c) by ring, Real.exp_add]
    have hp : 0 < 1 - Real.exp (-c) := by linarith
    field_simp
    <;> ring
  simp_rw [e]
  have telesc : (∑ i ∈ Finset.range l, (f i - f (i + 1))) = f 0 - f l := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.sum_range_succ, ih]; ring
  rw [telesc]
  have hf : 0 ≤ f l := mul_nonneg (hC.trans (le_inflate hC hc)) (Real.exp_pos _).le
  simpa [f] using sub_le_self (f 0) hf

def Strips.boxes [IsProbabilityMeasure μ] (D : Strips μ C c K J) (hC : 0 ≤ C) (hc : 0 < c) :
    Boxes μ (inflate C c) c K J where
  cells := D.cells
  bad j i := ⋃ m ∈ Finset.range (D.count j i), D.fail j i m
  card j hj := (D.card j hj).trans
    (mul_le_mul_of_nonneg_right (le_inflate hC hc) (sq_nonneg _))
  measurable j hj i hi := MeasurableSet.biUnion (Finset.range (D.count j i)).countable_toSet
    (fun m hm => D.measurable j hj i hi m (Finset.mem_range.mp hm))
  tail j hj i hi := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    exact (Finset.sum_le_sum (fun m hm => D.tail j hj i hi m (Finset.mem_range.mp hm))).trans
      (strips_sum hC hc _ _)

def Strips.clean (D : Strips μ C c K J) (ω : Ω) :=
  ∀ j < J, ∀ i ∈ D.cells j, ∀ m < D.count j i, ω ∉ D.fail j i m

theorem Strips.uniform [IsProbabilityMeasure μ] (D : Strips μ C c K J)
    (hC : 0 ≤ C) (hc : 0 < c) (hk : 1 ≤ K) :
    ∃ F : Set Ω, MeasurableSet F ∧
      μ.real F ≤ cost (inflate C c) c / K * Real.exp (-(c/2 * K)) ∧
      ∀ ω ∉ F, D.clean ω := by
  let H := D.boxes hC hc
  refine ⟨H.failure, H.measurable_failure, H.uniform (hC.trans (le_inflate hC hc)) hc hk, ?_⟩
  intro ω hω j hj i hi m hm hbad
  exact H.good hω j hj i hi (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm, hbad⟩)

/-- Velocities of the centers are valid all at once. β is absorbed
in the allowed interval. t denotes T^(1/3). -/
theorem velocities {t : ℕ → ℝ} (hk : 32 ≤ K) (ht : ∀ j ≤ J, 0 < t j)
    (dbl : ∀ j < J, 2 * t j ^ 3 ≤ t (j + 1) ^ 3)
    (v β η : ℝ) (hβ : 0 ≤ β) (big : β * (K ^ 3 / t 0) < η)
    (j : ℕ) (hj : j ≤ J) (u : ℝ) (hu : |u| ≤ radius K j + 2) :
    |v + β * (u / t j) - v| < η := by
  have hb : 32 ≤ radius K j := hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h3 : |u| ≤ radius K j ^ 3 := by
    have h : 0 ≤ radius K j - 32 := by linarith
    nlinarith [sq_nonneg (radius K j - 32), pow_nonneg h 3]
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hβ, abs_div, abs_of_pos (ht _ hj)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right h3 (ht _ hj).le).trans (cubic_uniform hk ht dbl j hj)) hβ) big


end RiemannResearch.Analysis.PrimeAiryWindows
