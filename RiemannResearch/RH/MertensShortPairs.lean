/-
Copyright (c) 2026 Christian Noack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Noack
-/
import RiemannResearch.RH.MertensSparseEnergy
import RiemannResearch.RH.MertensCubicEnergy
import RiemannResearch.RH.MertensEnergyEndpoint
import RiemannResearch.RH.MertensWeightedEnergy
import RiemannResearch.LinearAlgebra.FiniteCumulativeCellEnergy
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Localized signed Möbius pairs

Source: the user's Recommendations tab, “Restrict the Möbius sum to nearby
pairs” (30 December 2026), for the statement and dilation argument.
The short signed pair bound remains an arithmetic hypothesis. In particular
the shrinking-window implication does not assume RH or simplicity.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace RiemannResearch.RH.MertensWeightedEnergy.ShortPairs
open RiemannResearch.NumberTheory.PrimeNumberTheorem

/-- Physical index corresponding to zero-based coefficient i. -/
def site (i : ℕ) : ℝ := (i : ℝ) + 1

theorem site_one (i : ℕ) : 1 ≤ site i := by simp [site]

theorem site_pos (i : ℕ) : 0 < site i := zero_lt_one.trans_le (site_one i)

theorem site_mono : Monotone site := by
  intro a b h
  exact add_le_add (Nat.cast_le.mpr h) le_rfl

/-- For i ≤ j this is the overlap weight of the two windows,
including clipping at the right endpoint X. -/
def weight (X r : ℝ) (i j : ℕ) : ℝ :=
  max (1 / site j - 1 / min X (r * site i)) 0

def pair (X r : ℝ) (i j : ℕ) : ℝ :=
  mobiusCoefficients i * mobiusCoefficients j * weight X r i j

def signed (X r : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range ⌊X⌋₊, ∑ i ∈ Finset.range j, pair X r i j

def diag (X r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range ⌊X⌋₊, pair X r j j

theorem outside {X r : ℝ} (hx : 1 ≤ X) (hr : 1 < r) {i j : ℕ}
    (h : r ≤ site j / site i) : pair X r i j = 0 := by
  have hi := site_pos i
  have hx' : 0 < X := by linarith
  have hr' : 0 < r := by linarith
  have hm : min X (r * site i) ≤ site j :=
    (min_le_right _ _).trans ((le_div_iff₀ hi).mp h)
  have hh := one_div_le_one_div_of_le (by positivity : 0 < min X (r * site i)) hm
  rw [pair, weight, max_eq_right (sub_nonpos.mpr hh), mul_zero]

private def band (r : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ico (site i) (r * site i) then mobiusCoefficients i else 0

private def product (r : ℝ) (i j : ℕ) (x : ℝ) : ℝ :=
  band r i x * band r j x / x^2

private theorem product_eq {r : ℝ} (hr : 1 < r) {i j : ℕ} (hij : i ≤ j) :
    product r i j = (Ico (site j) (r * site i)).indicator
      (fun x => mobiusCoefficients i * mobiusCoefficients j / x^2) := by
  funext x
  have h := site_mono hij
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ r by linarith)
  by_cases e : x ∈ Ico (site j) (r * site i)
  · have hi : x ∈ Ico (site i) (r * site i) := ⟨h.trans e.1,e.2⟩
    have hj : x ∈ Ico (site j) (r * site j) := ⟨e.1,e.2.trans_le h'⟩
    simp only [indicator_of_mem e, product,band,if_pos hi,if_pos hj]
  · rw [indicator_of_notMem e]
    by_cases hi : x ∈ Ico (site i) (r * site i)
    · have hj : x ∉ Ico (site j) (r * site j) := fun h => e ⟨h.1,hi.2⟩
      simp [product,band,hj]
    · simp [product,band,hi]

private theorem density_int {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (z : ℝ) :
    IntervalIntegrable (fun x : ℝ => z / x^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact continuousOn_const.div (continuousOn_id.pow 2)
    (fun x hx => pow_ne_zero 2 (ha.trans_le hx.1).ne')

private theorem density_eval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (z : ℝ) :
    (∫ x in a..b, z / x^2) = z * (1 / a - 1 / b) := by
  have hd (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y : ℝ => (-z) * y⁻¹) (z / x ^ 2) x := by
    rw [uIcc_of_le hab] at hx
    rw [show z / x ^ 2 = (-z) * (-(x ^ 2)⁻¹) by simp [div_eq_mul_inv]]
    exact (hasDerivAt_inv (ha.trans_le hx.1).ne').const_mul (-z)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (density_int ha hab z)]
  simp only [one_div]
  ring

private theorem product_int {X r : ℝ} (hx : 1 ≤ X) (hr : 1 < r) {i j : ℕ}
    (hij : i ≤ j) : IntervalIntegrable (product r i j) volume 1 X := by
  rw [product_eq hr hij, intervalIntegrable_iff_integrableOn_Icc_of_le hx]
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp
    (density_int one_pos hx _)).indicator measurableSet_Ico

private theorem product_eval {X r : ℝ} (hx : 1 ≤ X) (hr : 1 < r) {i j : ℕ}
    (hij : i ≤ j) : (∫ x in (1 : ℝ)..X, product r i j x) = pair X r i j := by
  have hj := site_one j
  have hi := site_pos i
  have hx' : 0 < X := by linarith
  have hr' : 0 < r := by linarith
  have hm : 0 < min X (r * site i) := by positivity
  rw [product_eq hr hij, intervalIntegral.integral_of_le hx,
    Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume) (a := (1 : ℝ)) (b := X)).symm,
    integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    Ico_inter_Ico, max_eq_left hj, min_comm (r * site i)]
  unfold pair weight
  rcases le_total (site j) (min X (r * site i)) with h|h
  · rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le h,
      density_eval (site_pos _) h, max_eq_left (sub_nonneg.mpr
        (one_div_le_one_div_of_le (site_pos j) h))]
  · rw [Ico_eq_empty_of_le h, max_eq_right (sub_nonpos.mpr
      (one_div_le_one_div_of_le hm h))]
    simp

private def sqRows (r : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (∑ i ∈ Finset.range N, band r i x)^2 / x^2

private theorem square_expand {X r : ℝ} (hx : 1 ≤ X) (hr : 1 < r) (N : ℕ) :
    IntervalIntegrable (sqRows r N) volume 1 X ∧
    (∫ x in (1 : ℝ)..X, sqRows r N x) =
      2 * (∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, pair X r i j) +
        ∑ j ∈ Finset.range N, pair X r j j := by
  induction N with
  | zero =>
    have hz : sqRows r 0 = fun _ => 0 := by funext x; simp [sqRows]
    rw [hz]
    exact ⟨intervalIntegrable_const, by simp⟩
  | succ n ih =>
    have hi (i : ℕ) (h : i ∈ Finset.range n) :=
      product_int hx hr (Finset.mem_range.mp h).le
    have hi' : IntervalIntegrable
        (fun x => ∑ i ∈ Finset.range n, product r i n x) volume 1 X := by
      have hs : (fun x => ∑ i ∈ Finset.range n, product r i n x) =
          ∑ i ∈ Finset.range n, product r i n := by funext x; simp
      rw [hs]
      exact IntervalIntegrable.sum (Finset.range n) (f := fun i => product r i n) hi
    have hd := product_int hx hr (le_refl n)
    have he : sqRows r (n+1) = (fun x => sqRows r n x +
        2 * (∑ i ∈ Finset.range n, product r i n x) + product r n n x) := by
      funext x
      simp only [sqRows, product, Finset.sum_range_succ, ← Finset.sum_div, ← Finset.sum_mul]
      ring
    rw [he]
    refine ⟨(ih.1.add (hi'.const_mul _)).add hd, ?_⟩
    rw [intervalIntegral.integral_add (ih.1.add (hi'.const_mul _)) hd,
      intervalIntegral.integral_add ih.1 (hi'.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
        (f := fun i => product r i n) hi, ih.2, product_eval hx hr (le_refl n),
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum : (∑ i ∈ Finset.range n, ∫ x in (1 : ℝ)..X, product r i n x) =
        ∑ i ∈ Finset.range n, pair X r i n := by
      apply Finset.sum_congr rfl
      exact fun _ h => product_eval hx hr (Finset.mem_range.mp h).le
    rw [hsum]
    ring

private theorem cutoffSum (N : ℕ) {y : ℝ} (hy : 0 ≤ y) (hn : ⌊y⌋₊ ≤ N) :
    M y = ∑ i ∈ Finset.range N, if site i ≤ y then mobiusCoefficients i else 0 := by
  have he : M y = mertensPrefix ⌊y⌋₊ := by
    rw [mertensPrefix_eq_M_nat]
    simp only [M, Nat.floor_natCast]
  rw [he, ← Finset.sum_filter]
  have eq : (Finset.range N).filter (fun i => site i ≤ y) = Finset.range ⌊y⌋₊ := by
    ext i
    have h : site i ≤ y ↔ i + 1 ≤ ⌊y⌋₊ := by
      rw [Nat.le_floor_iff hy, Nat.cast_add, Nat.cast_one, site]
    simp only [Finset.mem_filter, Finset.mem_range, h]
    omega
  rw [eq]
  rfl

private theorem rows_eq {X r x : ℝ} (hr : 1 < r) (h : x ∈ Icc 1 X) :
    sqRows r ⌊X⌋₊ x = (M x - M (x/r))^2 / x^2 := by
  have hr' : 0 < r := by linarith
  have hx : 0 < x := zero_lt_one.trans_le h.1
  have hle := div_le_self hx.le hr.le
  unfold sqRows
  rw [cutoffSum _ hx.le (Nat.floor_mono h.2),
    cutoffSum _ (div_nonneg hx.le hr'.le) (Nat.floor_mono (hle.trans h.2)),
    ← Finset.sum_sub_distrib]
  have e (i : ℕ) :
      band r i x = (if site i ≤ x then mobiusCoefficients i else 0) -
        (if site i ≤ x/r then mobiusCoefficients i else 0) := by
    have m : x < r * site i ↔ ¬site i ≤ x/r := by
      rw [le_div_iff₀ hr', mul_comm, not_le]
    by_cases h₁ : site i ≤ x/r
    · simp [band,mem_Ico,m,h₁,h₁.trans hle]
    · simp [band,mem_Ico,m,h₁]
  simp_rw [e]

def localCost (r x : ℝ) := (M x - M (x/r))^2 / x^2

theorem exact_energy {X r : ℝ} (hx : 1 ≤ X) (hr : 1 < r) :
    IntervalIntegrable (localCost r) volume 1 X ∧
      (∫ x in (1 : ℝ)..X, localCost r x) = signed X r + diag X r := by
  obtain ⟨hi,he⟩ := square_expand hx hr ⌊X⌋₊
  have h : EqOn (sqRows r ⌊X⌋₊) (localCost r) (uIcc 1 X) := by
    rw [uIcc_of_le hx]
    exact fun _ h => rows_eq hr h
  exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp hi).congr_fun
      (by rwa [uIcc_of_le hx] at h) measurableSet_Icc),
    (intervalIntegral.integral_congr h).symm.trans he⟩

private def density (x : ℝ) := |M x|^2 / x^2

private theorem energy_int {X : ℝ} (hx : 1 ≤ X) :
    IntervalIntegrable density volume 1 X := by
  have h : X ≤ (⌊X⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one X).le
  apply (paretoEnergy_cells ⌊X⌋₊).1.mono_set
  rw [uIcc_of_le hx, uIcc_of_le (hx.trans h)]
  exact Icc_subset_Icc le_rfl h

private def shifted (r x : ℝ) := (r^2)⁻¹ * density (x / r)

private theorem shift_bound {X r : ℝ} (hx : 1 ≤ X) (hr : 1 < r) :
    IntervalIntegrable (shifted r) volume 1 X ∧
      r * (∫ x in (1 : ℝ)..X, shifted r x) ≤ paretoEnergy X := by
  have h0 : 0 < r := zero_lt_one.trans hr
  have ha : 1/r ≤ 1 := div_le_self zero_le_one hr.le
  have hb : 1/r ≤ X/r := div_le_div_of_nonneg_right hx h0.le
  have hc := div_le_self (zero_le_one.trans hx) hr.le
  have he : EqOn density (fun _ => 0) (Ioo (1/r) 1) := by
    intro t ht
    have hh : 0 ≤ t := (show 0 ≤ 1 / r by positivity).trans ht.1.le
    have hz : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr ht.2
    have hm : M t = 0 := by rw [cutoffSum 0 hh hz.le]; simp
    simp [density,hm]
  have hi : IntervalIntegrable density volume (1/r) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha]
    have z : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume (1/r) 1 := intervalIntegrable_const
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mp z).congr_fun he.symm measurableSet_Ioo
  have hi' := hi.trans (energy_int hx)
  have hi'' : IntervalIntegrable density volume (1/r) (X/r) := by
    apply hi'.mono_set
    rw [uIcc_of_le hb,uIcc_of_le (ha.trans hx)]
    exact Icc_subset_Icc le_rfl hc
  constructor
  · have hm : IntervalIntegrable (fun x => density (x/r)) volume 1 X := by
      have f := hi''.comp_mul_right (c := r⁻¹)
      simpa only [div_inv_eq_mul, div_mul_cancel₀ _ h0.ne', ← div_eq_mul_inv] using f
    exact hm.const_mul _
  · have hl : (∫ x in (1/r)..(X/r), density x) ≤ ∫ x in (1/r)..X, density x :=
      intervalIntegral.integral_mono_interval le_rfl hb hc
        (Filter.Eventually.of_forall fun x => by change 0 ≤ |M x|^2 / x^2; positivity) hi'
    rw [← intervalIntegral.integral_add_adjacent_intervals hi (energy_int hx),
      intervalIntegral.integral_congr_Ioo_of_le ha he] at hl
    simp only [intervalIntegral.integral_zero, zero_add] at hl
    unfold shifted
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div density h0.ne',
        smul_eq_mul, ← mul_assoc, ← mul_assoc,
        show r * (r^2)⁻¹ * r = 1 by field_simp, one_mul]
    exact hl

private theorem shifted_eq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    shifted r x = (M (x/r))^2 / x^2 := by
  unfold shifted density
  rw [sq_abs, div_pow, div_div_eq_mul_div]
  by_cases hx : x = 0
  · simp [hx]
  · field_simp

/-- Sharp comparison, written without square roots by taking r = u². -/
theorem comparison {X r u : ℝ} (hx : 1 ≤ X) (hu : 1 < u) (hr : u^2 = r) :
    (u - 1)^2 * paretoEnergy X ≤ r * (signed X r + diag X r) ∧
    r * (signed X r + diag X r) ≤ (u + 1)^2 * paretoEnergy X := by
  have hr' : 1 < r := by nlinarith
  have h0 : 0 < r := zero_lt_one.trans hr'
  have h1 : 0 ≤ u := by linarith
  have hi := energy_int hx
  obtain ⟨hg,hb⟩ := shift_bound hx hr'
  obtain ⟨hw,he⟩ := exact_energy hx hr'
  have hf : (∫ x in (1 : ℝ)..X, density x) = paretoEnergy X := rfl
  constructor
  · have h := intervalIntegral.integral_mono_on hx
      ((hi.const_mul (u*(u-1))).sub (hg.const_mul (r*(u-1)))) (hw.const_mul r)
      (fun x _ => by
        rw [shifted_eq h0, density, sq_abs, localCost]
        generalize M (x/r) = B
        rw [← hr]
        simp only [← mul_div_assoc, ← sub_div]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [mul_nonneg h1 (sq_nonneg (M x - u * B))])
    rw [intervalIntegral.integral_sub (hi.const_mul _) (hg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hf, he] at h
    linarith only [h, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu.le)]
  · have h := intervalIntegral.integral_mono_on hx (hw.const_mul r)
      ((hi.const_mul (u*(u+1))).add (hg.const_mul (r*(u+1))))
      (fun x _ => by
        rw [shifted_eq h0, density, sq_abs, localCost]
        generalize M (x/r) = B
        rw [← hr]
        simp only [← mul_div_assoc, ← add_div]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [mul_nonneg h1 (sq_nonneg (M x + u * B))])
    rw [intervalIntegral.integral_add (hi.const_mul _) (hg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hf, he] at h
    linarith only [h, mul_le_mul_of_nonneg_left hb (show 0 ≤ u+1 by linarith)]

private theorem harmonic {X : ℝ} (hx : 1 ≤ X) :
    (∑ i ∈ Finset.range ⌊X⌋₊, 1 / site i) ≤ 1 + Real.log X := by
  cases e : ⌊X⌋₊ with
  | zero => simp; linarith [Real.log_nonneg hx]
  | succ n =>
    have hm : AntitoneOn (fun x : ℝ => 1 / x) (Icc 1 (1 + (n : ℝ))) := by
      intro x hx y _ hxy
      exact one_div_le_one_div_of_le (zero_lt_one.trans_le hx.1) hxy
    have hi := hm.sum_le_integral
    have hk : (0 : ℝ) ∉ uIcc 1 (1 + (n : ℝ)) := by
      rw [uIcc_of_le (by simp)]
      simp
    rw [integral_one_div hk, div_one] at hi
    rw [Finset.sum_range_succ']
    simp only [site, Nat.cast_zero, zero_add, div_one, Nat.cast_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ) (_ + 1)] at hi
    have hn : 1 + (n:ℝ) ≤ X := by
      have := Nat.floor_le (zero_le_one.trans hx)
      rwa [e, Nat.cast_succ, add_comm] at this
    linarith [Real.log_le_log (by positivity : 0 < 1 + (n : ℝ)) hn]

theorem diagonal_bound {X r : ℝ} (hx : 1 ≤ X) (hr : 1 < r) :
    0 ≤ diag X r ∧ diag X r ≤ (1 - 1/r) * (1 + Real.log X) := by
  have h0 : 0 < r := zero_lt_one.trans hr
  have hp := sub_nonneg.mpr (div_le_self zero_le_one hr.le)
  unfold diag
  constructor
  · apply Finset.sum_nonneg
    intro j _
    unfold pair weight
    exact mul_nonneg (mul_self_nonneg _) (le_max_right _ _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic hx) hp)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := site_pos i
    have hx' : 0 < X := by linarith
    have hmin : 0 < min X (r * site i) := by positivity
    unfold pair
    rw [← sq]
    refine (mul_le_mul_of_nonneg_right (mobiusCoefficients_sq_le_one i)
      (show 0 ≤ weight X r i i from le_max_right _ _)).trans ?_
    rw [one_mul, weight]
    refine max_le ?_ (mul_nonneg hp (by positivity))
    rw [show (1 - 1/r)*(1/site i) = 1/site i - 1/(r*site i) by field_simp <;> ring]
    exact sub_le_sub_left (one_div_le_one_div_of_le hmin (min_le_right _ _)) _

/-- Fixed multiplicative window. The absolute value keeps both directions
of the little-o estimate explicit. -/
def SparseFixed (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ X : ℝ, 1 ≤ X ∧ L ≤ Real.log X ∧
    |signed X r| ≤ ε * Real.log X ^ 3

private theorem small_diag {X r δ : ℝ} (hr : 1 < r) (hx : 1 ≤ X)
    (h1 : 1 ≤ Real.log X) (hd : 0 < δ) (h2 : 2/δ ≤ Real.log X) :
    diag X r ≤ δ * Real.log X ^ 3 := by
  have h0 : 0 < r := by linarith
  have hl : 0 ≤ Real.log X := by linarith
  have h : 2 ≤ Real.log X * δ := (div_le_iff₀ hd).mp h2
  calc
    diag X r ≤ (1-1/r)*(1+Real.log X) := (diagonal_bound hx hr).2
    _ ≤ 1 + Real.log X := mul_le_of_le_one_left (by positivity)
      (sub_le_self _ (by positivity))
    _ ≤ 2 * Real.log X ^ 2 := by nlinarith
    _ ≤ δ * Real.log X ^ 3 := by
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (Real.log X))]

theorem fixed_iff {r : ℝ} (hr : 1 < r) : SparseFixed r ↔ SparseCubic := by
  let u := Real.sqrt r
  have hr0 : 0 < r := by linarith
  have hsq : u^2 = r := Real.sq_sqrt hr0.le
  have hu : 1 < u := by
    have ha : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith
  have ht : 0 < (u-1)^2 := pow_pos (sub_pos.mpr hu) _
  have hp : 0 < (u+1)^2 := pow_pos (by linarith) _
  constructor
  · intro H ε he L
    let δ := ε * (u-1)^2 / (2*r)
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨X,hx,hn,hs⟩ := H δ hd (max L (max 1 (2/δ)))
    obtain ⟨hl,hm⟩ := max_le_iff.mp hn
    obtain ⟨h1,h2⟩ := max_le_iff.mp hm
    have hb := (comparison hx hu hsq).1
    have hdg := small_diag hr hx h1 hd h2
    have hz : r * (2 * δ) = ε * (u-1)^2 := by unfold δ; field_simp <;> ring
    refine ⟨X,hx,hl,le_of_mul_le_mul_left ?_ ht⟩
    linarith only [hb, mul_le_mul_of_nonneg_left (add_le_add
      ((le_abs_self _).trans hs) hdg) hr0.le, congrArg (fun z => z * Real.log X ^ 3) hz]
  · intro H ε he L
    let δ := ε * r / (u+1)^2
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨X,hx,hn,hE⟩ := H δ hd (max L (max 1 (2/ε)))
    obtain ⟨hl,hm⟩ := max_le_iff.mp hn
    obtain ⟨h1,h2⟩ := max_le_iff.mp hm
    have hb := (comparison hx hu hsq).2
    have hdg := small_diag hr hx h1 he h2
    have hz : (u+1)^2 * δ = ε * r := by unfold δ; field_simp <;> ring
    refine ⟨X,hx,hl,abs_le.mpr ⟨?_,?_⟩⟩
    · have hi := (exact_energy hx hr).2
      have hw : 0 ≤ signed X r + diag X r := by
        rw [← hi]
        exact intervalIntegral.integral_nonneg hx (fun x _ => by unfold localCost; positivity)
      linarith only [hw, hdg]
    · apply le_of_mul_le_mul_left _ hr0
      linarith only [hb, mul_le_mul_of_nonneg_left hE hp.le,
        mul_nonneg hr0.le (diagonal_bound hx hr).1, congrArg (fun z => z * Real.log X ^ 3) hz]

theorem one_percent_iff : SparseFixed (101/100) ↔ SparseCubic :=
  fixed_iff (by norm_num)

def radius (X : ℝ) := Real.exp (1 / Real.log X)

/-- One-sided liminf criterion in its cofinal form. -/
def SparseMoving : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ X : ℝ, 1 ≤ X ∧ L ≤ Real.log X ∧
    signed X (radius X) ≤ ε * Real.log X

theorem moving_bound {X : ℝ} (hx : 1 ≤ X) (hL : 1 ≤ Real.log X) :
    paretoEnergy X ≤ 4 * Real.exp 1 * (Real.log X)^2 * (signed X (radius X) + 2) := by
  let L := Real.log X
  have hl : 0 < L := by unfold L; linarith
  let u := Real.exp (1/(2*L))
  have hu : 1 < u := Real.one_lt_exp_iff.mpr (by positivity)
  have hs : u^2 = radius X := by
    rw [sq, show u * u = Real.exp (1/(2*L)+1/(2*L)) by unfold u; rw [Real.exp_add]]
    unfold radius L
    congr 1
    ring
  have hr : 1 < radius X := by nlinarith
  have hr' : radius X ≤ Real.exp 1 := Real.exp_le_exp.mpr
      (div_le_self zero_le_one hL)
  have he : 0 ≤ paretoEnergy X :=
    intervalIntegral.integral_nonneg hx (fun x _ => by positivity)
  have hsmall : (1 / (2 * L))^2 ≤ (u - 1)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    unfold u
    linarith [Real.add_one_le_exp (1/(2*L))]
  have hd : diag X (radius X) ≤ 2 := by
    have ha : 1 - 1 / radius X ≤ 1/L := by
      unfold radius
      rw [one_div (Real.exp _),← Real.exp_neg]
      change 1 - Real.exp (-(1/L)) ≤ 1/L
      linarith [Real.add_one_le_exp (-(1/L))]
    refine (diagonal_bound hx hr).2.trans
      ((mul_le_mul_of_nonneg_right ha (show 0 ≤ 1 + Real.log X by linarith)).trans ?_)
    change 1/L * (1+L) ≤ 2
    field_simp
    change 1 ≤ L at hL
    linarith
  have hw : 0 ≤ signed X (radius X) + diag X (radius X) := by
    rw [← (exact_energy hx hr).2]
    exact intervalIntegral.integral_nonneg hx (fun x _ => by unfold localCost; positivity)
  have hb := (mul_le_mul_of_nonneg_right hsmall he).trans
    ((comparison hx hu hs).1.trans (mul_le_mul hr' (add_le_add le_rfl hd) hw
      (Real.exp_pos 1).le))
  calc
    paretoEnergy X = 4*L^2*((1/(2*L))^2 * paretoEnergy X) := by field_simp <;> ring
    _ ≤ 4*L^2*(Real.exp 1 * (signed X (radius X) + 2)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by unfold L; ring

theorem sparse_of_moving (H : SparseMoving) : SparseCubic := by
  intro ε hε L
  let δ := ε / (8 * Real.exp 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨X,hx,hn,hs⟩ := H δ hd (max L (max 1 (2/δ)))
  obtain ⟨hl,hm⟩ := max_le_iff.mp hn
  obtain ⟨h1,h2⟩ := max_le_iff.mp hm
  have ha : 2 ≤ Real.log X * δ := (div_le_iff₀ hd).mp h2
  refine ⟨X,hx,hl,(moving_bound hx h1).trans ?_⟩
  calc
    _ ≤ 4 * Real.exp 1 * (Real.log X)^2 * (δ * Real.log X + Real.log X * δ) :=
      mul_le_mul_of_nonneg_left (add_le_add hs ha) (by positivity)
    _ = _ := by unfold δ; field_simp <;> ring

theorem rh_and_simple_of_moving (H : SparseMoving) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 →
      (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) → ρ ≠ 1 → deriv riemannZeta ρ ≠ 0 := by
  have h := sparse_of_moving H
  exact ⟨h.rh, fun ρ hz hn h1 => simple_on_line_of_sparse h (h.rh ρ hz hn h1) hz⟩

/-- The equivalence holds on the very same cofinal sequence. -/
theorem sequence_iff {r : ℝ} (hr : 1 < r) {X : ℕ → ℝ} (hx : Tendsto X atTop atTop) :
    (fun n => signed (X n) r) =o[atTop] (fun n => Real.log (X n)^3) ↔
    (fun n => paretoEnergy (X n)) =o[atTop] (fun n => Real.log (X n)^3) := by
  let u := Real.sqrt r
  have hr0 : 0 < r := by linarith
  have hsq : u^2 = r := Real.sq_sqrt hr0.le
  have hu : 1 < u := by
    have ha : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith
  have ht : 0 < (u-1)^2 := pow_pos (sub_pos.mpr hu) _
  have hp : 0 < (u+1)^2 := pow_pos (by linarith) _
  have hlogs := Real.tendsto_log_atTop.comp hx
  constructor
  · intro H
    rw [Asymptotics.isLittleO_iff]
    intro ε he
    let δ := ε * (u-1)^2 / (2*r)
    have hd : 0 < δ := by unfold δ; positivity
    filter_upwards [H.bound hd, hx.eventually (eventually_ge_atTop 1),
      hlogs.eventually (eventually_ge_atTop (max 1 (2/δ)))] with n hs hn hh
    obtain ⟨h1,h2⟩ := max_le_iff.mp hh
    have hb := (comparison hn hu hsq).1
    have hdg := small_diag hr hn h1 hd h2
    have hz : r * (2 * δ) = ε * (u-1)^2 := by unfold δ; field_simp <;> ring
    have hE : 0 ≤ paretoEnergy (X n) :=
      intervalIntegral.integral_nonneg hn (fun x _ => by positivity)
    simp only [Real.norm_eq_abs,abs_of_nonneg hE,
      abs_of_nonneg (pow_nonneg (Real.log_nonneg hn) 3)] at hs ⊢
    apply le_of_mul_le_mul_left _ ht
    linarith only [hb, mul_le_mul_of_nonneg_left (add_le_add
      ((le_abs_self _).trans hs) hdg) hr0.le,
      congrArg (fun z => z * Real.log (X n) ^ 3) hz]
  · intro H
    rw [Asymptotics.isLittleO_iff]
    intro ε he
    let δ := ε * r / (u+1)^2
    have hd : 0 < δ := by unfold δ; positivity
    filter_upwards [H.bound hd, hx.eventually (eventually_ge_atTop 1),
      hlogs.eventually (eventually_ge_atTop (max 1 (2/ε)))] with n hE hn hh
    obtain ⟨h1,h2⟩ := max_le_iff.mp hh
    have hb := (comparison hn hu hsq).2
    have hdg := small_diag hr hn h1 he h2
    have hz : (u+1)^2 * δ = ε * r := by unfold δ; field_simp <;> ring
    simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_nonneg hn) 3)] at hE ⊢
    refine abs_le.mpr ⟨?_,?_⟩
    · have hw : 0 ≤ signed (X n) r + diag (X n) r := by
        rw [← (exact_energy hn hr).2]
        exact intervalIntegral.integral_nonneg hn (fun x _ => by unfold localCost; positivity)
      linarith only [hw, hdg]
    · apply le_of_mul_le_mul_left _ hr0
      linarith only [hb, mul_le_mul_of_nonneg_left ((le_abs_self _).trans hE) hp.le,
        mul_nonneg hr0.le (diagonal_bound hn hr).1,
        congrArg (fun z => z * Real.log (X n) ^ 3) hz]

theorem moving_of_liminf
    (h : liminf (fun X : ℝ => ((signed X (radius X) / Real.log X : ℝ) : EReal)) atTop ≤ 0) :
    SparseMoving := by
  intro ε he L
  have he' : (0 : EReal) < ε := by simpa using (EReal.coe_lt_coe_iff.mpr he)
  have hf : ∃ᶠ X : ℝ in atTop, ((signed X (radius X) / Real.log X : ℝ) : EReal) < ε :=
    frequently_lt_of_liminf_lt (Filter.isCoboundedUnder_ge_of_le atTop (fun _ => le_top))
      (h.trans_lt he')
  obtain ⟨X,hs,hx,hl⟩ := (hf.and_eventually ((eventually_gt_atTop 1).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop L)))).exists
  have hb : signed X (radius X) / Real.log X < ε := EReal.coe_lt_coe_iff.mp hs
  exact ⟨X,hx.le,hl,((div_lt_iff₀ (Real.log_pos hx)).mp hb).le⟩

end RiemannResearch.RH.MertensWeightedEnergy.ShortPairs
