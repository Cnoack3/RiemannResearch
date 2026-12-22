/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeParetoArea
import RiemannResearch.Analysis.PrimeParetoInversion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Two Pareto widths and the excess of long gaps

The pair estimate on paper in PRIME_PARETO_SCALES.md, §§3–4, uses
Montgomery, *The pair correlation of zeros of the zeta function* (1973).
Its analytic input is separate from the finite rank inequalities here.
All gaps may vanish. No random matrix or simplicity assumption is used.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.PrimePareto

/-- Scale 2 alone gives a signed remainder at the first rank. -/
def blend (j x : ℝ) : ℝ := remainder 2 j x + remainder (1/3) j x / 6

def rate (b j : ℝ) : ℝ := 2*j*b^2 / (b^2+j^2)^2

def weight (j : ℝ) : ℝ := rate 2 j + rate (1/3) j / 6

theorem weight_nonneg {j : ℝ} (hj : 0 ≤ j) : 0 ≤ weight j := by
  unfold weight rate
  positivity

/-- The compensating coefficient is sharp. The blend also touches zero at 2/3. -/
theorem blend_one (x : ℝ) :
    blend 1 x = 7*x*(x-1)^2*(3*x-2)^2 / (20*(x^2+4)*(9*x^2+1)) := by
  unfold blend remainder
  field_simp
  ring

theorem sharp_compensation {c : ℝ}
    (h : ∀ x : ℝ, 0 ≤ x → 0 ≤ remainder 2 1 x + c * remainder (1/3) 1 x) :
    1/6 ≤ c := by
  have he := h 0 le_rfl
  norm_num [remainder] at he
  linarith

theorem blend_nonneg {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ blend j x := by
  by_cases h : j = 1
  · rw [h, Nat.cast_one, blend_one]
    positivity
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  exact add_nonneg (remainder_nonneg (by norm_num) hj' hx)
    (div_nonneg (remainder_nonneg (by norm_num) (by linarith) hx) (by norm_num))

/-- Cutoff covering the zero of each affine tangent for the two widths. -/
def Covers (t j : ℝ) : Prop := 3*j^2 + 4 ≤ 2*j*t

private theorem paid {b j t : ℝ} (hb : 0 < b) (hb' : b ≤ 2)
    (ht : Covers t j) (x : ℝ) :
    rate b j * (x - t) ≤ remainder b j x := by
  have hf : 0 ≤ 1 - transform b x := by
    apply sub_nonneg.mpr
    unfold transform
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hzero : 1 - transform b j ≤ rate b j * (t-j) := by
    have hh : 3*j^2 + b^2 ≤ 2*j*t := by unfold Covers at ht; nlinarith
    unfold transform rate
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg b)]
  have he := tangent_identity hb j x
  unfold rate at hzero ⊢
  linarith only [he,hf,hzero]

theorem blend_paid {j t : ℝ} (ht : Covers t j) (x : ℝ) :
    weight j * (x-t) ≤ blend j x := by
  unfold weight blend
  linarith only [paid (by norm_num : (0:ℝ) < 2) le_rfl ht x,
    paid (by norm_num : (0:ℝ) < 1/3) (by norm_num) ht x]

def excess (t x : ℝ) : ℝ := max (x-t) 0

private theorem excess_add {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    excess t x + excess t y ≤ excess t (x+y) := by
  unfold excess
  have h1 := le_max_left (x+y-t) 0
  have h2 := le_max_right (x+y-t) 0
  rcases le_total (x-t) 0 with h | h <;> rcases le_total (y-t) 0 with k | k
  · rw [max_eq_right h, max_eq_right k]; linarith
  · rw [max_eq_right h, max_eq_left k]; linarith
  · rw [max_eq_left h, max_eq_right k]; linarith
  · rw [max_eq_left h, max_eq_left k]; linarith

theorem excess_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i ∈ s, excess t (g i) ≤ excess t (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [excess, ht]
  | @insert a s h ih =>
    rw [sum_insert h, sum_insert h]
    exact (add_le_add (le_refl _) ih).trans
      (excess_add ht (hg a) (sum_nonneg fun i _ => hg i))

/-- One row of the packing inequality. A long gap can occur in many
different spans, but each span pays for all its excesses simultaneously. -/
theorem span_bound {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) (hc : Covers t j)
    (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) :
    weight j * (∑ i ∈ range j, excess t (g i)) ≤ blend j (∑ i ∈ range j, g i) := by
  have hw := weight_nonneg (Nat.cast_nonneg (α := ℝ) j)
  apply (mul_le_mul_of_nonneg_left (excess_sum (range j) g hg ht) hw).trans
  unfold excess
  rw [mul_max_of_nonneg _ _ hw, mul_zero]
  exact max_le (blend_paid hc _) (blend_nonneg hj (sum_nonneg fun i _ => hg i))

/-- Any family of shifts which separately preserve the uniform law works.
For a block of consecutive gaps take cyclic shifts. -/
def total {ι : Type*} [Fintype ι] (g : ι → ℝ) (σ : ℕ → Equiv.Perm ι)
    (J : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 J, ∑ k : ι, blend j (∑ i ∈ range j, g (σ i k))

def capacity (J : ℕ) : ℝ := ∑ j ∈ Icc 1 J, weight j * j

/-- Rank-specific cutoffs, combined before bounding the single-gap excess. -/
def cutoff (j : ℕ) : ℝ := (3*(j:ℝ)^2+4)/(2*j)

def charge (J : ℕ) : ℝ := ∑ j ∈ Icc 1 J, weight j * j * cutoff j

theorem capacity_nonneg (J : ℕ) : 0 ≤ capacity J := sum_nonneg fun j _ =>
  mul_nonneg (weight_nonneg (Nat.cast_nonneg j)) (Nat.cast_nonneg j)

theorem cutoff_average {J : ℕ} {t : ℝ} (hc : charge J ≤ capacity J * t) (x : ℝ) :
    capacity J * excess t x ≤ ∑ j ∈ Icc 1 J, weight j * j * excess (cutoff j) x := by
  unfold excess
  rw [mul_max_of_nonneg _ _ (capacity_nonneg J), mul_zero]
  apply max_le
  · apply le_trans (b := capacity J * x - charge J) (by rw [mul_sub]; linarith)
    unfold capacity charge
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg (weight_nonneg (Nat.cast_nonneg j)) (Nat.cast_nonneg j))
  · exact sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (weight_nonneg (Nat.cast_nonneg j)) (Nat.cast_nonneg j)) (le_max_right _ _)

theorem packing {ι : Type*} [Fintype ι] (g : ι → ℝ) (σ : ℕ → Equiv.Perm ι)
    (hg : ∀ k, 0 ≤ g k) {J : ℕ} {t : ℝ} (hc : charge J ≤ capacity J * t) :
    capacity J * (∑ k : ι, excess t (g k)) ≤ total g σ J := by
  unfold total
  rw [mul_sum]
  apply le_trans (sum_le_sum (s := univ) fun k _ => cutoff_average hc (g k))
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from (mem_Icc.mp hj).1)
  have hcov : Covers (cutoff j) j := by
    unfold Covers cutoff
    exact le_of_eq (mul_div_cancel₀ _ (by positivity : (2:ℝ)*j ≠ 0)).symm
  have ht : 0 ≤ cutoff j := by unfold cutoff; positivity
  have hr (k : ι) := span_bound (mem_Icc.mp hj).1 ht hcov
    (fun i => g (σ i k)) (fun i => hg _)
  apply le_trans _ (sum_le_sum (s := univ) (fun k _ => hr k))
  have hperm (i : ℕ) : (∑ k : ι, excess (cutoff j) (g (σ i k))) =
      ∑ k : ι, excess (cutoff j) (g k) :=
    Equiv.sum_comp (σ i) (fun k => excess (cutoff j) (g k))
  rw [← mul_sum, ← mul_sum, sum_comm]
  simp only [hperm, sum_const, card_range, nsmul_eq_mul, mul_assoc, le_refl]

/-- Excess at t controls the entire upper tail of the signed remainder at rank one. -/
theorem wide_point {a t x : ℝ} (ha : 0 < a) (_hx : 0 ≤ x) (ht0 : 0 ≤ t)
    (ht : 2 * t + 1 ≤ a ^ 2) :
    remainder a 1 x ≤ rate a 1 * excess t x := by
  have he : 0 ≤ excess t x := le_max_right _ _
  have ht' : 2*x+1-a^2 ≤ 2 * excess t x := by
    have hh : x-t ≤ excess t x := le_max_left _ _
    linarith
  by_cases hh : 2*x+1-a^2 ≤ 0
  · apply le_trans _ (mul_nonneg (by unfold rate; positivity) he)
    unfold remainder
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)
  have hk : (x-1)^2 ≤ a^2+x^2 := by
    nlinarith
  have h : (x-1)^2 * (2*x+1-a^2) ≤ 2 * excess t x * (a^2+x^2) := by
    linarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg (x-1)),
      mul_le_mul_of_nonneg_right hk he]
  unfold remainder rate
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ a^2 * (a^2+1)^2 by positivity)]

/-- A finite reading bound, retaining the full first-moment correction.
Neither the mean nor the number of gaps is prescribed. -/
theorem window_lower {ι : Type*} [Fintype ι] (g : ι → ℝ) (σ : ℕ → Equiv.Perm ι)
    (hg : ∀ k, 0 ≤ g k) {J : ℕ}
    {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hc : charge J ≤ capacity J * t)
    (hw : 2 * t + 1 ≤ a ^ 2) :
    capacity J * (∑ k : ι, (transform a 1 + rate a 1 * (g k - 1) - transform a (g k))) ≤
      rate a 1 * total g σ J := by
  have hn := capacity_nonneg J
  have hr : 0 ≤ rate a 1 := by unfold rate; positivity
  have h (k : ι) : transform a 1 + rate a 1 * (g k - 1) - transform a (g k) ≤
      rate a 1 * excess t (g k) := by
    have he := wide_point ha (hg k) ht hw
    unfold rate at he ⊢
    linarith only [he, tangent_identity ha 1 (g k)]
  calc
    _ ≤ capacity J * (∑ k : ι, rate a 1 * excess t (g k)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => h k) hn
    _ = rate a 1 * (capacity J * ∑ k : ι, excess t (g k)) := by rw [← mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (packing g σ hg hc) hr

theorem pair_budget :
    (1:ℝ)/(8*(157/50)) + (1/6-19/1000)/6 < 645/10000 := by norm_num

/-- With a budget of 645/10000, use a stop-loss bound of u/10000
for all widths starting at x. -/
def Pays (J : ℕ) (u x : ℝ) : Prop :=
  645 ≤ u * capacity J ∧ 2 * charge J ≤ capacity J * (x^2-1)

private theorem row2 : Pays 2 752 (3) := by
  have h : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  norm_num [Pays, capacity, charge, h, cutoff, weight, rate]

private theorem row3 : Pays 3 501 (309/100) := by
  have h : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  norm_num [Pays, capacity, charge, h, cutoff, weight, rate]

private theorem row4 : Pays 4 401 (323/100) := by
  have h : Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  norm_num [Pays, capacity, charge, h, cutoff, weight, rate]

private theorem row5 : Pays 5 349 (84/25) := by
  have h : Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  norm_num [Pays, capacity, charge, h, cutoff, weight, rate]

private theorem row6 : Pays 6 318 (347/100) := by
  have h : Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
  norm_num [Pays, capacity, charge, h, cutoff, weight, rate]

private theorem row8 : Pays 8 283 (73/20) := by
  have h : Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide
  norm_num [Pays, capacity, charge, h, cutoff, weight, rate]

private theorem row12 : Pays 12 252 (98/25) := by
  have h : Icc 1 12 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) := by decide
  norm_num [Pays, capacity, charge, h, cutoff, weight, rate]

theorem capacity_table :
    Pays 2 752 3 ∧ Pays 3 501 (309/100) ∧ Pays 4 401 (323/100) ∧
    Pays 5 349 (84/25) ∧ Pays 6 318 (347/100) ∧ Pays 8 283 (73/20) ∧
    Pays 12 252 (98/25) :=
  ⟨row2, row3, row4, row5, row6, row8, row12⟩

/-- Positive quadratic term in the exact change of width. -/
theorem dilation_gain {c u v : ℝ} (hc : 1 ≤ c)
    (hu : u ≤ 1) (hv : v ≤ 1) :
    v / (c-(c-1)*v) - u / (c-(c-1)*u) - c / (c-(c-1)*u)^2 * (v-u) =
      c*(c-1)*(v-u)^2 / ((c-(c-1)*u)^2*(c-(c-1)*v)) := by
  have hp : 0 < c-(c-1)*u := by nlinarith
  have hq : 0 < c-(c-1)*v := by nlinarith
  set p := c-(c-1)*u
  set q := c-(c-1)*v
  field_simp [hp.ne', hq.ne']
  unfold p q
  ring

private def alt (x : ℝ) := 1/x - 1/(3*x^3) + 1/(5*x^5) - 1/(7*x^7)
private def tail (x : ℝ) := alt x + x/(1+x^2)

/-- Rational arithmetic after integrating on the fixed intervals in the note. -/
theorem packed_tail :
    (30399:ℝ)/100000 <
    alt 3 + (-752*tail 3 + 251*tail (309/100) + 100*tail (323/100) +
        52*tail (84/25) + 31*tail (347/100) + 35*tail (73/20) + 31*tail (98/25))/10000 := by
  norm_num [alt, tail]

theorem packed_arithmetic :
    let c : ℝ := 5/4
    (1632+5586)/10000 - 662566853/1453326336 +
      (1/(3*c)-1/(81*c^2)+1/(1215*c^3)) - 30399/100000 -
      (8/5)/232*(2/3-8/15+(8/15)^3/3) < 22/100 := by
  norm_num

open Lean in
run_cmd do
  for decl in [``blend_one, ``sharp_compensation, ``blend_nonneg, ``span_bound,
               ``packing, ``cutoff_average, ``wide_point, ``window_lower,
               ``dilation_gain, ``pair_budget, ``capacity_table, ``packed_tail, ``packed_arithmetic] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.PrimePareto
