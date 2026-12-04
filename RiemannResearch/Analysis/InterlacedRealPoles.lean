/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive residues for interlaced real poles and zeros

For a finite family with aᵢ ≤ bᵢ ≤ aⱼ whenever i < j, the rational
product ∏ (z+bᵢ)/(z+aᵢ) is one plus a sum of simple fractions with
nonnegative real residues. Repeated endpoints bᵢ = aⱼ are allowed.
The poles aᵢ themselves are distinct. Both half-plane inequalities
are uniform in the length of the family.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.InterlacedRealPoles

/-- The first n pairs have distinct poles and their intervening intervals are ordered. -/
def Interlaces (a b : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i < n, a i ≤ b i) ∧
    ∀ i j, i < j → j < n → a i < a j ∧ b i ≤ a j

/-- Ratio of the numerator and denominator factors at a complex argument. -/
def ratioProduct (a b : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∏ i ∈ Finset.range n, (z + (b i : ℂ)) / (z + (a i : ℂ))

private theorem update_term {z A B p w : ℂ} (hp : z + p ≠ 0) (hA : z + A ≠ 0)
    (hAp : A - p ≠ 0) :
    w/(z + p) * ((z+B)/(z + A)) =
      (w*((B-p)/(A - p)))/(z + p) - ((B-A)/(z + A))*(w/(A - p)) := by
  field_simp [hp, hA, hAp]
  ring

private theorem ratio_at_new_pole {a b w : ℕ → ℝ} {n : ℕ}
    (ha : ∀ i < n, a i < a n)
    (hex : ∀ z : ℂ, (∀ i < n, z+(a i : ℂ) ≠ 0) →
      ratioProduct a b n z = 1 + ∑ i ∈ Finset.range n, (w i : ℂ)/(z+(a i : ℂ))) :
    ((∏ i ∈ Finset.range n, (a n-b i)/(a n-a i) : ℝ) : ℂ) =
      1 - ∑ i ∈ Finset.range n, (w i : ℂ)/((a n : ℂ)-(a i : ℂ)) := by
  have hp (i : ℕ) (hi : i < n) : -(a n : ℂ)+(a i : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at he
    linarith only [he,ha i hi]
  have h := hex (-(a n : ℂ)) hp
  have hprod : ratioProduct a b n (-(a n : ℂ)) =
      ((∏ i ∈ Finset.range n, (a n-b i)/(a n-a i) : ℝ) : ℂ) := by
    unfold ratioProduct
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    rw [show -(a n : ℂ)+(b i : ℂ) = -((a n : ℂ)-(b i : ℂ)) by ring,
      show -(a n : ℂ)+(a i : ℂ) = -((a n : ℂ)-(a i : ℂ)) by ring, neg_div_neg_eq]
  have hsum : (∑ i ∈ Finset.range n, (w i : ℂ)/(-(a n : ℂ)+(a i : ℂ))) =
      -(∑ i ∈ Finset.range n, (w i : ℂ)/((a n : ℂ)-(a i : ℂ))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show -(a n : ℂ)+(a i : ℂ) = -((a n : ℂ)-(a i : ℂ)) by ring, div_neg]
  rw [hprod,hsum] at h
  simpa only [sub_eq_add_neg] using h

/-- Every interlaced product has a positive simple-pole expansion.
The coefficients are independent of the argument z. -/
theorem exists_nonnegative_residues (a b : ℕ → ℝ) (n : ℕ) (h : Interlaces a b n) :
    ∃ w : ℕ → ℝ, (∀ i < n, 0 ≤ w i) ∧
      ∀ z : ℂ, (∀ i < n, z+(a i : ℂ) ≠ 0) →
        ratioProduct a b n z = 1 + ∑ i ∈ Finset.range n, (w i : ℂ)/(z+(a i : ℂ)) := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0, fun _ _ => le_rfl, fun z _ => by simp [ratioProduct]⟩
  | succ n ih =>
    have hprev : Interlaces a b n :=
      ⟨fun i hi => h.1 i (Nat.lt_succ_of_lt hi), fun i j hij hj =>
        h.2 i j hij (Nat.lt_succ_of_lt hj)⟩
    obtain ⟨w,hw,hex⟩ := ih hprev
    have ha (i : ℕ) (hi : i < n) : a i < a n := (h.2 i n hi (Nat.lt_succ_self _)).1
    have hb (i : ℕ) (hi : i < n) : b i ≤ a n := (h.2 i n hi (Nat.lt_succ_self _)).2
    have han : a n ≤ b n := h.1 n (Nat.lt_succ_self _)
    let v : ℝ := ∏ i ∈ Finset.range n, (a n-b i)/(a n-a i)
    have hv : 0 ≤ v := Finset.prod_nonneg fun i hi =>
      div_nonneg (sub_nonneg.mpr (hb i (Finset.mem_range.mp hi)))
        (sub_nonneg.mpr (ha i (Finset.mem_range.mp hi)).le)
    let w' : ℕ → ℝ := fun i => if i = n then (b n-a n)*v else
      w i*((b n-a i)/(a n-a i))
    refine ⟨w', ?_, ?_⟩
    · intro i hi
      by_cases he : i = n
      · simp only [w',he,if_true]
        exact mul_nonneg (sub_nonneg.mpr han) hv
      · have hin : i < n := by omega
        simp only [w',if_neg he]
        exact mul_nonneg (hw i hin) (div_nonneg (sub_nonneg.mpr ((ha i hin).le.trans han))
          (sub_nonneg.mpr (ha i hin).le))
    · intro z hz
      let c : ℂ := (b n : ℂ) - (a n : ℂ)
      let f : ℕ → ℂ := fun i => (w i : ℂ)/(z+(a i : ℂ))
      let g : ℕ → ℂ := fun i => (w i : ℂ)/((a n : ℂ)-(a i : ℂ))
      let f' : ℕ → ℂ := fun i => (w' i : ℂ)/(z+(a i : ℂ))
      have hz' (i : ℕ) (hi : i<n) := hz i (Nat.lt_succ_of_lt hi)
      have hzn := hz n (Nat.lt_succ_self _)
      have hbase := hex z hz'
      have hterms : (∑ i ∈ Finset.range n, f i) * ((z+(b n : ℂ))/(z+(a n : ℂ))) =
          (∑ i ∈ Finset.range n, f' i) - (c/(z+(a n : ℂ))) * ∑ i ∈ Finset.range n, g i := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hin := Finset.mem_range.mp hi
        have hp : (a n : ℂ)-(a i : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast (ha i hin).ne')
        simp only [f,g,f',w',if_neg hin.ne,c]
        push_cast
        exact update_term (hz' i hin) hzn hp
      have hratio : (z+(b n : ℂ))/(z+(a n : ℂ)) = 1+c/(z+(a n : ℂ)) := by
        dsimp [c]
        field_simp [hzn] <;> ring
      have hv' : (v : ℂ) = 1-∑ i ∈ Finset.range n, g i :=
        ratio_at_new_pole ha hex
      have hn : (w' n : ℂ) = c*(v : ℂ) := by simp [w',c]
      change ratioProduct a b (n+1) z = 1 + ∑ i ∈ Finset.range (n+1), f' i
      rw [show ratioProduct a b (n+1) z = ratioProduct a b n z *
        ((z+(b n : ℂ))/(z+(a n : ℂ))) by simp only [ratioProduct, Finset.prod_range_succ],
        hbase, add_mul, one_mul, hterms, hratio, Finset.sum_range_succ]
      change _ = 1 + ((∑ i ∈ Finset.range n, f' i) + (w' n : ℂ)/(z+(a n : ℂ)))
      rw [hn,hv']
      ring

private theorem pole_pos_ne_zero {x : ℝ} {z : ℂ} (hx : 0 < x) (hz : 0 ≤ z.re) :
    z+(x : ℂ) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at he
  linarith only [he,hx,hz]

/-- On the closed right half-plane the interlaced product has real part at least one.
Its imaginary part has the opposite sign from the imaginary part of the argument. -/
theorem ratioProduct_half_plane {a b : ℕ → ℝ} {n : ℕ} (h : Interlaces a b n)
    (ha : ∀ i < n, 0 < a i) {z : ℂ} (hz : 0 ≤ z.re) :
    1 ≤ (ratioProduct a b n z).re ∧ z.im * (ratioProduct a b n z).im ≤ 0 := by
  obtain ⟨w,hw,he⟩ := exists_nonnegative_residues a b n h
  rw [he z (fun i hi => pole_pos_ne_zero (ha i hi) hz), Complex.add_re, Complex.one_re,
    Complex.re_sum, Complex.add_im, Complex.one_im, zero_add, Complex.im_sum, Finset.mul_sum]
  constructor
  · apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro i hi
    have hw' := hw i (Finset.mem_range.mp hi)
    have ha' := ha i (Finset.mem_range.mp hi)
    rw [Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, zero_mul, zero_div, add_zero]
    exact div_nonneg (mul_nonneg hw' (add_nonneg hz ha'.le)) (Complex.normSq_nonneg _)
  · apply Finset.sum_nonpos
    intro i hi
    have hw' := hw i (Finset.mem_range.mp hi)
    rw [Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero, zero_mul, zero_div, zero_sub]
    rw [mul_neg, neg_nonpos, ← mul_div_assoc]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    nlinarith only [mul_nonneg hw' (sq_nonneg z.im)]

/--
info: 'RiemannResearch.Analysis.InterlacedRealPoles.exists_nonnegative_residues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_nonnegative_residues

/--
info: 'RiemannResearch.Analysis.InterlacedRealPoles.ratioProduct_half_plane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ratioProduct_half_plane

end RiemannResearch.Analysis.InterlacedRealPoles
