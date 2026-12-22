/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicPhaseCoherence
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Signed dyadic windows from two-time phase readings

Source: December 21 common prime-ordinate program, signed dyadic test.
Transport the first prime set by adding two before taking its intersection
with the second. All sampled times use the same empirical phase kernel.
Only the sign of the window outside the block is required. Its upper
bound inside follows from the absolute coefficient budget. No positivity
of the resulting arithmetic reading is asserted.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.DyadicPhaseWindow
open DyadicPhaseCoherence ZeroOrdinate

variable {ι : Type} (J : Finset ι) (d : ι → ℂ)

def mix (f : ι → ℂ) : ℂ := ∑ j ∈ J, d j * f j

theorem mix_sub (f g : ι → ℂ) :
    mix J d f - mix J d g = mix J d (fun j => f j - g j) := by
  simp only [mix, mul_sub, sum_sub_distrib]

theorem mix_bound {E : ℝ} (hd : ∑ j ∈ J, ‖d j‖ = 1)
    (f : ι → ℂ) (hf : ∀ j ∈ J, ‖f j‖ ≤ E) : ‖mix J d f‖ ≤ E := by
  calc
    _ ≤ ∑ j ∈ J, ‖d j * f j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J, ‖d j‖ * E := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf j hj) (norm_nonneg _)
    _ = E := by rw [← sum_mul, hd, one_mul]

variable (t s : ι → ℝ)

def response (a : ℕ) : ℝ :=
  (mix J d (fun j => phase (Real.log a) (t j - s j))).re

theorem matched_mix (D : Finset ℕ) (w : ℕ → ℝ) :
    (mix J d (fun j => ∑ a ∈ D, (w a : ℂ) * phase (Real.log a) (t j - s j))).re =
      ∑ a ∈ D, w a * response J d t s a := by
  unfold mix
  simp only [Finset.mul_sum]
  rw [sum_comm, Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [response, mix, Complex.re_sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  simp

theorem response_le_one (hd : ∑ j ∈ J, ‖d j‖ = 1) (a : ℕ) :
    response J d t s a ≤ 1 := by
  unfold response
  exact (Complex.re_le_norm _).trans (mix_bound J d hd _ (by intro j hj; simp))

def inside (X a : ℕ) : Prop := X + 2 < a ∧ a ≤ 2 * X + 2

instance (X a : ℕ) : Decidable (inside X a) := by unfold inside; infer_instance

/-- Counting transported right endpoints includes both partners above 2X
when the corresponding starts are in the block. -/
theorem shifted_card (X : ℕ) (P Q : Finset ℕ) :
    (((P.image fun p => p + 2) ∩ Q).filter (inside X)).card =
      (P.filter fun p => X < p ∧ p ≤ 2 * X ∧ p + 2 ∈ Q).card := by
  have he : ((P.image fun p => p + 2) ∩ Q).filter (inside X) =
      (P.filter fun p => X < p ∧ p ≤ 2 * X ∧ p + 2 ∈ Q).image (fun p => p + 2) := by
    ext a
    simp only [mem_filter, mem_inter, mem_image, inside]
    constructor
    · rintro ⟨⟨⟨p, hp, rfl⟩, hq⟩, hl, hu⟩
      exact ⟨p, ⟨hp, Nat.lt_of_add_lt_add_right hl, Nat.le_of_add_le_add_right hu, hq⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hl, hu, hq⟩, rfl⟩
      exact ⟨⟨⟨p, hp, rfl⟩, hq⟩, Nat.add_lt_add_right hl 2, Nat.add_le_add_right hu 2⟩
  rw [he]
  exact card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

/-- Exact signed remainder after mixing and a one-sided arithmetic bound.
The mass charged for leakage excludes every matched coefficient product. -/
theorem window_transfer {T R δ M : ℝ} (A B : Finset ℕ) (K : ℕ → ℕ → ℝ) (k X : ℕ)
    (u v : ℕ → ℂ) (w : ℕ → ℝ)
    (h : (labels T).Nonempty)
    (ha : ∀ a ∈ A, 0 < variance T R a)
    (hb : ∀ b ∈ B, 0 < variance T R b)
    (hk : ∀ a ∈ A, a ∈ B → K a a = 1)
    (hr : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → |K a b| ≤ 1)
    (hg : ∀ a ∈ A, ∀ b ∈ B, a ≠ b →
      δ * (variance T R a * variance T R b) + Complex.normSq (residual T R a b) ≤
        variance T R b * (1 - Complex.normSq (raw T R a b)))
    (hd : ∑ j ∈ J, ‖d j‖ = 1)
    (hw : ∀ a ∈ A ∩ B, u a * conj (v a) = (w a : ℂ))
    (hw0 : ∀ a ∈ A ∩ B, 0 ≤ w a)
    (hwM : ∀ a ∈ A ∩ B, inside X a → w a ≤ M)
    (hout : ∀ a ∈ A ∩ B, ¬ inside X a → response J d t s a ≤ 0) :
    let F := fun j => ∑ a ∈ A, ∑ b ∈ B, twoTimeTerm T R K k u v (t j) (s j) a b
    let G := fun j => ∑ a ∈ A, ∑ b ∈ B,
      if a = b then 0 else twoTimeTerm T R K k u v (t j) (s j) a b
    let E := ((∑ a ∈ A, ‖u a‖) * (∑ b ∈ B, ‖v b‖) -
      (∑ a ∈ A ∩ B, ‖u a‖ * ‖v a‖)) * (1 - δ)^k
    (mix J d F).re = (∑ a ∈ A ∩ B, w a * response J d t s a) + (mix J d G).re ∧
    ‖mix J d G‖ ≤ E ∧
    (mix J d F).re ≤ (((A ∩ B).filter (inside X)).card : ℝ) * M + E := by
  intro F G E
  let H := fun j => ∑ a ∈ A ∩ B, (w a : ℂ) * phase (Real.log a) (t j - s j)
  have aux (j : ι) : F j - H j = G j ∧ ‖G j‖ ≤ E := by
    have hdiag : H j = ∑ a ∈ A ∩ B,
        u a * conj (v a) * phase (Real.log a) (t j - s j) := by
      refine sum_congr rfl fun a ia => ?_
      rw [hw a ia]
    rw [hdiag]
    exact twoTime_error A B K k u v (t j) (s j) h ha hb hk hr hg
  have he : mix J d F - mix J d H = mix J d G := by
    rw [mix_sub]
    exact congrArg (mix J d) (funext fun j => (aux j).1)
  have hex : (mix J d F).re = (∑ a ∈ A ∩ B, w a * response J d t s a) +
      (mix J d G).re := by
    rw [sub_eq_iff_eq_add.mp he, Complex.add_re, add_comm]
    exact congrArg (fun z => z + (mix J d G).re) (matched_mix J d t s (A ∩ B) w)
  have hG := mix_bound J d hd G (fun j _ => (aux j).2)
  refine ⟨hex, hG, ?_⟩
  rw [hex]
  refine add_le_add ?_ ((Complex.re_le_norm _).trans hG)
  calc
    _ ≤ ∑ a ∈ A ∩ B, if inside X a then M else 0 := by
      refine sum_le_sum fun a ia => ?_
      by_cases hx : inside X a
      · rw [if_pos hx]
        exact (mul_le_of_le_one_right (hw0 a ia) (response_le_one J d t s hd a)).trans
          (hwM a ia hx)
      · rw [if_neg hx]
        exact mul_nonpos_of_nonneg_of_nonpos (hw0 a ia) (hout a ia hx)
    _ = _ := by rw [← sum_filter]; simp

/--
info: 'RiemannResearch.Analysis.DyadicPhaseWindow.mix_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mix_sub

/--
info: 'RiemannResearch.Analysis.DyadicPhaseWindow.mix_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mix_bound

/--
info: 'RiemannResearch.Analysis.DyadicPhaseWindow.matched_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matched_mix

/--
info: 'RiemannResearch.Analysis.DyadicPhaseWindow.response_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms response_le_one

/--
info: 'RiemannResearch.Analysis.DyadicPhaseWindow.shifted_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shifted_card

/--
info: 'RiemannResearch.Analysis.DyadicPhaseWindow.window_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms window_transfer

end RiemannResearch.Analysis.DyadicPhaseWindow
