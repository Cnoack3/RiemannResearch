/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MontgomeryFejerCertificate

/-!
# Multiplicity-weighted reflected pairs in the Fejér certificate

The analytic diagonal retains all ordered pairs belonging to the same
complex zero. Its complement at equal height is a sum over distinct
complex zeros with the product of their analytic orders. Reflection
preserves the order. The two orientations of one off-line reflected pair
therefore contribute exactly twice the squared order, at every later height.
-/

noncomputable section
open Zeta23
open scoped BigOperators

namespace RiemannResearch.Analysis.ActualZeroCollisionCertificate
open ActualZeroOrdinate

/-- Multiplicity-weighted ordered pairs of distinct complex zeros at equal height. -/
def distinctZeroPairWeight (ρ σ : ℂ) : ℕ :=
  if ρ.im = σ.im ∧ ρ ≠ σ then zeroMult ρ * zeroMult σ else 0

private theorem sum_over_copies (T : ℝ) (f : ℂ → ℕ) :
    (∑ c : Copies T, f c.1.1) = ∑ ρ ∈ cutoff T, zeroMult ρ * f ρ := by
  classical
  simp [Copies, Fintype.sum_sigma,
    ← Finset.sum_attach (cutoff T) (fun ρ => zeroMult ρ * f ρ)]

/-- Group the two occurrence sums by their underlying complex zeros. -/
theorem distinctZeroCollision_eq_sum_pairWeights (T : ℝ) :
    distinctZeroCollision T =
      ∑ ρ ∈ cutoff T, ∑ σ ∈ cutoff T, distinctZeroPairWeight ρ σ := by
  classical
  let f : ℂ → ℂ → ℕ := fun ρ σ => if ρ.im = σ.im ∧ ρ ≠ σ then 1 else 0
  change (∑ i : Copies T, ∑ j : Copies T, f i.1.1 j.1.1) = _
  simp_rw [sum_over_copies T]
  rw [sum_over_copies T (fun ρ => ∑ σ ∈ cutoff T, zeroMult σ * f ρ σ)]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : ρ.im = σ.im ∧ ρ ≠ σ <;> simp [f,distinctZeroPairWeight,h]

private theorem distinct_of_off_line {ρ : ℂ} (hoff : ρ.re ≠ 1 / 2) : ρ ≠ reflect ρ := by
  intro he
  have hr := congrArg Complex.re he
  rw [reflect_re] at hr
  exact hoff (by linarith)

/-- The exact contribution of all ordered reflected pairs among the
distinct-zero collisions, with every other equal-height pair retained. -/
theorem distinctZeroCollision_eq_reflected_add_remaining (T : ℝ) :
    distinctZeroCollision T =
      (∑ ρ ∈ cutoff T, if ρ.re ≠ 1 / 2 then (zeroMult ρ)^2 else 0) +
        ∑ ρ ∈ cutoff T, ∑ σ ∈ cutoff T,
          if σ ≠ reflect ρ then distinctZeroPairWeight ρ σ else 0 := by
  classical
  rw [distinctZeroCollision_eq_sum_pairWeights,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hm : zeroMult (reflect ρ) = zeroMult ρ := zetaSeam.mult_reflect ρ (mem_cutoff.mp hρ).1
  have hmirror : distinctZeroPairWeight ρ (reflect ρ) =
      (if ρ.re ≠ 1 / 2 then (zeroMult ρ)^2 else 0) := by
    by_cases hl : ρ.re = 1 / 2
    · have he : reflect ρ = ρ := Complex.ext (by rw [reflect_re,hl]; norm_num) (reflect_im ρ)
      simp [distinctZeroPairWeight,hl,he]
    · have hcross : ρ.im = (reflect ρ).im ∧ ρ ≠ reflect ρ :=
        ⟨(reflect_im ρ).symm, distinct_of_off_line hl⟩
      simp only [distinctZeroPairWeight, if_pos hcross, if_pos hl, hm, pow_two]
  have hsum : (∑ σ ∈ cutoff T, if σ = reflect ρ then distinctZeroPairWeight ρ σ else 0) =
      distinctZeroPairWeight ρ (reflect ρ) := by simp [reflect_mem hρ]
  rw [← hmirror,← hsum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases he : σ = reflect ρ <;> simp [he]

/-- A given reflected pair of order k contributes 2k² to the cumulative
distinct-zero count, even in the presence of other zeros at its height. -/
theorem two_mul_mult_sq_le_distinctZeroCollision {ρ : ℂ} {T : ℝ}
    (hρ : ρ ∈ cutoff T) (hoff : ρ.re ≠ 1 / 2) :
    2 * (zeroMult ρ)^2 ≤ distinctZeroCollision T := by
  classical
  let f := fun σ : ℂ => if σ.re ≠ 1 / 2 then (zeroMult σ)^2 else 0
  have hsub : ({ρ,reflect ρ} : Finset ℂ) ⊆ cutoff T := by
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hσ
    · exact hρ
    · obtain rfl := Finset.mem_singleton.mp hσ
      exact reflect_mem hρ
  have href : (reflect ρ).re ≠ 1 / 2 := by rw [reflect_re]; intro h; exact hoff (by linarith)
  have hm : zeroMult (reflect ρ) = zeroMult ρ := zetaSeam.mult_reflect ρ (mem_cutoff.mp hρ).1
  have hpair : (∑ σ ∈ ({ρ,reflect ρ} : Finset ℂ), f σ) = 2*(zeroMult ρ)^2 := by
    rw [Finset.sum_pair (distinct_of_off_line hoff)]
    simp only [f,if_pos hoff,if_pos href,hm,two_mul]
  rw [distinctZeroCollision_eq_reflected_add_remaining,← hpair]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub (by intros; omega)).trans
  exact Nat.le_add_right _ _

/-- An equal-height pair cannot straddle a height cutoff. All the new
distinct-zero collisions therefore belong wholly to the admitted window. -/
theorem distinctZeroCollision_height_increment_exact {S T : ℝ} (hST : S ≤ T) :
    distinctZeroCollision T = distinctZeroCollision S +
      ∑ ρ ∈ cutoff T \ cutoff S, ∑ σ ∈ cutoff T \ cutoff S, distinctZeroPairWeight ρ σ := by
  classical
  let A := cutoff S
  let B := cutoff T \ A
  have hsub : A ⊆ cutoff T := by
    intro ρ hρ
    obtain ⟨hz,hi,hS⟩ := mem_cutoff.mp hρ
    exact mem_cutoff.mpr ⟨hz,hi,hS.trans hST⟩
  have hu : cutoff T = A ∪ B := by
    ext ρ
    by_cases hρ : ρ ∈ A
    · simp [B,hρ,hsub hρ]
    · simp [B,hρ]
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha
  have hheight {ρ σ : ℂ} (hρ : ρ ∈ A) (hσ : σ ∈ B) : ρ.im < σ.im := by
    have hz := mem_cutoff.mp (Finset.mem_sdiff.mp hσ).1
    have hhi : S < σ.im := lt_of_not_ge (fun hs =>
      (Finset.mem_sdiff.mp hσ).2 (mem_cutoff.mpr ⟨hz.1,hz.2.1,hs⟩))
    exact (mem_cutoff.mp hρ).2.2.trans_lt hhi
  have hab (ρ) (hρ : ρ ∈ A) : (∑ σ ∈ B, distinctZeroPairWeight ρ σ) = 0 := by
    apply Finset.sum_eq_zero
    intro σ hσ
    simp [distinctZeroPairWeight,(hheight hρ hσ).ne]
  have hba (ρ) (hρ : ρ ∈ B) : (∑ σ ∈ A, distinctZeroPairWeight ρ σ) = 0 := by
    apply Finset.sum_eq_zero
    intro σ hσ
    simp [distinctZeroPairWeight,(hheight hσ hρ).ne']
  rw [distinctZeroCollision_eq_sum_pairWeights,distinctZeroCollision_eq_sum_pairWeights]
  change (∑ ρ ∈ cutoff T, ∑ σ ∈ cutoff T, distinctZeroPairWeight ρ σ) =
    (∑ ρ ∈ A, ∑ σ ∈ A, distinctZeroPairWeight ρ σ) + ∑ ρ ∈ B, ∑ σ ∈ B, distinctZeroPairWeight ρ σ
  conv_lhs => rw [hu,Finset.sum_union hdis]
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.sum_union hdis,hab ρ hρ,add_zero]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.sum_union hdis,hba ρ hρ,zero_add]

/-- Increasing the upper height cutoff retains all distinct-zero collisions. -/
theorem distinctZeroCollision_monotone : Monotone distinctZeroCollision := by
  intro S T hST
  rw [distinctZeroCollision_height_increment_exact hST]
  exact Nat.le_add_right _ _

end RiemannResearch.Analysis.ActualZeroCollisionCertificate

namespace RiemannResearch.Analysis.MontgomeryFormFactor
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- The specified root's analytic order imposes a lower bound on every
positive Fejér bandwidth at every later positive cutoff exceeding one. -/
theorem two_mul_mult_sq_le_normalized_fejer_sub_analytic {ρ : ℂ} {T R : ℝ}
    (hz : IsNontrivialZero ρ) (hi : 0 < ρ.im) (hoff : ρ.re ≠ 1 / 2)
    (hheight : ρ.im ≤ T) (hT : 1 < T) (hR : 0 < R) :
    2*(zeroMult ρ : ℝ)^2 ≤ (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R -
      (analyticPairCount T : ℝ) := by
  have h : 2*(zeroMult ρ : ℝ)^2 ≤ (distinctZeroCollision T : ℝ) := by
    exact_mod_cast two_mul_mult_sq_le_distinctZeroCollision (mem_cutoff.mpr ⟨hz,hi,hheight⟩) hoff
  rw [normalized_fejer_sub_analytic_eq hT hR]
  exact h.trans (le_add_of_nonneg_right (fejerNonzeroGapRemainder_nonneg T R))

end RiemannResearch.Analysis.MontgomeryFormFactor

open RiemannResearch.Analysis.ActualZeroCollisionCertificate
open RiemannResearch.Analysis.MontgomeryFormFactor

/--
info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.distinctZeroCollision_eq_reflected_add_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms distinctZeroCollision_eq_reflected_add_remaining

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.two_mul_mult_sq_le_normalized_fejer_sub_analytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_mul_mult_sq_le_normalized_fejer_sub_analytic

/--
info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.distinctZeroCollision_height_increment_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms distinctZeroCollision_height_increment_exact

/--
info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.distinctZeroCollision_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms distinctZeroCollision_monotone
