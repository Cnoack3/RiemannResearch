import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Cancellation of high-frequency triple interactions

Finite Fourier coefficients of the marked circular ensemble in
THEOREM_CATALOG_SIX_MOMENT_20261226.md. After fixing the assignment of
particles to labels and a single Fourier monomial in the projection density,
the contributions factor into one-particle integrals. These proofs give
the cancellation after expanding the product over active labels.
The point-process construction and passage to a limit are on paper.
-/

namespace RiemannResearch.Analysis.TripleInteraction

open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

omit [DecidableEq κ] in
theorem nonnegative_weight (J : Finset κ) (p : κ → ℝ)
    (hp : ∀ j ∈ J, |p j| ≤ 1) : 0 ≤ ∏ j ∈ J, (1 - p j) :=
  Finset.prod_nonneg fun j hj => sub_nonneg.mpr (le_trans (le_abs_self _) (hp j hj))

/-- For a selected triple the mark probability cancels its denominator.
At zero mass both sides vanish. -/
theorem cancel_weight (h w : ℝ) (h0 : |h| ≤ w) : w * (h / w) = h := by
  by_cases hw : w = 0
  · subst w
    have he := abs_nonpos_iff.mp h0
    simp [he]
  exact mul_div_cancel₀ h hw

/-- After expansion, selected particles contribute high-frequency coefficients.
All other coefficients include the original mark probability. -/
noncomputable def expanded (J : Finset κ) (mark : ι → κ) (low high : ι → ℂ) : ℂ :=
  ∑ s ∈ J.powerset, (-1 : ℂ) ^ s.card *
    ∏ i, if mark i ∈ s then high i else low i

theorem expansion_eq (J : Finset κ) (mark : ι → κ) (low high : ι → ℂ)
    (hkill : ∀ j ∈ J, ∃ i, mark i = j ∧ high i = 0) :
    expanded J mark low high = ∏ i, low i := by
  unfold expanded
  rw [Finset.sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset J))]
  · simp
  intro s hs hne
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨i,hi,hz⟩ := hkill j (mem_powerset.mp hs hj)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,hj,hz]), mul_zero]

/-- The projection determinant has individual frequencies below N. A
particle with tested frequency at most 2N cannot cancel a mode above 3N. -/
theorem band_cancellation (N : ℕ) (J : Finset κ) (mark : ι → κ)
    (base test : ι → ℤ) (low : ι → ℂ) (high : ι → ℤ → ℂ)
    (hb : ∀ i, |base i| < (N : ℤ))
    (hh : ∀ i z, |z| ≤ 3 * (N : ℤ) → high i z = 0)
    (hJ : ∀ j ∈ J, ∃ i, mark i = j ∧ |test i| ≤ 2 * (N : ℤ)) :
    expanded J mark low (fun i => high i (base i + test i)) = ∏ i, low i := by
  apply expansion_eq
  intro j hj
  obtain ⟨i,hi,ht⟩ := hJ j hj
  refine ⟨i,hi,hh i _ ?_⟩
  exact (abs_add_le _ _).trans (by linarith [hb i])

theorem pair_cancellation (N : ℕ) (J : Finset κ) (mark : ι → κ)
    (base test : ι → ℤ) (low : ι → ℂ) (high : ι → ℤ → ℂ)
    (hb : ∀ i, |base i| < (N : ℤ))
    (hh : ∀ i z, |z| ≤ 3 * (N : ℤ) → high i z = 0)
    (hJ : ∀ j ∈ J, 3 ≤ (univ.filter fun i => mark i = j).card)
    (S : Finset ι) (hs : S.card ≤ 2) (ht : ∀ i ∉ S, test i = 0) :
    expanded J mark low (fun i => high i (base i + test i)) = ∏ i, low i := by
  classical
  refine band_cancellation N J mark base test low high hb hh ?_
  intro j hj
  have he : ¬ (univ.filter fun i => mark i = j) ⊆ S := by
    intro h
    exact (by omega : ¬ (3 : ℕ) ≤ 2) ((hJ j hj).trans ((card_le_card h).trans hs))
  obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp he
  refine ⟨i,(mem_filter.mp hi).2,?_⟩
  rw [ht i hni,abs_zero]
  positivity

end RiemannResearch.Analysis.TripleInteraction
