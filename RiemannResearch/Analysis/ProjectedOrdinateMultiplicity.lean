import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Reflection at a single projected zeta ordinate

The fibre contains every analytic multiplicity copy. Its critical contribution
is the analytic order at the unique point with coordinates (1/2, τ), with
zero contribution if this point is absent from the positive cutoff.
The remaining copies occur in reflected pairs. The cases of multiplicities one
and two appear in Goldston, Lee, Schettler and Suriajaya, §7,
https://doi.org/10.1112/mtk.70127. The general identity follows by reflection.
-/

noncomputable section
open scoped BigOperators
open Zeta23

namespace RiemannResearch.Analysis.ActualZeroCollisionCertificate
open ActualZeroOrdinate

/-- Critical-line order in the cutoff, including zero for an absent point. -/
def criticalOrderAt (T τ : ℝ) : ℕ :=
  if (⟨1 / 2, τ⟩ : ℂ) ∈ cutoff T then zeroMult ⟨1 / 2, τ⟩ else 0

/-- Distinct roots to the right of the critical line at exactly this height. -/
def rightRootsAt (T τ : ℝ) : Finset ℂ :=
  (cutoff T).filter (fun ρ => ρ.im = τ ∧ 1 / 2 < ρ.re)

/-- Right-hand occurrences, with their analytic multiplicities. -/
def rightOccurrencesAt (T τ : ℝ) : ℕ := ∑ ρ ∈ rightRootsAt T τ, zeroMult ρ

/-- Horizontal multiplicity is the analytic-order sum at the specified height. -/
theorem actualOrdinateMultiplicity_eq_height_sum (T τ : ℝ) :
    actualOrdinateMultiplicity T τ =
      ∑ ρ ∈ cutoff T, if ρ.im = τ then zeroMult ρ else 0 := by
  classical
  unfold actualOrdinateMultiplicity OrdinateCollisionCertificate.ordinateMultiplicity
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
  change (∑ x : {ρ // ρ ∈ cutoff T}, ∑ _j : Fin (zeroMult x.val),
    if x.val.im = τ then (1 : ℕ) else 0) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    mul_ite, mul_one, mul_zero]
  exact Finset.sum_attach (cutoff T) (fun ρ => if ρ.im = τ then zeroMult ρ else 0)

/-- The pointwise reflection identity for the actual zero occurrence list. -/
theorem projectedMultiplicity_eq_critical_add_twice_right (T τ : ℝ) :
    actualOrdinateMultiplicity T τ = criticalOrderAt T τ + 2 * rightOccurrencesAt T τ := by
  classical
  let z : ℂ := ⟨1 / 2, τ⟩
  let L := (cutoff T).filter (fun ρ => ρ.im = τ ∧ ρ.re < 1 / 2)
  have href : (∑ ρ ∈ L, zeroMult ρ) = rightOccurrencesAt T τ := by
    apply Finset.sum_bij (fun ρ _ => reflect ρ)
    · intro ρ hρ
      obtain ⟨hm, ht, hleft⟩ := Finset.mem_filter.mp hρ
      exact Finset.mem_filter.mpr ⟨reflect_mem hm, (reflect_im ρ).trans ht, by
        rw [reflect_re]; linarith⟩
    · intro a _ b _ h
      simpa only [reflect_reflect] using congrArg reflect h
    · intro ρ hρ
      obtain ⟨hm, ht, hright⟩ := Finset.mem_filter.mp hρ
      refine ⟨reflect ρ, Finset.mem_filter.mpr ⟨reflect_mem hm, (reflect_im ρ).trans ht, ?_⟩,
        reflect_reflect ρ⟩
      rw [reflect_re]; linarith
    · intro ρ hρ
      exact (zetaSeam.mult_reflect ρ (mem_cutoff.mp (Finset.mem_filter.mp hρ).1).1).symm
  have hsplit : actualOrdinateMultiplicity T τ =
      (∑ ρ ∈ cutoff T, if ρ = z then zeroMult ρ else 0) +
      (∑ ρ ∈ L, zeroMult ρ) + rightOccurrencesAt T τ := by
    rw [actualOrdinateMultiplicity_eq_height_sum]
    simp only [L, rightOccurrencesAt, rightRootsAt, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    have hz : ρ = z ↔ ρ.re = 1 / 2 ∧ ρ.im = τ :=
      ⟨fun h => ⟨congrArg Complex.re h, congrArg Complex.im h⟩,
        fun h => Complex.ext h.1 h.2⟩
    simp only [hz]
    by_cases ht : ρ.im = τ
    · rcases lt_trichotomy ρ.re (1 / 2) with h | h | h
      · simp [-one_div, ht, h, h.ne, h.not_gt]
      · simp [ht, h]
      · simp [-one_div, ht, h, h.ne', h.not_gt]
    · simp [ht]
  rw [href] at hsplit
  simpa [criticalOrderAt, z, two_mul, Nat.add_assoc] using hsplit

theorem projectedMultiplicity_one_iff (T τ : ℝ) :
    actualOrdinateMultiplicity T τ = 1 ↔ criticalOrderAt T τ = 1 ∧ rightOccurrencesAt T τ = 0 := by
  have h := projectedMultiplicity_eq_critical_add_twice_right T τ
  omega

theorem odd_projectedMultiplicity_iff (T τ : ℝ) :
    Odd (actualOrdinateMultiplicity T τ) ↔ Odd (criticalOrderAt T τ) := by
  rw [Nat.odd_iff, Nat.odd_iff, projectedMultiplicity_eq_critical_add_twice_right]
  omega

theorem critical_zero_of_odd_projectedMultiplicity {T τ : ℝ}
    (h : Odd (actualOrdinateMultiplicity T τ)) :
    (⟨1 / 2, τ⟩ : ℂ) ∈ cutoff T ∧ Odd (zeroMult ⟨1 / 2, τ⟩) := by
  have ho := (odd_projectedMultiplicity_iff T τ).mp h
  by_cases hz : (⟨1 / 2, τ⟩ : ℂ) ∈ cutoff T
  · rw [criticalOrderAt, if_pos hz] at ho
    exact ⟨hz, ho⟩
  · rw [criticalOrderAt, if_neg hz] at ho
    simp at ho

theorem projectedMultiplicity_two_iff (T τ : ℝ) :
    actualOrdinateMultiplicity T τ = 2 ↔
      (criticalOrderAt T τ = 2 ∧ rightOccurrencesAt T τ = 0) ∨
      (criticalOrderAt T τ = 0 ∧ rightOccurrencesAt T τ = 1) := by
  have h := projectedMultiplicity_eq_critical_add_twice_right T τ
  omega

/-- A single right-hand occurrence gives one simple root and a distinct simple
reflected root. The singleton equality excludes every other right-hand root. -/
theorem simple_reflected_pair_of_one_right {T τ : ℝ} (h : rightOccurrencesAt T τ = 1) :
    ∃ ρ : ℂ, rightRootsAt T τ = {ρ} ∧ zeroMult ρ = 1 ∧
      reflect ρ ∈ cutoff T ∧ (reflect ρ).im = τ ∧ (reflect ρ).re < 1 / 2 ∧
      zeroMult (reflect ρ) = 1 := by
  classical
  have hc : (rightRootsAt T τ).card ≤ rightOccurrencesAt T τ := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun ρ hρ => multiplicity_pos (Finset.mem_filter.mp hρ).1
  have hn : (rightRootsAt T τ).Nonempty := by
    by_contra he
    simp [rightOccurrencesAt, Finset.not_nonempty_iff_eq_empty.mp he] at h
  have hcard : (rightRootsAt T τ).card = 1 := le_antisymm (hc.trans h.le) hn.card_pos
  obtain ⟨ρ, he⟩ := Finset.card_eq_one.mp hcard
  have hm : zeroMult ρ = 1 := by simpa [rightOccurrencesAt, he] using h
  have hρ : ρ ∈ rightRootsAt T τ := he.symm ▸ Finset.mem_singleton_self ρ
  obtain ⟨hcut, ht, hr⟩ := Finset.mem_filter.mp hρ
  exact ⟨ρ, he, hm, reflect_mem hcut, (reflect_im ρ).trans ht, by rw [reflect_re]; linarith,
    (zetaSeam.mult_reflect ρ (mem_cutoff.mp hcut).1).trans hm⟩

end RiemannResearch.Analysis.ActualZeroCollisionCertificate
