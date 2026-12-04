/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeContourCells
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector

/-!
# Fixed-width detection of a horizontal mark at the prime two

Subtract the phase sum decoded from the zero-frequency counting prefix before
demodulating. The positive weight of each atom is then its horizontal cosh
charge. A mesh of physical width one captures at least 93.99 percent of the
entire unnormalized charge at frequency log 2, uniformly in height and count.
-/

noncomputable section
open Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeTwoHorizontalCells

open ActualZeroOrdinate ActualZeroCoshMass PrimeContourCells PrimeCountingWindow
open LowFrequencyMellinPrimeDetector ZeroOrdinate

/-- A fixed-frequency contour with the ordinary phases from its counting data removed. -/
def defectPrefix (A t u : ℝ) : ℂ := markedPrimePrefix A t u - decodedPhaseSum A t u

theorem defectPrefix_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t u : ℝ) :
    defectPrefix A t u = coshCorrection t u := by
  rw [defectPrefix, markedPrimePrefix_eq_landauSum hA hb, decodedPhaseSum_eq hA hb,
    exact_signed_correction]
  abel

theorem defectIncrement_eq_sum {A a b : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hab : a ≤ b) (u : ℝ) :
    defectPrefix A b u - defectPrefix A a u =
      ∑ ρ ∈ cutoff b \ cutoff a, (singleCharge u ρ : ℂ) * phase u ρ.im := by
  classical
  simp only [defectPrefix_eq hA hb, coshCorrection, sum]
  have hterm (ρ : ℂ) : (zeroMult ρ : ℂ) *
      (phase u ρ.im * ((Real.cosh (u * (ρ.re - 1 / 2)) : ℂ) - 1)) =
        (singleCharge u ρ : ℂ) * phase u ρ.im := by
    unfold singleCharge coshDefect
    push_cast
    ring
  simp_rw [hterm]
  exact (eq_sub_of_add_eq (Finset.sum_sdiff (f := fun ρ =>
    (singleCharge u ρ : ℂ) * phase u ρ.im) (cutoff_subset_of_le hab))).symm

theorem sum_cell_charges {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    ∑ ρ ∈ cutoff b \ cutoff a, singleCharge u ρ = coshMass b u - coshMass a u :=
  eq_sub_of_add_eq (Finset.sum_sdiff (f := singleCharge u) (cutoff_subset_of_le hab))

/-- Recover the real horizontal signal on one cell in its midpoint phase frame. -/
def defectCell (A a b u : ℝ) : ℝ :=
  (phase u (-((a + b) / 2)) * (defectPrefix A b u - defectPrefix A a u)).re

theorem defectCell_eq {A a b : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hab : a ≤ b) (u : ℝ) :
    defectCell A a b u =
      ∑ ρ ∈ cutoff b \ cutoff a, singleCharge u ρ * Real.cos (u * (ρ.im - (a + b) / 2)) := by
  rw [defectCell, defectIncrement_eq_sum hA hb hab, project_weighted_sum]

/-- The projection error scales with the actual horizontal defect in the cell. -/
theorem defectCell_bounds {A a b h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hab : a ≤ b) (hw : b - a ≤ 2 * h) (u : ℝ) :
    (1 - u ^ 2 * h ^ 2 / 2) * (coshMass b u - coshMass a u) ≤ defectCell A a b u ∧
      defectCell A a b u ≤ coshMass b u - coshMass a u := by
  classical
  rw [← sum_cell_charges hab, defectCell_eq hA hb hab, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro ρ hρ
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hz, hp, ht⟩ := mem_cutoff.mp hm
    have hlo : a < ρ.im := lt_of_not_ge fun hs => hn (mem_cutoff.mpr ⟨hz, hp, hs⟩)
    have hd : |ρ.im - (a + b) / 2| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hs
    have hm' := mul_le_mul_of_nonneg_left hs (sq_nonneg u)
    have hc : 1 - (u * (ρ.im - (a + b) / 2)) ^ 2 / 2 ≤
        Real.cos (u * (ρ.im - (a + b) / 2)) := Real.one_sub_sq_div_two_le_cos
    rw [mul_comm (1 - _)]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hm', hc]) (singleCharge_nonneg _ _)
  · apply Finset.sum_le_sum
    intro ρ _
    simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one _) (singleCharge_nonneg u ρ)

/-- Within the first cosine arch the exact geometric loss factor is cos(|u|h). -/
theorem defectCell_cos_lower {A a b h u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hab : a ≤ b) (hw : b-a ≤ 2*h) (hπ : |u| * h ≤ Real.pi) :
    Real.cos (|u| * h) * (coshMass b u - coshMass a u) ≤ defectCell A a b u := by
  classical
  rw [← sum_cell_charges hab,defectCell_eq hA hb hab,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ hρ
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hρ
  obtain ⟨hz,hpos,hmax⟩ := mem_cutoff.mp hm
  have hmin : a < ρ.im := lt_of_not_ge fun hle => hn (mem_cutoff.mpr ⟨hz,hpos,hle⟩)
  have hdist : |ρ.im-(a+b)/2| ≤ h := abs_le.mpr ⟨by linarith,by linarith⟩
  have harg : |u*(ρ.im-(a+b)/2)| ≤ |u| * h := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hdist (abs_nonneg _)
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ harg
  rw [Real.cos_abs] at hcos
  rw [mul_comm (Real.cos (|u| * h))]
  exact mul_le_mul_of_nonneg_left hcos (singleCharge_nonneg _ _)

/-- The same physical grid can be kept for all terminal heights. -/
def unitScore (A u : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, defectCell A (A + j) (A + (j + 1 : ℕ)) u

theorem unitScore_bounds {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (u : ℝ) (n : ℕ) :
    (1 - u ^ 2 / 8) * coshMass (A + n) u ≤ unitScore A u n ∧
      unitScore A u n ≤ coshMass (A + n) u := by
  have hc : ∀ j : ℕ, (1 - u ^ 2 / 8) * (coshMass (A + (j + 1 : ℕ)) u -
      coshMass (A + j) u) ≤ defectCell A (A + j) (A + (j + 1 : ℕ)) u ∧
      defectCell A (A + j) (A + (j + 1 : ℕ)) u ≤
        coshMass (A + (j + 1 : ℕ)) u - coshMass (A + j) u := by
    intro j
    have hj : A + (j : ℝ) ≤ A + (j + 1 : ℕ) := by push_cast; linarith
    have hw : A + (j + 1 : ℕ) - (A + j) ≤ 2 * (1 / 2 : ℝ) := by push_cast; linarith
    convert defectCell_bounds hA hb hj hw u using 2 <;> ring
  have hsum := Finset.sum_range_sub (fun j : ℕ => coshMass (A + j) u) n
  have hzero : coshMass A u = 0 := by simp [coshMass, realSum, hb]
  simp only [Nat.cast_zero, add_zero, hzero, sub_zero] at hsum
  constructor
  · rw [← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (hc j).1
  · rw [← hsum]
    exact Finset.sum_le_sum fun j _ => (hc j).2

/-- At the prime two a unit grid retains at least 93.99 percent of the
total unnormalized charge, independently of count and terminal height. -/
theorem primeTwo_unit_bounds {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (n : ℕ) :
    (9399 / 10000 : ℝ) * coshMass (A + n) (Real.log 2) ≤ unitScore A (Real.log 2) n ∧
      unitScore A (Real.log 2) n ≤ coshMass (A + n) (Real.log 2) := by
  have hu : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ 693148 / 1000000 := by linarith only [Real.log_two_lt_d9]
  have hs := pow_le_pow_left₀ hu.le hl 2
  have hx : (9399 / 10000 : ℝ) ≤ 1 - Real.log 2 ^ 2 / 8 := by nlinarith only [hs]
  obtain ⟨lo,hi⟩ := unitScore_bounds hA hb (Real.log 2) n
  exact ⟨(mul_le_mul_of_nonneg_right hx (coshMass_nonneg _ _)).trans lo, hi⟩

/-- The cofinal arithmetic input can be tested at a single prime on fixed unit cells. -/
theorem cofinal_primeTwo_unitScore_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    (∀ ε : ℝ, 0 < ε → ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ unitScore A (Real.log 2) n < ε) ↔
      RiemannHypothesis := by
  have hall : (∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  rw [← hall]
  constructor
  · intro h H ρ hρ
    by_contra hne
    have hu : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : 1 < (2 : ℝ))).ne'
    have hcharge : 0 < singleCharge (Real.log 2) ρ :=
      mul_pos (Nat.cast_pos.mpr (multiplicity_pos hρ)) (coshDefect_pos hu hne)
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (H - A)
    have hfloor : 0 < (9399 / 10000 : ℝ) * singleCharge (Real.log 2) ρ := by positivity
    obtain ⟨n,hn,hh⟩ := h _ hfloor n₀
    have hn' : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmem := cutoff_subset_of_le (by linarith : H ≤ A + n) hρ
    have one := singleCharge_le_mass (Real.log 2) hmem
    have scale := mul_le_mul_of_nonneg_left one (by norm_num : 0 ≤ (9399 / 10000 : ℝ))
    exact (not_lt_of_ge (scale.trans (primeTwo_unit_bounds hA hb n).1)) hh
  · intro h ε hε n₀
    use n₀, le_rfl
    have hz := (coshMass_eq_zero_iff (A + n₀) (Real.log_pos (by norm_num : 1 < (2 : ℝ))).ne').2
      (h (A + n₀))
    exact lt_of_le_of_lt ((primeTwo_unit_bounds hA hb n₀).2.trans hz.le) hε

/--
info: 'RiemannResearch.Analysis.PrimeTwoHorizontalCells.cofinal_primeTwo_unitScore_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_primeTwo_unitScore_iff_RH

end RiemannResearch.Analysis.PrimeTwoHorizontalCells
