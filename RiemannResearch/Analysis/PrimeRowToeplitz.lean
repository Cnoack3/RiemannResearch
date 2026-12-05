import RiemannResearch.Analysis.FiniteReflectedToeplitz
import RiemannResearch.Analysis.ReflectedPrimeRowContour

/-!
# Finite positivity in a single prime row

Fix a positive-height zero prefix through H and one row with m central
primes. Query the same complete signed Landau contour as in
ReflectedPrimeRowContour at harmonic frequencies k log p and average
its real part over the row. Harmonic 1 recovers the original contour.
Harmonic 0 counts the prefix with multiplicity. The real harmonics are
even, so the Toeplitz matrix of size K = 4m N(H) uses only harmonics
0 through K−1. The matrix is empty when the prefix is empty.

Exact positivity of its quadratic form is equivalent to criticality of
the prefix. In particular the single prime 3 suffices with size 4N(H).
The polynomial witnessing failure of positivity evaluates the horizontal
logarithmic displacement at the signed exponential nodes. Its quadratic
form is minus the horizontal energy of the prefix times the mean squared
log prime. Its coefficients can be large. There is no quantitative
spectral gap or finite numerical accuracy criterion here. The contour
retains all its sides and its inclusive endpoint. Proving positivity
from the arithmetic side through unbounded heights remains open.
-/

noncomputable section
open Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ZeroOrdinate ActualZeroOrdinate PrimeCountingWindow ActualInfinitePrimeTorus
open FiniteReflectedToeplitz

/-- Real part of a finite average of complete marked contours at a
common harmonic of the listed logarithmic scales. -/
def sampledHarmonicContour (H : ℝ) (m : ℕ) (L : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑ r ∈ Finset.range m, (markedPrimePrefix 1 H (x * L r)).re) / (m : ℝ)

def sampledContourToeplitz (H : ℝ) (m : ℕ) (L : ℕ → ℝ) (j k : ℕ) : ℝ :=
  sampledHarmonicContour H m L (gap j k)

private theorem marked_re (H u : ℝ) :
    (markedPrimePrefix 1 H u).re =
      realSum H (fun ρ => Real.cosh ((ρ.re - 1/2)*u) * Real.cos (ρ.im*u)) := by
  rw [markedPrimePrefix_eq_landauSum (by norm_num : (0:ℝ)<1)
    ActualZeroReciprocalConstant.cutoff_one_empty,landauSum_eq_cosh,ActualZeroOrdinate.sum,Complex.re_sum]
  unfold realSum
  apply Finset.sum_congr rfl
  intro ρ _
  simp [phase,Complex.mul_re,Complex.exp_re,mul_comm,-Complex.ofReal_cosh]

theorem sampledHarmonicContour_zero (H : ℝ) {m : ℕ} (hm : 0 < m) (L : ℕ → ℝ) :
    sampledHarmonicContour H m L 0 = (Ncount 0 H : ℝ) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold sampledHarmonicContour
  simp only [zero_mul,marked_re,mul_zero,Real.cosh_zero,Real.cos_zero,mul_one,realSum_one,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

theorem sampledHarmonicContour_neg (H : ℝ) (m : ℕ) (L : ℕ → ℝ) (x : ℝ) :
    sampledHarmonicContour H m L (-x) = sampledHarmonicContour H m L x := by
  unfold sampledHarmonicContour
  simp only [marked_re,neg_mul,mul_neg,Real.cos_neg,Real.cosh_neg]

private def labels (H : ℝ) (m : ℕ) : Finset (ℕ × ℂ) :=
  Finset.range m ×ˢ ActualZeroOrdinate.cutoff H

private def labelWeight (m : ℕ) (i : ℕ × ℂ) : ℝ := (zeroMult i.2 : ℝ) / (m:ℝ)

private def labelHorizontal (L : ℕ → ℝ) (i : ℕ × ℂ) : ℝ := (i.2.re - 1/2) * L i.1

private def labelAngular (L : ℕ → ℝ) (i : ℕ × ℂ) : ℝ := i.2.im * L i.1

private theorem labels_bound (H : ℝ) (m : ℕ) : 4 * (labels H m).card ≤ 4 * m * Ncount 0 H := by
  have h : (ActualZeroOrdinate.cutoff H).card ≤ Ncount 0 H := by
    rw [ActualZeroOrdinate.count_eq_sum]
    calc
      _ = ∑ _ρ ∈ ActualZeroOrdinate.cutoff H, (1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun ρ hρ => ActualZeroOrdinate.multiplicity_pos hρ)
  rw [labels,Finset.card_product,Finset.card_range,← mul_assoc]
  exact Nat.mul_le_mul_left _ h

private theorem sampled_eq_matrix (H : ℝ) (m : ℕ) (L : ℕ → ℝ) :
    sampledContourToeplitz H m L =
      matrix (labels H m) (labelWeight m) (labelHorizontal L) (labelAngular L) := by
  funext j k
  unfold sampledContourToeplitz sampledHarmonicContour matrix labels
  simp only [marked_re,realSum,Finset.sum_div,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro ρ _
  change ((zeroMult ρ:ℝ) * (Real.cosh ((ρ.re-1/2) * (gap j k * L r)) *
      Real.cos (ρ.im * (gap j k * L r)))) / (m:ℝ) =
    ((zeroMult ρ:ℝ) / (m:ℝ)) * (Real.cosh (((ρ.re-1/2)*L r)*gap j k) *
      Real.cos ((ρ.im*L r)*gap j k))
  rw [mul_comm (gap j k) (L r),← mul_assoc (ρ.re-1/2),← mul_assoc ρ.im]
  ring

/-- The finite quadratic form attains exactly minus the product of
the mean squared scale and the horizontal energy, with coefficients
depending on the locations of the zeros. -/
theorem sampledContourToeplitz_energy_witness (H : ℝ) (m : ℕ) (L : ℕ → ℝ) :
    ∃ c : ℕ → ℂ, quadratic (4*m*Ncount 0 H) c (sampledContourToeplitz H m L) =
      -(((∑ r ∈ Finset.range m, (L r)^2)/(m:ℝ)) * ActualZeroOrdinate.horizontalEnergy H) := by
  obtain ⟨c,hc⟩ := quadratic_witness (labels H m) (labelWeight m) (labelHorizontal L)
    (labelAngular L) (labels_bound H m)
  refine ⟨c,?_⟩
  rw [sampled_eq_matrix,hc]
  apply congrArg Neg.neg
  unfold labels labelWeight labelHorizontal ActualZeroOrdinate.horizontalEnergy realSum
  rw [Finset.sum_product,Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  change (zeroMult ρ:ℝ) / (m:ℝ) * ((ρ.re-1/2)*L r)^2 =
    (L r)^2 / (m:ℝ) * ((zeroMult ρ:ℝ) * (ρ.re-1/2)^2)
  ring

/-- Any one nonzero scale among those averaged suffices. The other
scales can be arbitrary, including repeated or zero entries. -/
theorem sampledContourToeplitz_positive_iff_critical (H : ℝ) {m : ℕ} (L : ℕ → ℝ)
    {r : ℕ} (hr : r < m) (hL : L r ≠ 0) :
    Positive (4*m*Ncount 0 H) (sampledContourToeplitz H m L) ↔
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 := by
  have hm : (0:ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hr)
  have hw : ∀ i ∈ labels H m, 0 < labelWeight m i := by
    intro i hi
    have hi' : i.2 ∈ ActualZeroOrdinate.cutoff H := (Finset.mem_product.mp hi).2
    exact div_pos (by exact_mod_cast ActualZeroOrdinate.multiplicity_pos hi') hm
  rw [sampled_eq_matrix,positive_iff_horizontal_zero _ _ _ _ hw (labels_bound H m)]
  constructor
  · intro h ρ hρ
    have hi : (r,ρ) ∈ labels H m := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr,hρ⟩
    have he : (ρ.re-1/2) * L r = 0 := h (r,ρ) hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hL)
  · intro h i hi
    unfold labelHorizontal
    rw [h _ (Finset.mem_product.mp hi).2,sub_self,zero_mul]

/-- The m = n³ logarithms in the central segment of row j. -/
def centralPrimeLogs (n : ℕ) (j : Fin n) (r : ℕ) : ℝ := logCell (n^3) j (n^3+r)

def primeRowHarmonicContour (H : ℝ) (n : ℕ) (j : Fin n) : ℝ → ℝ :=
  sampledHarmonicContour H (n^3) (centralPrimeLogs n j)

theorem primeRowHarmonicContour_one (H : ℝ) (n : ℕ) (j : Fin n) :
    primeRowHarmonicContour H n j 1 = reflectedPrimeRowContour 1 H n j := by
  simp only [primeRowHarmonicContour,sampledHarmonicContour,one_mul,centralPrimeLogs,reflectedPrimeRowContour]

/-- Toeplitz matrix of harmonics of one fixed row's central contour. -/
def primeRowToeplitz (H : ℝ) (n : ℕ) (j : Fin n) (a b : ℕ) : ℝ :=
  primeRowHarmonicContour H n j (gap a b)

theorem primeRowToeplitz_positive_iff_critical (H : ℝ) (n : ℕ) (j : Fin n) :
    Positive (4*(n^3)*Ncount 0 H) (primeRowToeplitz H n j) ↔
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hl : 0 < centralPrimeLogs n j 0 := by
    unfold centralPrimeLogs logCell
    apply Real.log_pos
    exact_mod_cast (orderedPrime _).property.one_lt
  exact sampledContourToeplitz_positive_iff_critical H (centralPrimeLogs n j)
    (show 0 < n^3 by positivity) hl.ne'

theorem primeRowToeplitz_positive_iff_RH (n : ℕ) (j : Fin n) :
    (∀ H : ℝ, Positive (4*(n^3)*Ncount 0 H) (primeRowToeplitz H n j)) ↔ RiemannHypothesis := by
  simp_rw [primeRowToeplitz_positive_iff_critical]
  exact MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH

/-- Explicit one-prime matrix at the harmonics of log 3. -/
def primeThreeToeplitz (H : ℝ) (j k : ℕ) : ℝ :=
  (markedPrimePrefix 1 H (gap j k * Real.log 3)).re

theorem primeThreeToeplitz_positive_iff_critical (H : ℝ) :
    Positive (4*Ncount 0 H) (primeThreeToeplitz H) ↔
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 := by
  have he : sampledContourToeplitz H 1 (fun _ => Real.log 3) = primeThreeToeplitz H := by
    funext j k
    simp [sampledContourToeplitz,sampledHarmonicContour,primeThreeToeplitz]
  have hp := sampledContourToeplitz_positive_iff_critical H (fun _ => Real.log 3)
    (show 0 < 1 by norm_num) (Real.log_pos (by norm_num : (1:ℝ) < 3)).ne'
  simpa only [he,mul_one] using hp

theorem primeThreeToeplitz_positive_iff_RH :
    (∀ H : ℝ, Positive (4*Ncount 0 H) (primeThreeToeplitz H)) ↔ RiemannHypothesis := by
  simp_rw [primeThreeToeplitz_positive_iff_critical]
  exact MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.sampledContourToeplitz_energy_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampledContourToeplitz_energy_witness
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.primeRowToeplitz_positive_iff_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeRowToeplitz_positive_iff_critical
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.primeRowToeplitz_positive_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeRowToeplitz_positive_iff_RH
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.primeThreeToeplitz_positive_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeThreeToeplitz_positive_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
