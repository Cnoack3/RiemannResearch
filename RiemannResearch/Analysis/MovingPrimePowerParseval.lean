/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConsecutivePrimePowerParseval
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.OrdinateLagPhase
import RiemannResearch.Analysis.ProductFrequencyDispersion
import Mathlib.Tactic

/-! # Moving prime-power polynomials on chronological zero occurrences

The valid-start average uses the actual sorted list with analytic multiplicity.
The second-slot first absolute moment controls the error from coalescing slots.
The full diagonal uses signed grouped coefficients, including its constant mode.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators ComplexConjugate Topology
namespace RiemannResearch.Analysis.ConsecutivePrimePowerParseval
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactCharacter RiemannResearch.Fourier

variable (p : Nat.Primes) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ)

def coefficientMass : ℝ := ∑ ab ∈ S, ‖c ab‖
def secondSlotMoment : ℝ := ∑ ab ∈ S, (ab.2 : ℝ) * ‖c ab‖

/-- Actual lag energy, divided by the number of valid starts. -/
def lagEnergy (T : ℝ) (ell : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (Ncount 0 T - ell),
    ‖pairPolynomial p S c (phasePoint (cutoffOrdinate T j),
      phasePoint (cutoffOrdinate T (j + ell)))‖ ^ 2) / ((Ncount 0 T - ell : ℕ) : ℝ)

theorem lagEnergy_one (T : ℝ) : lagEnergy p S c T 1 = consecutiveEnergy p S c T := rfl

private theorem natPhase (b : ℕ) (t : ℝ) :
    (((phasePoint t p) ^ b : Circle) : ℂ) =
      ZeroOrdinate.phase ((b : ℝ) * Real.log (p : ℕ)) t := by
  simpa [character, coordinatePower, wordFrequency] using
    character_phasePoint [(p, (b : ℤ))] t

private theorem polynomial_bound (s t : ℝ) :
    ‖pairPolynomial p S c (phasePoint s, phasePoint t)‖ ≤ coefficientMass S c := by
  unfold pairPolynomial coefficientMass
  apply (_root_.norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro ab _
  change ‖c ab * (((phasePoint s p ^ ab.1 : Circle) : ℂ) *
    conj ((phasePoint t p ^ ab.2 : Circle) : ℂ))‖ ≤ ‖c ab‖
  rw [norm_mul, norm_mul, Complex.norm_conj, Circle.norm_coe, Circle.norm_coe, one_mul, mul_one]

private theorem polynomial_shift (s t : ℝ) (hst : s ≤ t) :
    ‖pairPolynomial p S c (phasePoint s, phasePoint t) -
      pairPolynomial p S c (phasePoint s, phasePoint s)‖ ≤
        secondSlotMoment S c * Real.log (p : ℕ) * (t - s) := by
  have hp : 0 ≤ Real.log (p : ℕ) := Real.log_nonneg (by exact_mod_cast p.property.one_le)
  simp only [pairPolynomial, ContinuousMap.coe_mk, natPhase, ← Finset.sum_sub_distrib]
  unfold secondSlotMoment
  rw [Finset.sum_mul, Finset.sum_mul]
  apply (_root_.norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro ab _
  rw [← mul_sub, ← mul_sub, ← map_sub, norm_mul, norm_mul, ZeroOrdinate.phase_norm,
    one_mul, Complex.norm_conj]
  have h := OrdinateLagPhase.phase_norm_sub_le ((ab.2 : ℝ) * Real.log (p : ℕ)) t s
  have hs : ‖ZeroOrdinate.phase ((ab.2 : ℝ) * Real.log (p : ℕ)) t -
      ZeroOrdinate.phase ((ab.2 : ℝ) * Real.log (p : ℕ)) s‖ ≤
      (ab.2 : ℝ) * Real.log (p : ℕ) * (t-s) := by
    simpa only [OrdinateLagPhase.phase, ZeroOrdinate.phase, mul_comm Complex.I,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp), abs_of_nonneg (sub_nonneg.mpr hst)] using h
  exact (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans_eq (by ring)

/-- Diagonal mean over a prefix of the same sorted occurrence list. -/
def diagonalPrefix (T : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n,
    ‖pairPolynomial p S c (phasePoint (cutoffOrdinate T j), phasePoint (cutoffOrdinate T j))‖ ^ 2) /
      (n : ℝ)

theorem lagEnergy_sub_prefix_le_min {T : ℝ} {ell : ℕ} (h : ell < Ncount 0 T) :
    |lagEnergy p S c T ell - diagonalPrefix p S c T (Ncount 0 T - ell)| ≤
      2 * coefficientMass S c * secondSlotMoment S c * Real.log (p : ℕ) *
        ((min ell (Ncount 0 T - ell) : ℕ) : ℝ) * T / ((Ncount 0 T - ell : ℕ) : ℝ) := by
  let J := Ncount 0 T - ell
  let g := cutoffOrdinate T
  let P := fun j k => pairPolynomial p S c (phasePoint (g j), phasePoint (g k))
  let C := 2 * coefficientMass S c * secondSlotMoment S c * Real.log (p : ℕ)
  have hM : 0 ≤ coefficientMass S c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ secondSlotMoment S c := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hp : 0 ≤ Real.log (p : ℕ) := Real.log_nonneg (by exact_mod_cast p.property.one_le)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hspan := OrdinateLagPhase.lag_gap_sum_le g (cutoffOrdinate_monotone T) J ell
  have hspan' : (∑ j ∈ Finset.range J, (g (j + ell) - g j)) ≤ (ell : ℝ) * T :=
    hspan.trans (mul_le_mul_of_nonneg_left (by
      have hzero := (cutoffOrdinate_bounds (Nat.zero_lt_of_lt h)).1
      linarith only [cutoffOrdinate_le T (J + ell), hzero]) (Nat.cast_nonneg _))
  have hsumJ : (∑ j ∈ Finset.range J, (g (j+ell) - g j)) ≤ (J : ℝ) * T := by
    have hzero : 0 ≤ g 0 := (cutoffOrdinate_bounds (Nat.zero_lt_of_lt h)).1.le
    calc
      _ ≤ ∑ _j ∈ Finset.range J, T := Finset.sum_le_sum fun j _ => by
        have hj : 0 ≤ g j := hzero.trans (cutoffOrdinate_monotone T (Nat.zero_le j))
        linarith only [hj, cutoffOrdinate_le T (j+ell)]
      _ = _ := by simp
  have hmin : (∑ j ∈ Finset.range J, (g (j+ell) - g j)) ≤ ((min ell J : ℕ) : ℝ) * T := by
    rcases le_total ell J with hle | hle
    · simpa only [min_eq_left hle] using hspan'
    · simpa only [min_eq_right hle] using hsumJ
  have hrow (j : ℕ) : |‖P j (j+ell)‖^2 - ‖P j j‖^2| ≤ C * (g (j+ell) - g j) := by
    have hh : g j ≤ g (j+ell) := cutoffOrdinate_monotone T (Nat.le_add_right ..)
    have hsub := (abs_norm_sub_norm_le (P j (j+ell)) (P j j)).trans
      (polynomial_shift p S c (g j) (g (j+ell)) hh)
    have hadd : ‖P j (j+ell)‖ + ‖P j j‖ ≤ 2 * coefficientMass S c := by
      linarith only [polynomial_bound p S c (g j) (g (j+ell)), polynomial_bound p S c (g j) (g j)]
    rw [show ‖P j (j+ell)‖^2 - ‖P j j‖^2 = (‖P j (j+ell)‖ - ‖P j j‖) *
      (‖P j (j+ell)‖ + ‖P j j‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul hsub hadd (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (mul_nonneg hB hp) (sub_nonneg.mpr hh))).trans_eq (by dsimp [C]; ring)
  change |(∑ j ∈ Finset.range J, ‖P j (j+ell)‖^2) / (J : ℝ) -
    (∑ j ∈ Finset.range J, ‖P j j‖^2) / (J : ℝ)| ≤ C * ((min ell J : ℕ) : ℝ) * T / (J : ℝ)
  rw [mul_assoc C, ← sub_div, abs_div,
    show |(J : ℝ)| = (J : ℝ) from abs_of_nonneg (Nat.cast_nonneg J), ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hrow j).trans
    ((Finset.mul_sum ..).symm.le.trans (mul_le_mul_of_nonneg_left hmin hC)))

theorem lagEnergy_sub_prefix_le {T : ℝ} {ell : ℕ} (h : ell < Ncount 0 T) :
    |lagEnergy p S c T ell - diagonalPrefix p S c T (Ncount 0 T - ell)| ≤
      2 * coefficientMass S c * secondSlotMoment S c * Real.log (p : ℕ) *
        ((ell : ℝ) * T) / ((Ncount 0 T - ell : ℕ) : ℝ) := by
  have ht := (cutoffOrdinate_bounds (Nat.zero_lt_of_lt h)).1.trans_le (cutoffOrdinate_le T 0)
  have hM : 0 ≤ coefficientMass S c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ secondSlotMoment S c := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hp : 0 ≤ Real.log (p : ℕ) := Real.log_nonneg (by exact_mod_cast p.property.one_le)
  apply (lagEnergy_sub_prefix_le_min p S c h).trans
  rw [← mul_assoc _ (ell : ℝ) T]
  gcongr
  exact_mod_cast min_le_left ell (Ncount 0 T - ell)

/-- A bounded nonnegative observable costs at most its range times the
discarded fraction. This includes the case of zero discarded entries. -/
private theorem prefix_mean_error (f : ℕ → ℝ) (J R : ℕ) (hJ : 0 < J) (U : ℝ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ U) :
    |(∑ j ∈ Finset.range J, f j) / (J : ℝ) -
      (∑ j ∈ Finset.range (J+R), f j) / ((J+R : ℕ) : ℝ)| ≤
        U * (R : ℝ) / ((J+R : ℕ) : ℝ) := by
  let A := (∑ j ∈ Finset.range J, f j) / (J : ℝ)
  let V := ∑ j ∈ Finset.range R, f (J+j)
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have ha : 0 ≤ A := div_nonneg (Finset.sum_nonneg fun _ _ => (hf _).1) hj.le
  have hau : A ≤ U := (div_le_iff₀ hj).2 (by
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range J) (g := fun _ => U)
      (fun j _ => (hf j).2))
  have hv : 0 ≤ V := Finset.sum_nonneg fun _ _ => (hf _).1
  have hvu : V ≤ R * U := by
    simpa [V] using Finset.sum_le_sum (s := Finset.range R) (g := fun _ => U)
      (fun j _ => (hf (J+j)).2)
  have hs : A * (J : ℝ) = ∑ j ∈ Finset.range J, f j := div_mul_cancel₀ _ hj.ne'
  have hn : 0 < (J : ℝ) + R := by positivity
  rw [Finset.sum_range_add, Nat.cast_add]
  change |A - ((∑ j ∈ Finset.range J, f j) + V) / ((J : ℝ) + R)| ≤ _
  have he : A - (A * J + V) / ((J : ℝ) + R) = (A * R - V) / ((J : ℝ) + R) := by
    field_simp [hn.ne']
    ring
  rw [← hs, he, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [abs_le]
  constructor
  · nlinarith only [mul_nonneg ha (Nat.cast_nonneg R), hvu]
  · nlinarith only [mul_le_mul_of_nonneg_right hau (Nat.cast_nonneg R), hv]

theorem diagonalPrefix_sub_full_le {T : ℝ} {ell : ℕ} (h : ell < Ncount 0 T) :
    |diagonalPrefix p S c T (Ncount 0 T - ell) - diagonalPrefix p S c T (Ncount 0 T)| ≤
        coefficientMass S c ^ 2 * ell / (Ncount 0 T : ℝ) := by
  let f := fun j => ‖pairPolynomial p S c (phasePoint (cutoffOrdinate T j),
    phasePoint (cutoffOrdinate T j))‖ ^ 2
  have hf (j) : 0 ≤ f j ∧ f j ≤ coefficientMass S c ^ 2 := ⟨sq_nonneg _,
    pow_le_pow_left₀ (norm_nonneg _) (polynomial_bound p S c _ _) 2⟩
  simpa only [diagonalPrefix, f, Nat.sub_add_cancel h.le] using
    prefix_mean_error f (Ncount 0 T - ell) ell (Nat.sub_pos_of_lt h) _ hf

/-- Signed empirical character of the difference of two grouped exponents. -/
def primeCharacterMean (T : ℝ) (k : ℤ) : ℂ :=
  ordinateSum T ((k : ℝ) * Real.log (p : ℕ)) / (Ncount 0 T : ℂ)

private theorem phase_product (t : ℝ) (d e : ℤ) :
    ZeroOrdinate.phase ((d : ℝ) * Real.log (p : ℕ)) t *
      conj (ZeroOrdinate.phase ((e : ℝ) * Real.log (p : ℕ)) t) =
      ZeroOrdinate.phase (((d-e : ℤ) : ℝ) * Real.log (p : ℕ)) t := by
  rw [show conj (ZeroOrdinate.phase ((e : ℝ) * Real.log (p : ℕ)) t) =
    ZeroOrdinate.phase (-((e : ℝ) * Real.log (p : ℕ))) t from (ZeroOrdinate.phase_neg ..).symm,
    ← ZeroOrdinate.phase_add]
  congr 1
  push_cast
  ring

/-- Exact Gram expansion on the full list with all zero copies. -/
theorem diagonalPrefix_eq_grouped_characters (T : ℝ) :
    let D := S.image exponentDifference
    let A := finiteFiberCoefficient S exponentDifference c
    (diagonalPrefix p S c T (Ncount 0 T) : ℂ) =
      ∑ d ∈ D, ∑ e ∈ D, (A d * conj (A e)) * primeCharacterMean p T (d-e) := by
  intro D A
  let z := fun d : ℤ => fun t => ZeroOrdinate.phase ((d : ℝ) * Real.log (p : ℕ)) t
  have hg (t : ℝ) :
      pairPolynomial p S c (phasePoint t, phasePoint t) = ∑ d ∈ D, A d * z d t := by
    rw [pairPolynomial_diagonal]
    simp only [pairWord_diagonal, List.append_nil, character_phasePoint, wordFrequency, add_zero]
    <;> rfl
  have hrow (t : ℝ) : ((‖pairPolynomial p S c (phasePoint t, phasePoint t)‖^2 : ℝ) : ℂ) =
      ∑ d ∈ D, ∑ e ∈ D, (A d * conj (A e)) * z (d-e) t := by
    rw [hg, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    rw [show z (d-e) t = z d t * conj (z e t) from (phase_product p t d e).symm]
    ring
  simp only [diagonalPrefix, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum, hrow]
  unfold primeCharacterMean
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.range (Ncount 0 T)) (t := D)]
  simp only [Finset.sum_div, ← Finset.mul_sum, mul_div_assoc, z, cutoffOrdinate_phase_sum]

/-- Full empirical grouped energy with zero character removed. -/
def groupedOffDiagonal (T : ℝ) : ℂ :=
  let D := S.image exponentDifference
  let A := finiteFiberCoefficient S exponentDifference c
  ∑ d ∈ D, ∑ e ∈ D.erase d, (A d * conj (A e)) * primeCharacterMean p T (d-e)

def groupedHaarEnergy : ℝ :=
  ∑ d ∈ S.image exponentDifference, ‖finiteFiberCoefficient S exponentDifference c d‖ ^ 2

theorem diagonalPrefix_eq_haar_add_offDiagonal {T : ℝ} (h : 0 < Ncount 0 T) :
    (diagonalPrefix p S c T (Ncount 0 T) : ℂ) =
      (groupedHaarEnergy S c : ℂ) + groupedOffDiagonal p S c T := by
  rw [diagonalPrefix_eq_grouped_characters]
  let D := S.image exponentDifference
  let A := finiteFiberCoefficient S exponentDifference c
  have hc : primeCharacterMean p T 0 = 1 := by
    have hn : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    simp [primeCharacterMean, hn]
  change (∑ d ∈ D, ∑ e ∈ D, _) = ((∑ d ∈ D, ‖A d‖ ^ 2 : ℝ) : ℂ) + ∑ d ∈ D, ∑ e ∈ D.erase d, _
  rw [Complex.ofReal_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.add_sum_erase D (fun e => A d * conj (A e) * primeCharacterMean p T (d-e)) hd,
    sub_self, hc, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Quantitative Parseval around the exact signed empirical correction. -/
theorem moving_primePower_parseval_error {T : ℝ} {ell : ℕ} (h : ell < Ncount 0 T) :
    |lagEnergy p S c T ell - groupedHaarEnergy S c - (groupedOffDiagonal p S c T).re| ≤
      2 * coefficientMass S c * secondSlotMoment S c * Real.log (p : ℕ) *
        ((ell : ℝ) * T) / ((Ncount 0 T - ell : ℕ) : ℝ) +
          coefficientMass S c ^ 2 * ell / (Ncount 0 T : ℝ) := by
  have hd := congrArg Complex.re
    (diagonalPrefix_eq_haar_add_offDiagonal p S c (Nat.zero_lt_of_lt h))
  simp only [Complex.ofReal_re, Complex.add_re] at hd
  rw [sub_sub, ← hd]
  exact (abs_sub_le (lagEnergy p S c T ell) (diagonalPrefix p S c T (Ncount 0 T - ell))
    (diagonalPrefix p S c T (Ncount 0 T))).trans
    (add_le_add (lagEnergy_sub_prefix_le p S c h) (diagonalPrefix_sub_full_le p S c h))

/--
info: 'RiemannResearch.Analysis.ConsecutivePrimePowerParseval.moving_primePower_parseval_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_primePower_parseval_error

end RiemannResearch.Analysis.ConsecutivePrimePowerParseval
