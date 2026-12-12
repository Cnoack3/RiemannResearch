/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SelbergWeightedRadical
import RiemannResearch.Analysis.SelbergRadicalDiagonal
import RiemannResearch.Analysis.ConreyBaluyotLambertNormalization
import RiemannResearch.Analysis.ConreyBaluyotMellinContour
import RiemannResearch.Analysis.ConreyBaluyotPositiveMellinWeight
import RiemannResearch.NumberTheory.DivisorIncidence
import Mathlib.Tactic.LinearCombination

/-!
# The first arithmetic main term of the sharp twisted moment

Use the positive Lambert series for Baluyot's Mellin weight (2017
dissertation, (1.2.7)), as proved in the parent modules. Cutting the
*product* index produces a signed multiples transform. Its exact
radical decomposition bounds the full gcd form. The difference from
cutting only the mollifier index is controlled here, uniformly in σ.
This is a bound on the extracted main term. No asymptotic for a
twisted zeta integral is assumed or proved in this module.
-/
noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot
open SelbergMollifier

def poleZeta (σ : ℝ) : ℝ := (riemannZeta ((2 * σ : ℝ) : ℂ)).re

def lambertMass (σ y : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(2 * σ)) * lambertFactor (n / y)

def mellinRealCoeff (σ y : ℝ) (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) * ((weight σ (y / n)).re / (weight σ y).re)

theorem mellinRealCoeff_eq {σ y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 0 < n) :
    (mellinRealCoeff σ y n : ℂ) = mollifierCoefficient σ y n := by
  have hw {x : ℝ} (hx : 0 < x) : ((weight σ x).re : ℂ) = weight σ x :=
    Complex.ext rfl (by simp [weight_im_eq_zero hx])
  unfold mellinRealCoeff mollifierCoefficient
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast,
    hw (div_pos hy (Nat.cast_pos.mpr hn)), hw hy]

private theorem lambert_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ lambertFactor t ∧ lambertFactor t ≤ 1 ∧
    lambertFactor t ≤ 2 * Real.exp (-(t / 2)) := by
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  unfold lambertFactor
  refine ⟨(div_pos ht he).le, (div_le_iff₀ he).mpr ?_, ?_⟩
  · linarith only [Real.add_one_le_exp t]
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ he (Real.exp_pos _)]
    have h := Real.add_one_le_exp (t / 2)
    have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (t / 2)).le
    rw [← Real.exp_add, show t / 2 + t / 2 = t by ring] at hh
    linarith only [hh, h, ht]

theorem poleZeta_pos {σ : ℝ} (hσ : 1 / 2 < σ) : 0 < poleZeta σ :=
  (one_div_pos.mpr (show 0 < 2 * σ - 1 by linarith)).trans_le
    (weightZeta_power_bounds hσ).1

theorem lambertMass_partial {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y) (M : ℕ) :
    let D := (weight σ y).re * poleZeta σ - ∑ n ∈ Finset.Icc 1 M, lambertMass σ y n
    0 ≤ D ∧ D ≤ 2 * Real.exp (-(((M : ℝ) + 1) / (2 * y))) * poleZeta σ := by
  let f := fun j : ℕ => ((j : ℝ) + 1) ^ (-(2 * σ))
  let g := fun j : ℕ => f j * lambertFactor (((j : ℝ) + 1) / y)
  let A := 2 * Real.exp (-(((M : ℝ) + 1) / (2 * y)))
  obtain ⟨hf,hg⟩ := weight_lambert_mass_hasSum hσ hy
  change HasSum f (poleZeta σ) at hf
  change HasSum g ((weight σ y).re * poleZeta σ) at hg
  have hsplit := hg.summable.sum_add_tsum_nat_add M
  rw [hg.tsum_eq] at hsplit
  have hp : (∑ n ∈ Finset.Icc 1 M, lambertMass σ y n) = ∑ n ∈ Finset.range M, g n := by
    rw [RiemannResearch.NumberTheory.DivisorIncidence.sum_Icc_one]
    simp [g,f,lambertMass]
  dsimp only
  rw [hp, ← hsplit, add_sub_cancel_left]
  have hb (j : ℕ) : 0 ≤ g (j + M) ∧ g (j + M) ≤ A * f j := by
    have hle : (j : ℝ) + 1 ≤ ((j + M : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hle' : (M : ℝ) + 1 ≤ ((j + M : ℕ) : ℝ) + 1 := by push_cast; linarith
    have ht : 0 < (((j + M : ℕ) : ℝ) + 1) / y := by positivity
    have hlf := lambert_bounds ht
    have hfj : f (j + M) ≤ f j :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith only [hσ])
    have hx : lambertFactor ((((j + M : ℕ) : ℝ) + 1) / y) ≤ A := by
      apply hlf.2.2.trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      rw [show ((((j + M : ℕ) : ℝ) + 1) / y) / 2 = (((j + M : ℕ) : ℝ) + 1) / (2 * y) by ring]
      exact neg_le_neg (div_le_div_of_nonneg_right hle' (by positivity))
    unfold g
    refine ⟨mul_nonneg (by unfold f; positivity) hlf.1, ?_⟩
    rw [mul_comm A]
    exact mul_le_mul hfj hx hlf.1 (by unfold f; positivity)
  refine ⟨tsum_nonneg fun j => (hb j).1, ?_⟩
  exact hasSum_le (fun j => (hb j).2)
    ((summable_nat_add_iff M).mpr hg.summable).hasSum (hf.mul_left A)

/-- The cutoff acts on the product d j in this finite comparison. -/
theorem lambertMass_multiples {σ y : ℝ} (hy : 0 < y) (N : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ Finset.Icc 1 N, if d ∣ n then lambertMass σ y n else 0) =
      (d : ℝ) ^ (-(2 * σ)) *
        ∑ j ∈ Finset.Icc 1 (N / d), lambertMass σ (y / d) j := by
  rw [← Finset.sum_filter, Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun j _ => j * d)
  · intro j hj
    obtain ⟨hj1,hjN⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hj1 hd, (Nat.le_div_iff_mul_le hd).mp hjN⟩,dvd_mul_left d j⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right hd h
  · intro n hn
    obtain ⟨h,hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp h
    refine ⟨n / d,Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hdiv) hd,
      Nat.div_le_div_right h₂⟩,Nat.div_mul_cancel hdiv⟩
  · intro j _
    have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    unfold lambertMass
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) hd'.le,
      show (j : ℝ) / (y / d) = (j : ℝ) * d / y by field_simp]
    ring

def poleCoeff (σ y : ℝ) (d : ℕ) : ℝ := mellinRealCoeff σ y d * (d : ℝ) ^ (-(2 * σ))

def clippedLambertCoeff (σ y : ℝ) (N d : ℕ) : ℝ :=
  signedMultiples N (lambertMass σ y) d / ((weight σ y).re * poleZeta σ)

theorem poleCoeff_bounds {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    (hw : 1 / 2 ≤ (weight σ y).re) (N : ℕ) {d : ℕ} (hd : 0 < d) :
    |poleCoeff σ y d| ≤ (d : ℝ) ^ (-(2 * σ)) ∧
    |clippedLambertCoeff σ y N d| ≤ (d : ℝ) ^ (-(2 * σ)) ∧
    |poleCoeff σ y d - clippedLambertCoeff σ y N d| ≤
      4 * Real.exp (-((N : ℝ) / (2 * y))) := by
  let z := poleZeta σ
  let w := (weight σ y).re
  let x := y / (d : ℝ)
  let S := ∑ j ∈ Finset.Icc 1 (N / d), lambertMass σ x j
  let D := (weight σ x).re * z
  let p := (d : ℝ) ^ (-(2 * σ))
  let m := (ArithmeticFunction.moebius d : ℝ)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := zero_lt_one.trans_le hd1
  have hx : 0 < x := div_pos hy hd0
  have hz : 0 < z := poleZeta_pos hσ
  have hw0 : 0 < w := weight_re_pos_of_pos hσ hy
  have hp : 0 ≤ p := Real.rpow_nonneg hd0.le _
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith only [hσ])
  have hm : |m| ≤ 1 := by
    unfold m
    rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> norm_num [h]
  have hS : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro n hn
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    exact mul_nonneg (Real.rpow_nonneg hn0.le _) (lambert_bounds (div_pos hn0 hx)).1
  have hD : D ≤ w * z := mul_le_mul_of_nonneg_right
    (weight_re_mono_scale hσ hx (div_le_self hy.le hd1)) hz.le
  have hpart := lambertMass_partial hσ hx (N / d)
  have hSD : S ≤ D := sub_nonneg.mp hpart.1
  have hpa : poleCoeff σ y d = m * p * D / (w * z) := by
    change m * ((weight σ x).re / w) * p = _
    unfold D
    field_simp
  have hpb : clippedLambertCoeff σ y N d = m * p * S / (w * z) := by
    unfold clippedLambertCoeff signedMultiples
    rw [lambertMass_multiples hy N hd,← mul_assoc]
  have haux (A : ℝ) (hA : 0 ≤ A) (hAw : A ≤ w * z) :
      |m * p * A / (w * z)| ≤ p := by
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg hA,abs_of_nonneg hp,
      abs_of_pos (mul_pos hw0 hz),div_le_iff₀ (mul_pos hw0 hz)]
    exact mul_le_mul (mul_le_of_le_one_left hp hm) hAw hA hp
  rw [hpa,hpb]
  refine ⟨haux D (hS.trans hSD) hD,haux S hS (hSD.trans hD),?_⟩
  rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_mul,abs_of_nonneg hp,
    abs_of_nonneg (sub_nonneg.mpr hSD),abs_of_pos (mul_pos hw0 hz),div_le_iff₀ (mul_pos hw0 hz)]
  have hfloor : (N : ℝ) ≤ ((↑(N / d) : ℝ) + 1) * d := by
    have hh : N < (N / d + 1) * d := by
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ N hd
    exact_mod_cast hh.le
  have he : Real.exp (-(((↑(N / d) : ℝ) + 1) / (2 * x))) ≤
      Real.exp (-((N : ℝ) / (2 * y))) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    rw [show ((↑(N / d) : ℝ) + 1) / (2 * x) = ((↑(N / d) : ℝ) + 1) * d / (2 * y) by
      unfold x; field_simp]
    exact div_le_div_of_nonneg_right hfloor (by positivity)
  apply (mul_le_of_le_one_left (sub_nonneg.mpr hSD) (mul_le_one₀ hm hp hp1)).trans
  apply hpart.2.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    hz.le).trans
  change 1 / 2 ≤ w at hw
  linarith only [mul_le_mul_of_nonneg_right hw
    (show 0 ≤ Real.exp (-((N : ℝ) / (2 * y))) * z by positivity)]

theorem clippedLambert_gcd_bound {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y) (N : ℕ) :
    poleZeta σ * gcdForm (2 * σ) N (clippedLambertCoeff σ y N) ≤ 1 / (weight σ y).re := by
  let Z := (weight σ y).re * poleZeta σ
  have hz := poleZeta_pos hσ
  have hw := weight_re_pos_of_pos hσ hy
  have hZ : 0 < Z := mul_pos hw hz
  have hg (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      0 ≤ lambertMass σ y n ∧ lambertMass σ y n ≤ (n : ℝ) ^ (-(2 * σ)) := by
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have h := lambert_bounds (div_pos hn0 hy)
    exact ⟨mul_nonneg (Real.rpow_nonneg hn0.le _) h.1,
      mul_le_of_le_one_right (Real.rpow_nonneg hn0.le _) h.2.1⟩
  have h := (signedMultiples_contraction (show 1 < 2 * σ by linarith) N _ hg).trans
    (sub_nonneg.mp (lambertMass_partial hσ hy N).1)
  have he : gcdForm (2 * σ) N (clippedLambertCoeff σ y N) =
      gcdForm (2 * σ) N (signedMultiples N (lambertMass σ y)) / Z ^ 2 := by
    unfold gcdForm
    simp_rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    unfold clippedLambertCoeff Z
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (sq_nonneg Z)) hz.le).trans_eq
  unfold Z
  field_simp

private theorem gcdForm_entry_bound {s R : ℝ} (hs : 0 < s) {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) {a b c f : ℝ}
    (ha : |a| ≤ (d : ℝ) ^ (-s)) (hf : |f| ≤ (e : ℝ) ^ (-s))
    (hac : |a - c| ≤ R) (hbf : |b - f| ≤ R) :
    a * b * (Nat.gcd d e : ℝ) ^ s ≤ c * f * (Nat.gcd d e : ℝ) ^ s + 2 * R := by
  let G := (Nat.gcd d e : ℝ) ^ s
  have hG : 0 ≤ G := by unfold G; positivity
  have hR := (abs_nonneg _).trans hac
  have aux {n : ℕ} (hn : 0 < n) (hg : Nat.gcd d e ≤ n) {x : ℝ}
      (hx : |x| ≤ (n : ℝ) ^ (-s)) : |x * G| ≤ 1 := by
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hle : G ≤ (n : ℝ) ^ s := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hg) hs.le
    rw [abs_mul, abs_of_nonneg hG]
    apply (mul_le_mul hx hle hG (by positivity)).trans_eq
    rw [← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero]
  have h₁ : (b - f) * (a * G) ≤ R := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul hbf (aux hd (Nat.gcd_le_left e hd) ha)
      (abs_nonneg _) hR).trans (mul_one _).le
  have h₂ : (a - c) * (f * G) ≤ R := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul hac (aux he (Nat.gcd_le_right d he) hf)
      (abs_nonneg _) hR).trans (mul_one _).le
  change a * b * G ≤ c * f * G + 2 * R
  linarith only [h₁,h₂]

/-- First, positive-pole arithmetic factor. This is distinct from the
physical diagonal, which contains only equal polynomial indices. -/
def firstPoleFactor (σ y : ℝ) (N : ℕ) : ℝ :=
  poleZeta σ * gcdForm (2 * σ) N (poleCoeff σ y)

theorem firstPoleFactor_lower {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    {N : ℕ} (hN : 1 ≤ N) : 1 ≤ firstPoleFactor σ y N := by
  have ha : 1 < 2 * σ := by linarith only [hσ]
  unfold firstPoleFactor poleZeta
  rw [← diagonalZeta_eq_riemannZeta ha,Complex.ofReal_re]
  apply normalized_gcdForm_lower ha hN
  simp [poleCoeff,mellinRealCoeff,(weight_re_pos_of_pos hσ hy).ne']

theorem firstPoleFactor_le {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    (hw : 1 / 2 ≤ (weight σ y).re) (N : ℕ) :
    firstPoleFactor σ y N ≤ 1 / (weight σ y).re +
      8 * (N : ℝ) ^ 2 * poleZeta σ * Real.exp (-((N : ℝ) / (2 * y))) := by
  let R := 4 * Real.exp (-((N : ℝ) / (2 * y)))
  let s := Finset.Icc 1 N
  have he : gcdForm (2 * σ) N (poleCoeff σ y) ≤
      gcdForm (2 * σ) N (clippedLambertCoeff σ y N) + ∑ _d ∈ s, ∑ _e ∈ s, 2 * R := by
    unfold gcdForm s
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d hd
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e he
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    have he0 : 0 < e := (Finset.mem_Icc.mp he).1
    have h₁ := poleCoeff_bounds hσ hy hw N hd0
    have h₂ := poleCoeff_bounds hσ hy hw N he0
    exact gcdForm_entry_bound (by linarith only [hσ]) hd0 he0 h₁.1 h₂.2.1 h₁.2.2 h₂.2.2
  have hc : s.card = N := by simp [s, Nat.card_Icc]
  simp only [Finset.sum_const,hc,nsmul_eq_mul] at he
  unfold firstPoleFactor
  apply (mul_le_mul_of_nonneg_left he (poleZeta_pos hσ).le).trans
  rw [mul_add]
  apply add_le_add (clippedLambert_gcd_bound hσ hy N)
  unfold R
  exact le_of_eq (by ring)

end RiemannResearch.Analysis.ConreyBaluyot
