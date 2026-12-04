/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FiniteFactorialGrowth
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import RiemannResearch.Analysis.FactorialPrimeMoments


/-!
# A fixed prime cutoff 9^k for every integer tangent disk

At each integer center s≥2 and every order k, dropping the Euler inputs
beyond 9^k gives a coefficient error bounded by C/(s−1/2)^k. Here C is
the finite von Mangoldt Dirichlet mass at 581/580. The exponential tilt
13/29 and remaining power 11/20 are justified by 29^20<9·26^20.
-/

noncomputable section
open scoped ArithmeticFunction BigOperators NNReal ENNReal
namespace RiemannResearch.Analysis.NineFactorialPrimeCutoff

open FactorialPrimeMomentTail FactorialPrimeMoments FiniteFactorialGrowth

theorem nat_term_summable {s : ℕ} (hs : 2 ≤ s) (k : ℕ) : Summable (term s k) := by
  have hs' : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  refine ((realTerm_summable hs' k).div_const (k.factorial:ℝ)).congr fun n => ?_
  rw [realTerm,Real.rpow_natCast,term]
  ring


theorem head_sub_full_at_two {s : ℕ} (hs : 2 ≤ s) (k X : ℕ) :
    headCoefficient s k X-fullCoefficient s k = ∑' j : ℕ,term s k (j+(X+1)) := by
  unfold headCoefficient fullCoefficient
  rw [←(nat_term_summable hs k).sum_add_tsum_nat_add (X+1)]
  ring


/-- A geometric error bound with any finite constant preserves the radius threshold. -/
theorem bounded_error_growth_iff {a b : ℕ → ℝ} (r : ℝ≥0) (C : ℝ)
    (he : ∀ k : ℕ, |a k-b k| * (r:ℝ)^k ≤ C) :
    growth a ≤ (r:ℝ≥0∞)⁻¹ ↔ growth b ≤ (r:ℝ≥0∞)⁻¹ := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  let q := FormalMultilinearSeries.ofScalars ℝ b
  have hd : (r:ℝ≥0∞) ≤ (p-q).radius := by
    dsimp only [p,q]
    rw [←FormalMultilinearSeries.ofScalars_sub]
    apply FormalMultilinearSeries.le_radius_of_bound _ C
    intro k
    simpa only [FormalMultilinearSeries.ofScalars_norm,Pi.sub_apply,Real.norm_eq_abs] using he k
  have hn : (r:ℝ≥0∞) ≤ (-(p-q)).radius := by simpa only [FormalMultilinearSeries.radius_neg] using hd
  simp only [growth_eq_inv_radius,ENNReal.inv_le_inv]
  change (r:ℝ≥0∞) ≤ p.radius ↔ (r:ℝ≥0∞) ≤ q.radius
  constructor
  · intro hp
    have h := (le_min hp hn).trans (FormalMultilinearSeries.min_radius_le_radius_add p (-(p-q)))
    rwa [show p + -(p-q) = q by abel] at h
  · intro hq
    have h := (le_min hq hd).trans (FormalMultilinearSeries.min_radius_le_radius_add q (p-q))
    rwa [show q + (p-q) = p by abel] at h


def nineCutoff (k : ℕ) : ℕ := 9^k

def nineMajorant (n : ℕ) : ℝ := realTerm (581/580) 0 n

def nineConstant : ℝ := ∑' n : ℕ, nineMajorant n

def nineScale (s : ℕ) : ℝ := (13/29:ℝ)*(9:ℝ)^(11/20+((s-2:ℕ):ℝ))

theorem nineMajorant_nonneg (n : ℕ) : 0 ≤ nineMajorant n := by
  simp only [nineMajorant,realTerm,pow_zero,one_mul]
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem nineMajorant_summable : Summable nineMajorant := realTerm_summable (by norm_num : (1:ℝ) < 581/580) 0

theorem nine_tilt_threshold : (3/2:ℝ) < (13/29:ℝ)*(9:ℝ)^(11/20:ℝ) := by
  have hp : (87/26:ℝ)^20 < (9:ℝ)^11 := by norm_num
  have h := Real.rpow_lt_rpow (pow_nonneg (by norm_num : (0:ℝ) ≤ 87/26) 20) hp (by norm_num : (0:ℝ) < 1/20)
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 87/26),
    ←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 9)] at h
  norm_num at h
  linarith only [h]

private theorem nine_scaled_center (d : ℕ) : 2*d+3 ≤ 3*9^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ]
    have hpow : 1 ≤ 9^d := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (9:ℕ)) d)
    omega

theorem tangent_lt_nineScale {s : ℕ} (hs : 2 ≤ s) : (s:ℝ)-1/2 < nineScale s := by
  have hsub : ((s-2:ℕ):ℝ) = (s:ℝ)-2 := by rw [Nat.cast_sub hs];norm_num
  have hscl : (2:ℝ)*((s-2:ℕ):ℝ)+3 ≤ 3*(9:ℝ)^(s-2) := by exact_mod_cast nine_scaled_center (s-2)
  rw [hsub] at hscl
  have H := mul_lt_mul_of_pos_right nine_tilt_threshold (pow_pos (by norm_num : (0:ℝ) < 9) (s-2))
  rw [nineScale,Real.rpow_add (by norm_num : (0:ℝ) < 9),Real.rpow_natCast,←mul_assoc]
  exact (show (s:ℝ)-1/2 ≤ (3/2:ℝ)*(9:ℝ)^(s-2) by linarith only [hscl]).trans_lt H

/-- The full truncation scale is (13/29)·9^(11/20)·9^(s−2). -/
theorem nine_scaled_term_le {s k n : ℕ} (hs : 2 ≤ s) (hn : nineCutoff k ≤ n) :
    term s k n*(nineScale s)^k ≤ nineMajorant n := by
  let e : ℝ := 11/20+((s-2:ℕ):ℝ)
  have hsub : ((s-2:ℕ):ℝ) = (s:ℝ)-2 := by rw [Nat.cast_sub hs];norm_num
  have he : 0 ≤ e := by dsimp [e];positivity
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr ((show 0 < nineCutoff k by unfold nineCutoff; positivity).trans_le hn)
  have hnt : (9:ℝ)^k ≤ n := by exact_mod_cast hn
  have hnp := Real.rpow_le_rpow (pow_nonneg (by norm_num : (0:ℝ) ≤ 9) k) hnt he
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 9),mul_comm (k:ℝ) e,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 9)] at hnp
  have hfac : (nineScale s)^k ≤ (13/29:ℝ)^k*(n:ℝ)^e := calc
    _ = (13/29:ℝ)^k*((9:ℝ)^e)^k := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hnp (pow_nonneg (by norm_num) k)
  have hm := term_mul_pow_le_rpow s k n (by norm_num : (0:ℝ) ≤ 13/29)
  calc
    _ ≤ term s k n*((13/29:ℝ)^k*(n:ℝ)^e) := mul_le_mul_of_nonneg_left hfac (term_nonneg _ _ _)
    _ = (term s k n*(13/29:ℝ)^k)*(n:ℝ)^e := (mul_assoc ..).symm
    _ ≤ ((Λ n:ℝ)*(n:ℝ)^((13/29:ℝ)-(s:ℝ)))*(n:ℝ)^e :=
      mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hn'.le _)
    _ = nineMajorant n := by
      have hQ : (13/29:ℝ)-(s:ℝ)+e = -(581/580) := by dsimp [e];rw [hsub];ring
      rw [mul_assoc,←Real.rpow_add hn',hQ,Real.rpow_neg hn'.le,nineMajorant,realTerm,pow_zero,one_mul]
      simp only [div_eq_mul_inv]

/-- The 581/580 Euler mass bounds the entire weighted tail across all
centers and derivative orders. -/
theorem nine_error_at_scale {s : ℕ} (hs : 2 ≤ s) (k : ℕ) :
    |headCoefficient s k (nineCutoff k)-fullCoefficient s k| * (nineScale s)^k ≤ nineConstant := by
  let X := nineCutoff k
  have hs₁ := ((summable_nat_add_iff (X+1)).2 (nat_term_summable hs k)).mul_right ((nineScale s)^k)
  have hs₂ := (summable_nat_add_iff (X+1)).2 nineMajorant_summable
  calc
    _ = ∑' j : ℕ,term s k (j+(X+1))*(nineScale s)^k := by
      rw [head_sub_full_at_two hs,abs_of_nonneg (tsum_nonneg (fun _ => term_nonneg _ _ _)),tsum_mul_right]
    _ ≤ ∑' j : ℕ,nineMajorant (j+(X+1)) := hs₁.tsum_le_tsum (fun j => nine_scaled_term_le hs (by dsimp [X];omega)) hs₂
    _ ≤ _ := by
      rw [nineConstant,←nineMajorant_summable.sum_add_tsum_nat_add (X+1)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => nineMajorant_nonneg n)

theorem nine_error_at_tangent {s : ℕ} (hs : 2 ≤ s) (k : ℕ) :
    |headCoefficient s k (nineCutoff k)-fullCoefficient s k| * ((s:ℝ)-1/2)^k ≤ nineConstant := by
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith only [hs'] : 0 ≤ (s:ℝ)-1/2) (tangent_lt_nineScale hs).le k)
    (abs_nonneg _)).trans (nine_error_at_scale hs k)

theorem nine_cutoff_growth_iff {s : ℕ} (hs : 2 ≤ s) (r : ℝ≥0) (hr : (r:ℝ) ≤ (s:ℝ)-1/2) :
    growth (fun k => headCoefficient s k (nineCutoff k)) ≤ (r:ℝ≥0∞)⁻¹ ↔
      growth (fullCoefficient s) ≤ (r:ℝ≥0∞)⁻¹ := by
  apply bounded_error_growth_iff r nineConstant
  intro k
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.property hr k) (abs_nonneg _)).trans (nine_error_at_tangent hs k)

/--
info: 'RiemannResearch.Analysis.NineFactorialPrimeCutoff.nine_error_at_tangent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nine_error_at_tangent

end RiemannResearch.Analysis.NineFactorialPrimeCutoff
