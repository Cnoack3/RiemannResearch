import RiemannResearch.Analysis.PrimeGramHilbert
import Mathlib.Data.Nat.Factorial.BigOperators
import RiemannResearch.Analysis.PrimeGramClusters

/-! # Closed products for the positive Hilbert pivots -/
noncomputable section
open Finset Matrix
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

def hilbertDen (a : ℝ) (k : ℕ) : ℝ :=
  ∏ i : Fin k, ∏ j : Fin k, (a + (i.val:ℝ) + j.val)

private theorem hilbertDen_succ_first (a : ℝ) (k : ℕ) :
    hilbertDen a (k+1) = a * (∏ j : Fin k, (a+(j.val:ℝ)+1))^2 * hilbertDen (a+2) k := by
  unfold hilbertDen
  rw [Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ (f:=fun j : Fin (k+1) ↦ a + ((0:Fin (k+1)).val:ℝ) + j.val),
    Fin.val_zero,Nat.cast_zero,add_zero,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  have hrow (i : Fin k) : (∏ j : Fin (k+1), (a+((i.val:ℝ)+1)+j.val)) =
      (a+i.val+1)*(∏ j : Fin k, ((a+2)+(i.val:ℝ)+j.val)) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero,Nat.cast_zero,add_zero,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    congr 1
    · ring
    · apply Finset.prod_congr rfl; intro _ _; ring
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib]
  have he : (∏ j : Fin k, (a+((j.val:ℝ)+1))) = ∏ j : Fin k, (a+j.val+1) := by
    apply Finset.prod_congr rfl; intro _ _; ring
  rw [Fin.prod_univ_succ (f:=fun j : Fin (k+1) ↦ a+(j.val:ℝ))]
  simp only [Fin.val_zero,Nat.cast_zero,add_zero,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  rw [he]
  ring

theorem hilbert_cauchy_product (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (hilbertMoment a k).det =
      (∏ j : Fin k, (j.val.factorial:ℝ))^2 / hilbertDen a k := by
  induction k generalizing a with
  | zero => simp [hilbertDen]
  | succ k ih =>
    rw [hilbert_pivot k ha,ih (by positivity),hilbertDen_succ_first, Fin.prod_univ_succ]
    simp only [Fin.val_zero,Nat.factorial_zero,Nat.cast_one,one_mul,Fin.val_succ,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one,Finset.prod_mul_distrib,Finset.prod_div_distrib]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_pow]
    ring

theorem confluentCoefficient_cauchy (k : ℕ) :
    confluentCoefficient k = (∏ j : Fin k, (2*Real.pi)^j.val)^2 / hilbertDen 1 k := by
  unfold confluentCoefficient
  rw [hilbert_cauchy_product k zero_lt_one,Finset.prod_div_distrib]
  simp only [Finset.prod_const_one]
  have hp : (∏ j : Fin k, (j.val.factorial:ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  field_simp
  <;> ring

end RiemannResearch.Analysis.PrimeGramCurvature
