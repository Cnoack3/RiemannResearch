import RiemannResearch.RH.QRealMellinInterpolation
import RiemannResearch.RH.QMellinTransfer
import RiemannResearch.RH.QCovarianceInverse
import RiemannResearch.RH.QFullResidueProjection
import RiemannResearch.RH.ZetaTwoHilbertSpace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact dyadic Mellin interpolation

Source: user-provided dyadic Vandermonde argument for the real Mellin heads.
Appending the node 1 with value zero incorporates the common vanishing factor.
The ordinary monomial coefficients then give the conductor coefficients directly.
-/

noncomputable section

namespace RiemannResearch.RH.QRealMellinInterpolation
open ZetaTwoHilbert QMellinTransfer QCovarianceInverse

def abscissa (k : ℕ) : ℝ := (2 : ℝ) ^ (1 - node k)

theorem abscissa_pos (k : ℕ) : 0 < abscissa k := by
  unfold abscissa
  positivity

theorem abscissa_lt_one (k : ℕ) : abscissa k < 1 := by
  simpa only [abscissa, Real.rpow_zero] using
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show 1 - node k < 0 by linarith [one_lt_node k])

theorem abscissa_strictMono : StrictMono abscissa := by
  intro i j h
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
  have ht := one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (i : ℝ) + 1)
    (add_lt_add_left (Nat.cast_lt.mpr h : (i : ℝ) < j) 1)
  unfold node
  linarith

def rowFactor (k : ℕ) : ℝ := (riemannZeta (node k) / (node k : ℂ)).re

theorem dyadic_mellin (k l : ℕ) :
    qMellin (qResidue (2 ^ l)) (node k) =
      (riemannZeta (node k) / (node k : ℂ)) *
        (((1 - abscissa k ^ l) / (2 : ℝ) ^ l : ℝ) : ℂ) := by
  have hp : 0 < node k := lt_trans zero_lt_one (one_lt_node k)
  rw [qMellin_residue_zeta _ (by positivity) _ (by simpa using hp) (node_ne_one k)]
  congr 1
  have he : ((2 : ℝ) ^ l) ^ (-node k) = (abscissa k / 2) ^ l := by
    have hb : abscissa k / 2 = (2 : ℝ) ^ (-node k) := by
      rw [abscissa, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hb, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hc := Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ l) (-node k)
  rw [he, Complex.ofReal_neg, div_pow] at hc
  push_cast at hc ⊢
  rw [← hc]
  ring

theorem sample_dyadic (k l : ℕ) :
    sample k (qResidue (2 ^ l)) = rowFactor k * ((1 - abscissa k ^ l) / 2 ^ l) := by
  rw [sample_apply, dyadic_mellin, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rfl

theorem rowFactor_ne_zero (k : ℕ) : rowFactor k ≠ 0 := by
  intro h
  have h1 : 1 < (node k : ℂ).re := one_lt_node k
  have hs : (node k : ℂ) ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at h1
    norm_num at h1
  have ht : qMellin (qResidue (2 ^ 1)) (node k) = 0 := by
    apply Complex.ext
    · rw [← sample_apply, sample_dyadic, h, zero_mul, Complex.zero_re]
    · rw [qMellin_ofReal_im, Complex.zero_im]
  rw [dyadic_mellin, pow_one] at ht
  exact (mul_ne_zero (div_ne_zero (riemannZeta_ne_zero_of_one_lt_re h1) hs)
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr
      (abscissa_lt_one k).ne') (by norm_num)))) ht

def dyadic (m : ℕ) (i : Fin m) : ℕ := 2 ^ (i.val + 1)

theorem dyadic_gt_one (m : ℕ) (i : Fin m) : 1 < dyadic m i :=
  one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega)

theorem dyadic_injective (m : ℕ) : Function.Injective (dyadic m) := by
  intro i j h
  have he := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
    (show (2 : ℕ) ^ (i.val + 1) = 2 ^ (j.val + 1) from h)
  exact Fin.ext (Nat.succ.inj he)

def grid (m : ℕ) : Fin (m + 1) → ℝ := Fin.cons 1 (fun i => abscissa i.val)

theorem grid_injective (m : ℕ) : Function.Injective (grid m) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun _ => rfl
  · intro h
    simp only [grid, Fin.cons_zero, Fin.cons_succ] at h
    exact False.elim ((abscissa_lt_one _).ne' h)
  · intro h
    simp only [grid, Fin.cons_zero, Fin.cons_succ] at h
    exact False.elim ((abscissa_lt_one _).ne h)
  · intro h
    simp only [grid, Fin.cons_succ] at h
    exact congrArg Fin.succ (Fin.ext (abscissa_strictMono.injective h))

variable {m : ℕ}

/-- Monomial coefficients of the polynomial vanishing at 1. -/
def polynomialCoeffs (b : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  (Matrix.vandermonde (grid m))⁻¹.mulVec
    (Fin.cons 0 (fun i => b i / rowFactor i.val))

/-- Coefficient of the normalized residue with conductor 2^(i+1). -/
def dyadicCoeffs (b : Fin m → ℝ) (i : Fin m) : ℝ :=
  -(2 : ℝ) ^ (i.val + 1) * polynomialCoeffs b i.succ

theorem polynomial_eval (b : Fin m → ℝ) (i : Fin (m + 1)) :
    polynomialCoeffs b 0 +
      ∑ j : Fin m, grid m i ^ (j.val + 1) * polynomialCoeffs b j.succ =
      Fin.cons (α := fun _ : Fin (m + 1) => ℝ) 0
        (fun j => b j / rowFactor j.val) i := by
  have hdet := Matrix.det_vandermonde_ne_zero_iff.mpr (grid_injective m)
  have h := congrFun (show (Matrix.vandermonde (grid m)).mulVec (polynomialCoeffs b)
      = Fin.cons 0 (fun j => b j / rowFactor j.val) by
    rw [polynomialCoeffs, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]) i
  simpa only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply,
    Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ] using h

theorem sample_dyadicCoeffs (b : Fin m → ℝ) (i : Fin m) :
    sample i.val (qSynthesis (dyadic m) (dyadicCoeffs b)) = b i := by
  have h₀ := polynomial_eval b 0
  have hi := polynomial_eval b i.succ
  simp only [grid, Fin.cons_zero, Fin.cons_succ, one_pow, one_mul] at h₀ hi
  have hd : (∑ j : Fin m, abscissa i.val ^ (j.val + 1) * polynomialCoeffs b j.succ) -
      (∑ j : Fin m, polynomialCoeffs b j.succ) = b i / rowFactor i.val := by
    linarith
  unfold qSynthesis
  rw [map_sum]
  calc
    _ = rowFactor i.val *
        ((∑ j : Fin m, abscissa i.val ^ (j.val + 1) * polynomialCoeffs b j.succ) -
          ∑ j : Fin m, polynomialCoeffs b j.succ) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul, dyadic, sample_dyadic, dyadicCoeffs]
      field_simp
      ring
    _ = b i := by rw [hd, mul_div_cancel₀ _ (rowFactor_ne_zero _)]

def target (m : ℕ) (i : Fin m) : ℝ := 1 / node i.val

def dyadicTrial (m : ℕ) : QHilbert :=
  qSynthesis (dyadic m) (dyadicCoeffs (target m))

theorem qResidue_legal {d : ℕ} (hd : 1 < d) :
    qResidue d ∈ QFullResidueProjection.legalSpan :=
  Submodule.subset_span ⟨d - 2, congrArg qResidue (show d - 2 + 2 = d by omega)⟩

theorem dyadicTrial_feasible (m : ℕ) : Feasible m (dyadicTrial m) := by
  apply (feasible_iff_samples _ _).mpr
  constructor
  · unfold dyadicTrial qSynthesis
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (qResidue_legal (dyadic_gt_one m j))
  · intro k hk
    rw [sample_qOne]
    exact sample_dyadicCoeffs (target m) ⟨k,hk⟩

/-- Actual finite physical Mellin matrix, with no row scaling removed. -/
def sampleMatrix {ι : Type*} (d : ι → ℕ) (m : ℕ) : Matrix (Fin m) ι ℝ :=
  fun i j => sample i.val (qResidue (d j))

theorem sampleMatrix_mulVec {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (m : ℕ) (c : ι → ℝ) (i : Fin m) :
    (sampleMatrix d m).mulVec c i = sample i.val (qSynthesis d c) := by
  simp only [Matrix.mulVec, dotProduct, sampleMatrix, qSynthesis,
    map_sum, map_smul, smul_eq_mul, mul_comm]

theorem dyadicMatrix_unit (m : ℕ) : IsUnit (sampleMatrix (dyadic m) m) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro b
  refine ⟨dyadicCoeffs b, ?_⟩
  funext i
  rw [sampleMatrix_mulVec, sample_dyadicCoeffs]

theorem dyadicCoeffs_unique (b c : Fin m → ℝ)
    (hc : ∀ i : Fin m, sample i.val (qSynthesis (dyadic m) c) = b i) :
    c = dyadicCoeffs b := by
  apply (Matrix.mulVec_injective_iff_isUnit.mpr (dyadicMatrix_unit m))
  funext i
  rw [sampleMatrix_mulVec, sampleMatrix_mulVec, hc, sample_dyadicCoeffs]

end RiemannResearch.RH.QRealMellinInterpolation
