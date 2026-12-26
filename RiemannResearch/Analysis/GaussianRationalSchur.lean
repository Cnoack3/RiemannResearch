/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GaussianSchurCorrection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Rational weights in polynomial designs

Source: user-provided polynomial division argument and ZS-05 papers 364 and 424.
The latter uses the coordinate t = q/(q+x²). Only finite real algebra is used.
The ordinates need not be distinct. The right inverse enters after division.
-/

noncomputable section
namespace PrimeAiryZS05
open Matrix

variable {m n k : ℕ}

/-- A weighted monomial design with its constant column first. -/
def powers (n : ℕ) (a t : Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => a i * t i ^ j.val

/-- Multiplication by a diagonal weight, without a sum over the rows. -/
def scaleRows (v : Fin m → ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => v i * X i j

def remainderColumn (a v : Fin m → ℝ) : Matrix (Fin m) (Fin 1) ℝ :=
  Matrix.of fun i _ => v i * a i

def evaluation (n : ℕ) (s : ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun j _ => s ^ j.val

/-- Column recurrence for (c + d t)(t^j - s^j)/(t - s). -/
def quotientCoeff (s c d : ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => s * quotientCoeff s c d i j + (if i = j then c else 0) +
      (if i = j+1 then d else 0)

def quotientMatrix (n : ℕ) (s c d : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => quotientCoeff s c d i.val j.val

theorem quotient_upper (s c d : ℝ) (i j : ℕ) (h : j < i) :
    quotientCoeff s c d i j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' := Nat.lt_of_succ_lt h
    simp [quotientCoeff, ih h', (ne_of_lt h').symm, (ne_of_lt h).symm]

private theorem select_power (n j : ℕ) (hj : j < n) (a t c : ℝ) :
    (∑ i : Fin n, a * t ^ i.val * (if i.val = j then c else 0)) = a * t ^ j * c := by
  rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin n)]
  · simp
  · intro i _ hi
    have hne : i.val ≠ j := fun h => hi (Fin.ext h)
    simp [hne]
  · simp

private theorem divide_entry (n j : ℕ) (hj : j < n) (a t v s c d : ℝ)
    (hv : v * (t - s) = c + d * t) :
    v * (a * t ^ j) =
      (∑ i : Fin n, a * t ^ i.val * quotientCoeff s c d i.val j) + v * a * s ^ j := by
  induction j with
  | zero => simp [quotientCoeff]
  | succ j ih =>
    have hj' := Nat.lt_of_succ_lt hj
    simp only [quotientCoeff, mul_add, Finset.sum_add_distrib]
    rw [select_power n j hj', select_power n (j+1) hj]
    simp_rw [show ∀ b : ℝ, ∀ w : ℝ, b * (s * w) = s * (b * w) from
      fun b w => mul_left_comm b s w]
    rw [← Finset.mul_sum, eq_sub_of_add_eq (ih hj').symm, pow_succ, pow_succ]
    rw [show c = v * (t - s) - d * t from eq_sub_of_add_eq hv.symm]
    ring

/-- Construct the triangular quotient and the single remainder, before projection. -/
theorem rational_division (n : ℕ) (a t v : Fin m → ℝ) (s c d : ℝ)
    (hv : ∀ i, v i * (t i - s) = c + d * t i) :
    scaleRows v (powers n a t) =
      powers n a t * quotientMatrix n s c d + remainderColumn a v * (evaluation n s)ᵀ := by
  ext i j
  simpa [scaleRows, powers, quotientMatrix, remainderColumn, evaluation, Matrix.mul_apply]
    using divide_entry n j.val j.isLt (a i) (t i) (v i) s c d (hv i)

/-- Orthogonal least-squares residual under the Gram inverse hypothesis. -/
def residual (X : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) := U - X * C * (Xᵀ * U)

private theorem left_gram (X : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hi : Xᵀ * X * C = 1) : C * (Xᵀ * X) = 1 := by
  have h := congrArg Matrix.transpose hi
  simp only [transpose_mul, transpose_transpose, transpose_one] at h
  have hs : C = Cᵀ := by
    calc
      C = Cᵀ * (Xᵀ * X) * C := by rw [h, Matrix.one_mul]
      _ = Cᵀ := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
  rw [hs, h]

/-- The concrete factorization together with both equalities it supplies. -/
structure SchurIdentities (X Y : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin k) ℝ)
    (H : Matrix (Fin n) (Fin k) ℝ) : Prop where
  factor : residual X C Y = R * Hᵀ
  gram : Yᵀ * Y - (Xᵀ * Y) * C * (Xᵀ * Y) = H * (Rᵀ * R) * Hᵀ
  correction : trace (C * (Yᵀ * Y)) - trace ((C * (Xᵀ * Y)) * (C * (Xᵀ * Y))) =
    trace ((Rᵀ * R) * (Hᵀ * C * H))

theorem schur_of_division (X : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ)
    (C B : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin m) (Fin k) ℝ)
    (H : Matrix (Fin n) (Fin k) ℝ) (hi : Xᵀ * X * C = 1)
    (hd : scaleRows v X = X * B + U * Hᵀ) :
    SchurIdentities X (scaleRows v X) C (residual X C U) H := by
  have hb : (scaleRows v X)ᵀ * X = Xᵀ * scaleRows v X := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, scaleRows, Matrix.of_apply]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hr : residual X C (scaleRows v X) = residual X C U * Hᵀ := by
    unfold residual
    rw [hd, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc Xᵀ X B,
      ← Matrix.mul_assoc (X * C) (Xᵀ * X) B, Matrix.mul_assoc X C (Xᵀ * X),
      left_gram X C hi, Matrix.mul_one, add_sub_add_left_eq_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  have h := schur_correction X (scaleRows v X) (Xᵀ * scaleRows v X) C
    (residual X C U) H hi rfl hb hr
  exact ⟨hr, h.1, h.2⟩

theorem rational_schur (a t v : Fin m → ℝ) (s c d : ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hi : (powers n a t)ᵀ * powers n a t * C = 1)
    (hv : ∀ i, v i * (t i - s) = c + d * t i) :
    SchurIdentities (powers n a t) (scaleRows v (powers n a t)) C
      (residual (powers n a t) C (remainderColumn a v)) (evaluation n s) :=
  schur_of_division _ v C _ _ _ hi (rational_division n a t v s c d hv)

/-- The user's y = γ² coordinate and multiplier 3/(1+y). -/
theorem squared_ordinate_schur (a y : Fin m → ℝ) (hy : ∀ i, 0 ≤ y i)
    (C : Matrix (Fin n) (Fin n) ℝ) (hi : (powers n a y)ᵀ * powers n a y * C = 1) :
    let v := fun i => 3 / (1 + y i)
    SchurIdentities (powers n a y) (scaleRows v (powers n a y)) C
      (residual (powers n a y) C (remainderColumn a v)) (evaluation n (-1)) := by
  apply rational_schur a y _ (-1) 3 0 C hi
  intro i
  have h := hy i
  have hp : 0 < 1 + y i := by positivity
  field_simp
  ring

/-- The Gaussian coordinate. Use q = 2n, κ = 1 for the squared trace
and κ = 3 for the multiplier in the complementary determinant. -/
theorem gaussian_schur (a x : Fin m → ℝ) (q κ : ℝ) (hq : 0 < q) (hb : 0 < q - 1)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hi : (powers n a (fun i => q / (q + x i ^ 2)))ᵀ *
      powers n a (fun i => q / (q + x i ^ 2)) * C = 1) :
    let t := fun i => q / (q + x i ^ 2)
    let v := fun i => κ / (1 + x i ^ 2)
    SchurIdentities (powers n a t) (scaleRows v (powers n a t)) C
      (residual (powers n a t) C (remainderColumn a v)) (evaluation n (q / (q-1))) := by
  apply rational_schur a _ _ (q / (q-1)) 0 (-κ / (q-1)) C hi
  intro i
  have hp : 0 < 1 + x i ^ 2 := by positivity
  have ht : 0 < q + x i ^ 2 := by positivity
  field_simp
  ring

/-- Scalar form of the rank-one correction. -/
theorem SchurIdentities.scalar {X Y : Matrix (Fin m) (Fin n) ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {r : Matrix (Fin m) (Fin 1) ℝ}
    {h : Matrix (Fin n) (Fin 1) ℝ} (hs : SchurIdentities X Y C r h) :
    trace (C * (Yᵀ * Y)) - trace ((C * (Xᵀ * Y)) * (C * (Xᵀ * Y))) =
      (∑ i, (r i 0)^2) * (hᵀ * C * h) 0 0 := by
  rw [hs.correction]
  simp [Matrix.trace, Matrix.mul_apply, pow_two]

/-- The exact excess paid by an arbitrary polynomial trial D. -/
theorem trial_identity (X : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hi : Xᵀ * X * C = 1) (U : Matrix (Fin m) (Fin k) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) :
    let Z := X * (C * (Xᵀ * U) - D)
    (U - X * D)ᵀ * (U - X * D) = (residual X C U)ᵀ * residual X C U + Zᵀ * Z := by
  let Z := X * (C * (Xᵀ * U) - D)
  have hz : Xᵀ * residual X C U = 0 := by
    unfold residual
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Xᵀ (X * C) (Xᵀ * U),
      ← Matrix.mul_assoc Xᵀ X C, hi, Matrix.one_mul, sub_self]
  have h1 : Zᵀ * residual X C U = 0 := by
    unfold Z
    rw [transpose_mul, Matrix.mul_assoc, hz, Matrix.mul_zero]
  have h2 : (residual X C U)ᵀ * Z = 0 := by
    rw [← transpose_transpose Z, ← transpose_mul, h1, transpose_zero]
  have he : U - X * D = residual X C U + Z := by
    unfold residual Z
    rw [Matrix.mul_sub, Matrix.mul_assoc, ← add_sub_assoc, sub_add_cancel]
  change _ = _ + Zᵀ * Z
  rw [he, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2,
      zero_add, add_zero]

/-- Least squares over all coefficient columns. -/
theorem trial_bound (X : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hi : Xᵀ * X * C = 1) (U : Matrix (Fin m) (Fin 1) ℝ)
    (D : Matrix (Fin n) (Fin 1) ℝ) :
    (∑ i, (residual X C U i 0)^2) ≤ ∑ i, ((U - X * D) i 0)^2 := by
  have h := congrArg (fun T : Matrix (Fin 1) (Fin 1) ℝ => T 0 0) (trial_identity X C hi U D)
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply] at h
  simp only [pow_two]
  rw [h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

/-- Two-step quotient recurrence for the alternative ordinary x basis. -/
def quadraticCoeff (κ : ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | j+2 => (if i = j then κ else 0) - quadraticCoeff κ i j

def parityCoeff (u w : ℝ) : ℕ → ℝ
  | 0 => u
  | 1 => w
  | j+2 => -parityCoeff u w j

def quadraticColumns (a x v : Fin m → ℝ) : Matrix (Fin m) (Fin 2) ℝ :=
  Matrix.of fun i k => if k = 0 then v i * a i else v i * a i * x i

def parityMatrix (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun j k => if k = 0 then parityCoeff 1 0 j.val else parityCoeff 0 1 j.val

private theorem quadratic_entry (n : ℕ) (a x v κ : ℝ) (hv : v * (1 + x ^ 2) = κ)
    (j : ℕ) (hj : j < n) :
    v * (a * x ^ j) = (∑ i : Fin n, a * x ^ i.val * quadraticCoeff κ i.val j) +
      (v * a * parityCoeff 1 0 j + v * a * x * parityCoeff 0 1 j) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [quadraticCoeff, parityCoeff]
  | one => simp [quadraticCoeff, parityCoeff, mul_assoc]
  | more j ih _ =>
    have hj' := Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hj)
    simp only [quadraticCoeff, parityCoeff, mul_sub, Finset.sum_sub_distrib]
    rw [select_power n j hj', eq_sub_of_add_eq (ih hj').symm, pow_add, ← hv]
    ring

theorem quadratic_division (n : ℕ) (a x v : Fin m → ℝ) (κ : ℝ)
    (hv : ∀ i, v i * (1 + x i ^ 2) = κ) :
    scaleRows v (powers n a x) =
      powers n a x * (Matrix.of fun i j : Fin n => quadraticCoeff κ i.val j.val) +
        quadraticColumns a x v * (parityMatrix n)ᵀ := by
  ext i j
  simpa [scaleRows, powers, quadraticColumns, parityMatrix, Matrix.mul_apply,
    Fin.sum_univ_two] using quadratic_entry n (a i) (x i) (v i) κ (hv i) j.val j.isLt

/-- For ordinary powers of the ordinate, keep both remainder columns. -/
theorem ordinary_ordinate_schur (a x : Fin m → ℝ) (κ : ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (hi : (powers n a x)ᵀ * powers n a x * C = 1) :
    let v := fun i => κ / (1 + x i ^ 2)
    SchurIdentities (powers n a x) (scaleRows v (powers n a x)) C
      (residual (powers n a x) C (quadraticColumns a x v)) (parityMatrix n) := by
  let v := fun i => κ / (1 + x i ^ 2)
  have hv : ∀ i, v i * (1 + x i ^ 2) = κ :=
    fun i => div_mul_cancel₀ _ (by positivity)
  exact schur_of_division _ v C _ _ _ hi (quadratic_division n a x v κ hv)

/-- Both compressed traces in the row space. -/
theorem compression_traces (X : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (hv : Vᵀ = V) :
    let P := X * C * Xᵀ
    let Y := V * X
    trace (C * (Yᵀ * Y)) = trace (P * (V * V)) ∧
    trace ((C * (Xᵀ * Y)) * (C * (Xᵀ * Y))) = trace (P * V * (P * V)) := by
  dsimp only
  rw [transpose_mul, hv]
  constructor
  · simp only [Matrix.mul_assoc]
    rw [trace_mul_comm X]
    simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [trace_mul_comm X]
    simp only [Matrix.mul_assoc]

/-- The trace lost on the complement of the design splits into the copy
defect, the Schur correction and an exact sum of squares. Here S projects
onto vectors constant on each group, P onto the design, and L = S - P. -/
theorem copy_defect_split (S P V : Matrix (Fin m) (Fin m) ℝ)
    (hs : S * S = S) (hp : P * P = P) (hsp : S * P = P) (hps : P * S = P)
    (ht : Sᵀ = S) (hu : Pᵀ = P) (hv : Vᵀ = V) (hc : V * S = S * V) :
    let L := S - P
    trace ((1 - P) * (V * V)) = trace ((1 - S) * (V * V)) +
      (trace (P * (V * V)) - trace (P * V * (P * V))) +
      ∑ j, ∑ i, ((L * V * L) i j)^2 := by
  let L := S - P
  have hl : L * L = L := by
    unfold L
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hs, hsp, hps, hp, sub_self, sub_zero]
  have hlt : Lᵀ = L := by simp only [L, transpose_sub, ht, hu]
  have hn : (∑ j, ∑ i, ((L * V * L) i j)^2) = trace (L * V * (L * V)) := by
    calc
      _ = trace ((L * V * L)ᵀ * (L * V * L)) := by
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, pow_two]
      _ = trace (L * V * (L * L) * V * L) := by
        simp only [transpose_mul, hlt, hv, Matrix.mul_assoc]
      _ = _ := by
        rw [hl, trace_mul_comm _ L]
        simp only [← Matrix.mul_assoc, hl]
  have hss : S * V * (S * V) = S * (V * V) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc S V S, hc, ← Matrix.mul_assoc S S V,
      hs, Matrix.mul_assoc]
  have hpp : P * V * (S * V) = P * (V * V) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc P V S, hc, ← Matrix.mul_assoc P S V,
      hps, Matrix.mul_assoc]
  dsimp only
  unfold L at hn
  rw [hn, Matrix.sub_mul S P V, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul]
  simp only [Matrix.mul_sub, Matrix.one_mul, trace_sub, hss, hpp,
    trace_mul_comm (S * V) (P * V)]
  ring

end PrimeAiryZS05
