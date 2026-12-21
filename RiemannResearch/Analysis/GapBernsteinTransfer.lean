/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GapLaplaceCertificate
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Quantitative inversion on the exponentially compactified gap plane

Use the Bernstein basis and its variance identity from Mathlib. Each extra
factor (1 - u) or (1 - v) costs at most a factor of two by differencing.
The sum over all tensor basis functions therefore costs at most 9^d.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.GapLaplace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def basis (i j a b : ℕ) (x : Plane) : ℝ :=
  decay (x 0) ^ i * decay (x 1) ^ j * (1 - decay (x 0)) ^ a * (1 - decay (x 1)) ^ b

private theorem basis_left (i j a b : ℕ) :
    basis i j (a + 1) b = basis i j a b - basis (i + 1) j a b := by
  funext x
  simp only [basis, Pi.sub_apply, pow_succ]
  ring

private theorem basis_right (i j a b : ℕ) :
    basis i j a (b + 1) = basis i j a b - basis i (j + 1) a b := by
  funext x
  simp only [basis, Pi.sub_apply, pow_succ]
  ring

private theorem basis_int (μ : ProbabilityMeasure Plane) (i j a b : ℕ) :
    Integrable (basis i j a b) (μ : Measure Plane) := by
  induction a generalizing i with
  | zero =>
    induction b generalizing j with
    | zero => unfold basis; simpa only [pow_zero, mul_one] using lap_integrable μ i j
    | succ b ih => rw [basis_right]; exact (ih j).sub (ih _)
  | succ a ih => rw [basis_left]; exact (ih i).sub (ih _)

private theorem basis_error (μ ν : ProbabilityMeasure Plane) (K i j a b : ℕ) :
    |(∫ x, basis i j a b x ∂(ν : Measure Plane)) -
      (∫ x, basis i j a b x ∂(μ : Measure Plane))| ≤
        2 ^ (a + b) * certificate μ ν K := by
  have step {x y z w c : ℝ} (h : |x - y| ≤ c) (g : |z - w| ≤ c) :
      |x - z - (y - w)| ≤ 2 * c := by
    rw [show x - z - (y - w) = (x - y) - (z - w) by ring, two_mul]
    exact (abs_sub _ _).trans (add_le_add h g)
  induction a generalizing i with
  | zero =>
    induction b generalizing j with
    | zero => simpa [basis, lap] using lap_error_all μ ν K i j
    | succ b ih =>
      simp only [basis_right i j 0 b, Pi.sub_apply]
      rw [integral_sub (basis_int _ _ _ _ _) (basis_int _ _ _ _ _),
        integral_sub (basis_int _ _ _ _ _) (basis_int _ _ _ _ _),
        show 0 + (b + 1) = 0 + b + 1 by omega, pow_succ',
        mul_assoc]
      exact step (ih j) (ih _)
  | succ a ih =>
    simp only [basis_left i j a b, Pi.sub_apply]
    rw [integral_sub (basis_int _ _ _ _ _) (basis_int _ _ _ _ _),
      integral_sub (basis_int _ _ _ _ _) (basis_int _ _ _ _ _), Nat.succ_add, pow_succ', mul_assoc]
    exact step (ih i) (ih _)

private def price (d : ℕ) (i : Fin (d + 1)) : ℝ :=
  (d.choose i : ℝ) * 2 ^ (d - i.val)

private theorem price_sum (d : ℕ) : (∑ i : Fin (d + 1), price d i) = 3 ^ d := by
  have h := add_pow (1 : ℝ) 2 d
  rw [show (1 : ℝ) + 2 = 3 by norm_num, ← Fin.sum_univ_eq_sum_range] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  simp [price, mul_comm]

/-- Value of the tensor Bernstein polynomial at the compactified pair. -/
def approx (d : ℕ) (c : Fin (d + 1) → Fin (d + 1) → ℝ) (x : Plane) : ℝ :=
  ∑ i, ∑ j, c i j * (bernstein d i (pack x).1 * bernstein d j (pack x).2)

private theorem term_eq (d : ℕ) (i j : Fin (d + 1)) (r : ℝ) (x : Plane) :
    r * (bernstein d i (pack x).1 * bernstein d j (pack x).2) =
      (r * (d.choose i : ℝ) * (d.choose j : ℝ)) * basis i j (d - i.val) (d - j.val) x := by
  simp only [bernstein_apply, pack, basis]
  ring

theorem approx_int (μ : ProbabilityMeasure Plane) (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → ℝ) :
    Integrable (approx d c) (μ : Measure Plane) := by
  unfold approx
  simp_rw [term_eq]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (basis_int _ _ _ _ _).const_mul _

private theorem approx_integral (μ : ProbabilityMeasure Plane) (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → ℝ) :
    (∫ x, approx d c x ∂(μ : Measure Plane)) =
      ∑ i, ∑ j, (c i j * (d.choose i : ℝ) * (d.choose j : ℝ)) *
        ∫ x, basis i j (d - i.val) (d - j.val) x ∂(μ : Measure Plane) := by
  unfold approx
  simp_rw [term_eq]
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ =>
    (basis_int _ _ _ _ _).const_mul _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun _ _ => (basis_int _ _ _ _ _).const_mul _)]
  simp_rw [integral_const_mul]

theorem approx_error (μ ν : ProbabilityMeasure Plane) (K d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → ℝ) (hc : ∀ i j, |c i j| ≤ 1) :
    |(∫ x, approx d c x ∂(ν : Measure Plane)) -
      (∫ x, approx d c x ∂(μ : Measure Plane))| ≤ 9 ^ d * certificate μ ν K := by
  rw [approx_integral, approx_integral, ← Finset.sum_sub_distrib]
  have he : (9 : ℝ) ^ d * certificate μ ν K =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        price d i * price d j * certificate μ ν K := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, price_sum]
    rw [← Finset.sum_mul, price_sum, ← mul_pow]
    norm_num
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [← mul_sub, abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
  have hb := basis_error μ ν K i j (d - i.val) (d - j.val)
  have ht : |c i j| * (d.choose i : ℝ) * (d.choose j : ℝ) ≤
      1 * (d.choose i : ℝ) * (d.choose j : ℝ) := by gcongr; exact hc _ _
  refine (mul_le_mul ht hb (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold price
  rw [pow_add]
  ring

/-- One coordinate of the Bernstein approximation. The free parameter
r can be chosen as 1/(2 sqrt d). -/
theorem mean_deviation {d : ℕ} (hd : d ≠ 0) (u : unitInterval) {r : ℝ} (hr : 0 < r) :
    (∑ i : Fin (d + 1), |(u : ℝ) - bernstein.z i| * bernstein d i u) ≤
      (r ^ 2 + 1 / (4 * (d : ℝ))) / (2 * r) := by
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  calc
    _ ≤ ∑ i : Fin (d + 1),
        (r ^ 2 * bernstein d i u + ((u : ℝ) - bernstein.z i) ^ 2 * bernstein d i u) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← add_mul, mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ bernstein_nonneg
      nlinarith only [sq_nonneg (|(u : ℝ) - bernstein.z i| - r),
        sq_abs ((u : ℝ) - bernstein.z i)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, bernstein.probability, mul_one,
        bernstein.variance hd]
      apply add_le_add le_rfl
      exact (div_le_div_of_nonneg_right (show (u : ℝ) * (1 - u) ≤ 1 / 4 by
        nlinarith [sq_nonneg ((u : ℝ) - 1/2)]) (Nat.cast_nonneg d)).trans_eq (by ring)

def variationCost (d : ℕ) (r : ℝ) : ℝ :=
  (r ^ 2 + 1 / (4 * (d : ℝ))) / (2 * r)

theorem approx_pointwise {d : ℕ} (hd : d ≠ 0) {r : ℝ} (hr : 0 < r)
    (x : Plane) (c : Fin (d + 1) → Fin (d + 1) → ℝ)
    {L f t : ℝ} (hL : 0 ≤ L)
    (hc : ∀ i j, |f - c i j| ≤ t +
      L * (|((pack x).1 : ℝ) - bernstein.z i| + |((pack x).2 : ℝ) - bernstein.z j|)) :
    |f - approx d c x| ≤ t + L * (2 * variationCost d r) := by
  let u := (pack x).1
  let v := (pack x).2
  have h (i : Fin (d + 1)) :
      |f - ∑ j, c i j * bernstein d j v| ≤
        t + L * (|(u : ℝ) - bernstein.z i| + variationCost d r) := by
    have he : f - ∑ j, c i j * bernstein d j v =
        ∑ j, (f - c i j) * bernstein d j v := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, bernstein.probability, mul_one]
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j : Fin (d + 1),
          ((t + L * |(u : ℝ) - bernstein.z i|) * bernstein d j v +
            L * (|(v : ℝ) - bernstein.z j| * bernstein d j v)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg bernstein_nonneg]
        exact (mul_le_mul_of_nonneg_right (hc i j) bernstein_nonneg).trans_eq (by
          dsimp [u, v]; ring)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, bernstein.probability, mul_one,
          ← Finset.mul_sum, mul_add L _ (variationCost _ _), ← add_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mean_deviation hd v hr) hL)
  let g := fun i => ∑ j, c i j * bernstein d j v
  have he : f - approx d c x = ∑ i, (f - g i) * bernstein d i u := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, bernstein.probability, mul_one]
    unfold approx g u v
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin (d + 1),
        ((t + L * variationCost d r) * bernstein d i u +
          L * (|(u : ℝ) - bernstein.z i| * bernstein d i u)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg bernstein_nonneg]
      exact (mul_le_mul_of_nonneg_right (h i) bernstein_nonneg).trans_eq (by ring)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, bernstein.probability, mul_one,
        ← Finset.mul_sum, two_mul, mul_add, ← add_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mean_deviation hd u hr) hL)

/-- A finite array of function values, with an integrated approximation
budget under each law, gives a certificate for a bounded test. -/
theorem approx_transfer (μ ν : ProbabilityMeasure Plane) (K d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → ℝ) (hc : ∀ i j, |c i j| ≤ 1)
    (f : Plane → ℝ) (A B : ℝ)
    (ha : |(∫ x, f x ∂(μ : Measure Plane)) - ∫ x, approx d c x ∂(μ : Measure Plane)| ≤ A)
    (hb : |(∫ x, f x ∂(ν : Measure Plane)) - ∫ x, approx d c x ∂(ν : Measure Plane)| ≤ B) :
    |(∫ x, f x ∂(ν : Measure Plane)) - ∫ x, f x ∂(μ : Measure Plane)| ≤
      9 ^ d * certificate μ ν K + A + B := by
  have h := approx_error μ ν K d c hc
  rw [abs_le] at ha hb h ⊢
  constructor <;> linarith

end RiemannResearch.Analysis.GapLaplace
