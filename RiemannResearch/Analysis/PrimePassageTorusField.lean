import RiemannResearch.Analysis.PrimePassageCellSensitivity
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The compact passage observation on the finite prime torus

Each of the first `3*n*m` primes supplies exactly one mesh cell. Reversing
the traversal order permutes its rows. At the prime phases of a real ordinate
this field is the previously defined restricted passage field. The sum of
individual chord lengths controls its uniform distance on compact endpoint sets.
-/

noncomputable section
open Set
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.Cells
open ActualInfinitePrimeTorus PrimeOrbitCosine PrimeTorusHaar

abbrev PhaseTorus (n m : ℕ) := Torus (firstPrimes (dimension n m))

private def firstPrime (d : ℕ) (k : Fin d) : firstPrimes d :=
  ⟨(orderedPrime k : ℕ), Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr k.isLt, rfl⟩⟩

private def firstPrimeEquiv (d : ℕ) : Fin d ≃ firstPrimes d :=
  Equiv.ofBijective (firstPrime d) (by
    constructor
    · intro i j h
      have hval := congrArg Subtype.val h
      apply Fin.ext
      exact Nat.nth_injective Nat.infinite_setOfPred_prime hval
    · intro p
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp p.property
      exact ⟨⟨k, Finset.mem_range.mp hk⟩, Subtype.ext he⟩)

private def orderEquiv (n : ℕ) (order : RowOrder) : Fin n ≃ Fin n where
  toFun := order.index
  invFun := order.index
  left_inv j := by cases order <;> simp [RowOrder.index]
  right_inv j := by cases order <;> simp [RowOrder.index]

/-- Row-major enumeration, with either traversal order, visits each prime once. -/
def cellPrimeEquiv (n m : ℕ) (order : RowOrder) :
    Fin n × Fin (3 * m) ≃ firstPrimes (dimension n m) :=
  ((Equiv.prodCongr (orderEquiv n order) (Equiv.refl _)).trans finProdFinEquiv).trans
    ((finCongr (show n * (3 * m) = dimension n m by unfold dimension; ring)).trans
      (firstPrimeEquiv _))

theorem cellPrimeEquiv_val {n m : ℕ} (order : RowOrder) (j : Fin n) (r : Fin (3 * m)) :
    ((cellPrimeEquiv n m order (j,r) : firstPrimes (dimension n m)) : ℕ) =
      (orderedPrime ((order.index j).val * (3 * m) + r.val) : ℕ) := by
  change (orderedPrime (r.val + (3 * m) * (order.index j).val) : ℕ) = _
  rw [Nat.mul_comm (3 * m), Nat.add_comm]

private def torusStep (n m : ℕ) (order : RowOrder) (x : PhaseTorus n m)
    (j : Fin n) (r : ℕ) : ℝ :=
  if hr : r < 3 * m then
    Real.sqrt 2 * (fourier 1 (x (cellPrimeEquiv n m order (j, ⟨r,hr⟩)))).re
  else 0

private def torusFieldFun (K : Set (ℝ × ℝ)) (n m : ℕ) (order : RowOrder)
    (x : PhaseTorus n m) : C(K, ℝ) := endpointField K m (torusStep n m order x)

private theorem torusFieldFun_dist_le (K : Set (ℝ × ℝ)) [CompactSpace K] {n : ℕ} (hn : 0 < n)
    (m : ℕ) (order : RowOrder) (x y : PhaseTorus n m) :
    dist (torusFieldFun K n m order x) (torusFieldFun K n m order y) ≤
      (Real.sqrt 2 * (n:ℝ)^(1/6:ℝ) / Real.sqrt m) *
        ∑ p : firstPrimes (dimension n m), ‖fourier 1 (x p) - fourier 1 (y p)‖ := by
  let g := fun p : firstPrimes (dimension n m) => ‖fourier 1 (x p)-fourier 1 (y p)‖
  let E := cellPrimeEquiv n m order
  have hsum :
      (∑ j : Fin n, ∑ r ∈ Finset.range (3 * m),
        |torusStep n m order x j r - torusStep n m order y j r|)
        ≤ Real.sqrt 2 * ∑ p, g p := by
    calc
      _ = ∑ j : Fin n, ∑ r : Fin (3 * m),
          |torusStep n m order x j r.val - torusStep n m order y j r.val| := by
        apply Finset.sum_congr rfl
        intro j _
        exact (Fin.sum_univ_eq_sum_range _ _).symm
      _ ≤ ∑ j : Fin n, ∑ r : Fin (3 * m), Real.sqrt 2 * g (E (j,r)) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro r _
        simp only [torusStep, dif_pos r.isLt, ← mul_sub, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm
          (fourier 1 (x (E (j,r))) - fourier 1 (y (E (j,r))))) (Real.sqrt_nonneg _)
      _ = ∑ a : Fin n × Fin (3 * m), Real.sqrt 2 * g (E a) :=
        (Fintype.sum_prod_type (fun a : Fin n × Fin (3 * m) => Real.sqrt 2 * g (E a))).symm
      _ = Real.sqrt 2 * ∑ p, g p :=
        (E.sum_comp (fun p => Real.sqrt 2 * g p)).trans (Finset.mul_sum ..).symm
  apply (endpointField_dist_le K hn m (torusStep n m order x) (torusStep n m order y)).trans
  calc
    _ ≤ (n:ℝ)^(1/6:ℝ) * ((Real.sqrt 2 * ∑ p, g p) / Real.sqrt m) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by dsimp [g]; ring

private theorem continuous_torusFieldFun (K : Set (ℝ × ℝ)) [CompactSpace K]
    (n m : ℕ) (order : RowOrder) : Continuous (torusFieldFun K n m order) := by
  by_cases hn : 0 < n
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    let c := Real.sqrt 2 * (n:ℝ)^(1/6:ℝ) / Real.sqrt m
    let h := fun y : PhaseTorus n m =>
      c * ∑ p : firstPrimes (dimension n m), ‖fourier 1 (y p) - fourier 1 (x p)‖
    have hc : Continuous h := by
      apply continuous_const.mul
      apply continuous_finsetSum
      intro p _
      exact (((fourier (T := (1:ℝ)) 1).continuous.comp (continuous_apply p)).sub
        continuous_const).norm
    have hlim : Filter.Tendsto h (𝓝 x) (𝓝 0) := by
      have hx : h x = 0 := by simp [h]
      rw [← hx]
      exact hc.continuousAt
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
      (Filter.Eventually.of_forall fun y => torusFieldFun_dist_le K hn m order y x) hlim
  · have hn0 : n = 0 := by omega
    subst n
    have he : torusFieldFun K 0 m order = (fun _ => (0 : C(K,ℝ))) := by
      funext x
      ext z
      simp [torusFieldFun, endpointField, Real.zero_rpow (by norm_num : (1/6:ℝ) ≠ 0)]
    rw [he]
    exact continuous_const

/-- A continuous field observation on the product torus underlying the Haar comparison. -/
def torusField (K : Set (ℝ × ℝ)) [CompactSpace K] (n m : ℕ) (order : RowOrder) :
    C(PhaseTorus n m, C(K, ℝ)) :=
  ⟨torusFieldFun K n m order, continuous_torusFieldFun K n m order⟩

private theorem torusStep_primeOrbit {n m : ℕ} (order : RowOrder) (γ : ℝ)
    (j : Fin n) (r : ℕ) (hr : r < 3 * m) :
    torusStep n m order (primeOrbit _ γ) j r = primeStep m (order.index j) r γ := by
  have hcos (t : ℝ) : (Complex.exp (Complex.I * (t:ℂ))).re = Real.cos t := by
    simp only [Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
      Real.exp_zero, mul_zero, zero_add]
  simp only [torusStep, dif_pos hr, primeOrbit, PrimePhaseTorus.fourier_primePhase,
    Int.cast_one, one_mul, cellPrimeEquiv_val, hcos, primeStep]
  rw [mul_comm (Real.log _) γ]

/-- Evaluating the finite-torus observation at an ordinate recovers the same
row ordering, physical mesh and centered endpoint field as actual zero sampling. -/
theorem torusField_primeOrbit (K : Set (ℝ × ℝ)) [CompactSpace K]
    (n m : ℕ) (order : RowOrder) (γ : ℝ) :
    torusField K n m order (primeOrbit _ γ) = restrictedField K n m γ order := by
  rw [← endpointField_actual K n m γ order]
  have he : row m (torusStep n m order (primeOrbit _ γ)) =
      row m (fun j : Fin n => fun r => primeStep m (order.index j) r γ) := by
    funext j t
    unfold row
    congr 1
    exact Finset.sum_congr rfl fun r hr => by
      rw [torusStep_primeOrbit order γ j r (Finset.mem_range.mp hr)]
  ext z
  change (n : ℝ)^(1/6 : ℝ) * (passage (row _ _) _ _ - _ - _) =
    (n : ℝ)^(1/6 : ℝ) * (passage (row _ _) _ _ - _ - _)
  rw [he]

/-- Global uniform-field bound. Every physical prime contributes once;
its coefficient is independent of the row ordering and endpoints. -/
theorem torusField_dist_le (K : Set (ℝ × ℝ)) [CompactSpace K] {n : ℕ} (hn : 0 < n)
    (m : ℕ) (order : RowOrder) (x y : PhaseTorus n m) :
    dist (torusField K n m order x) (torusField K n m order y) ≤
      (Real.sqrt 2 * (n:ℝ)^(1/6:ℝ) / Real.sqrt m) *
        ∑ p : firstPrimes (dimension n m), ‖fourier 1 (x p) - fourier 1 (y p)‖ :=
  torusFieldFun_dist_le K hn m order x y

end RiemannResearch.Analysis.PrimePhasePassage.Cells
