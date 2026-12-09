import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive spectral moments and finite resolvent traces

For an atomic measure with nodes `a` and masses `w`, we prove the shifted
Hankel quadratic-form identity, the two-by-two determinant identity, and a
finite resolvent difference formula. The choice `w = a`, `a j = λ j ^ (−2)`
represents a positive finite spectrum, with one index per occurrence.

The Hankel positivity criterion for Stieltjes moment sequences is discussed
by K. Schmüdgen, *Ten Lectures on the Moment Problem*, Theorem 1.15,
arXiv:2008.12698. Here we prove the
finite atomic identities directly; no infinite moment or zeta identification
is an assumption or conclusion.
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PositiveSpectralMoments

variable {ι : Type*}

/-- The raw moment of a finite atomic measure. Nodes and masses need not be distinct. -/
def moment (s : Finset ι) (w a : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ s, w j * a j ^ n

/-- Exact Gram identity for any finite family of monomials and any shift. -/
theorem hankel_quadraticForm_eq (s : Finset ι) (w a : ι → ℝ)
    (I : Finset ℕ) (c : ℕ → ℝ) (r : ℕ) :
    (∑ i ∈ I, ∑ j ∈ I, c i * c j * moment s w a (i + j + r)) =
      ∑ l ∈ s, (w l * a l ^ r) * (∑ i ∈ I, c i * a l ^ i) ^ 2 := by
  classical
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ l ∈ s,
        (w l * a l ^ r) * (c i * a l ^ i) * (c j * a l ^ j) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [moment, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          simp only [pow_add]
          ring
    _ = ∑ i ∈ I, ∑ l ∈ s, ∑ j ∈ I,
        (w l * a l ^ r) * (c i * a l ^ i) * (c j * a l ^ j) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Finset.sum_comm
    _ = ∑ l ∈ s, ∑ i ∈ I, ∑ j ∈ I,
        (w l * a l ^ r) * (c i * a l ^ i) * (c j * a l ^ j) := Finset.sum_comm
    _ = _ := by
          apply Finset.sum_congr rfl
          intro l hl
          calc
            _ = ∑ i ∈ I, ((w l * a l ^ r) * (c i * a l ^ i)) *
                (∑ j ∈ I, c j * a l ^ j) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [Finset.mul_sum]
            _ = _ := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
                  ring

/-- Every shifted Hankel form of a nonnegative atomic measure on the
nonnegative half-line is positive semidefinite in the quadratic-form sense. -/
theorem hankel_quadraticForm_nonneg (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (ha : ∀ j ∈ s, 0 ≤ a j)
    (I : Finset ℕ) (c : ℕ → ℝ) (r : ℕ) :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, c i * c j * moment s w a (i + j + r) := by
  rw [hankel_quadraticForm_eq]
  exact Finset.sum_nonneg fun l hl =>
    mul_nonneg (mul_nonneg (hw l hl) (pow_nonneg (ha l hl) _)) (sq_nonneg _)

/-- Pointwise limits of moments preserve every fixed finite shifted Hankel
inequality. Only the finitely many entries in the displayed form are summed. -/
theorem hankel_nonneg_of_tendsto (mN : ℕ → ℕ → ℝ) (m : ℕ → ℝ)
    (hm : ∀ k, Tendsto (fun N => mN N k) atTop (𝓝 (m k)))
    (I : Finset ℕ) (c : ℕ → ℝ) (r : ℕ)
    (hN : ∀ N, 0 ≤ ∑ i ∈ I, ∑ j ∈ I, c i * c j * mN N (i + j + r)) :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, c i * c j * m (i + j + r) := by
  have hQ : Tendsto
      (fun N => ∑ i ∈ I, ∑ j ∈ I, c i * c j * mN N (i + j + r)) atTop
      (𝓝 (∑ i ∈ I, ∑ j ∈ I, c i * c j * m (i + j + r))) := by
    apply tendsto_finsetSum I
    intro i hi
    apply tendsto_finsetSum I
    intro j hj
    exact tendsto_const_nhds.mul (hm (i + j + r))
  exact ge_of_tendsto' hQ hN

/-- The atomic nodes, masses, and number of atoms may change at every stage.
Convergence of each moment to the claimed sequence is an explicit hypothesis. -/
theorem hankel_nonneg_of_atomic_approximation
    (s : ℕ → Finset ι) (w a : ℕ → ι → ℝ) (m : ℕ → ℝ)
    (hw : ∀ N, ∀ j ∈ s N, 0 ≤ w N j) (ha : ∀ N, ∀ j ∈ s N, 0 ≤ a N j)
    (hm : ∀ k, Tendsto (fun N => moment (s N) (w N) (a N) k) atTop (𝓝 (m k)))
    (I : Finset ℕ) (c : ℕ → ℝ) (r : ℕ) :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, c i * c j * m (i + j + r) := by
  exact hankel_nonneg_of_tendsto (fun N => moment (s N) (w N) (a N)) m hm I c r
    (fun N => hankel_quadraticForm_nonneg (s N) (w N) (a N) (hw N) (ha N) I c r)

private theorem double_monomial (s : Finset ι) (w a : ι → ℝ) (p q : ℕ) :
    (∑ i ∈ s, ∑ j ∈ s, (w i * a i ^ p) * (w j * a j ^ q)) =
      moment s w a p * moment s w a q := by
  unfold moment
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]

/-- Weighted variance identity with no division by the total mass. -/
theorem twice_hankel_det_two (s : Finset ι) (w a : ι → ℝ) :
    2 * (moment s w a 0 * moment s w a 2 - (moment s w a 1) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i - a j) ^ 2 := by
  symm
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s,
        (((w i * a i ^ 2) * (w j * a j ^ 0) + (w i * a i ^ 0) * (w j * a j ^ 2)) -
         ((w i * a i ^ 1) * (w j * a j ^ 1) + (w i * a i ^ 1) * (w j * a j ^ 1))) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = _ := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, double_monomial]
          ring

/-- The determinant of the first two-by-two Hankel matrix is nonnegative,
even when the spectral nodes have either sign. -/
theorem hankel_det_two_nonneg (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) :
    0 ≤ moment s w a 0 * moment s w a 2 - (moment s w a 1) ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i hi =>
      Finset.sum_nonneg fun j hj => mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  linarith only [twice_hankel_det_two s w a, h]

/-- Stieltjes transform in the parameter of the squared spectrum.
Choosing the masses equal to the nodes gives the finite resolvent trace. -/
def resolvent (s : Finset ι) (w a : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ s, w j / (1 + x * a j)

theorem resolvent_nonneg (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (ha : ∀ j ∈ s, 0 ≤ a j) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ resolvent s w a x := by
  unfold resolvent
  exact Finset.sum_nonneg fun j hj =>
    div_nonneg (hw j hj) (add_nonneg zero_le_one (mul_nonneg hx (ha j hj)))

/-- The exact divided-difference identity, valid even when the arguments coincide. -/
theorem resolvent_sub (s : Finset ι) (w a : ι → ℝ)
    (x y : ℝ) (hx : ∀ j ∈ s, 1 + x * a j ≠ 0)
    (hy : ∀ j ∈ s, 1 + y * a j ≠ 0) :
    resolvent s w a x - resolvent s w a y =
      (y - x) * ∑ j ∈ s, w j * a j / ((1 + x * a j) * (1 + y * a j)) := by
  unfold resolvent
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [div_sub_div (w j) (w j) (hx j hj) (hy j hj)]
  have hnum : w j * (1 + y * a j) - (1 + x * a j) * w j =
      (y - x) * (w j * a j) := by ring
  rw [hnum, mul_div_assoc]

theorem resolvent_antitoneOn (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (ha : ∀ j ∈ s, 0 ≤ a j) :
    AntitoneOn (resolvent s w a) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold resolvent
  apply Finset.sum_le_sum
  intro j hj
  have hd : 0 < 1 + x * a j := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx (ha j hj))
  exact div_le_div_of_nonneg_left (hw j hj) hd (by
    linarith only [mul_le_mul_of_nonneg_right hxy (ha j hj)])

private theorem hasDerivAt_resolvent_term (w a x : ℝ) (h : 1 + x * a ≠ 0) :
    HasDerivAt (fun t : ℝ => w / (1 + t * a)) (-(w * a) / (1 + x * a)^2) x := by
  have hd : HasDerivAt (fun t : ℝ => 1 + t * a) a x := by
    simpa using (((hasDerivAt_id x).mul_const a).const_add (1 : ℝ))
  convert (hasDerivAt_const x w).div hd h using 1 <;> first | rfl | simp

/-- The squared-denominator formula for the first derivative of the finite trace. -/
theorem hasDerivAt_resolvent (s : Finset ι) (w a : ι → ℝ) (x : ℝ)
    (h : ∀ j ∈ s, 1 + x * a j ≠ 0) :
    HasDerivAt (resolvent s w a)
      (∑ j ∈ s, -(w j * a j) / (1 + x * a j)^2) x := by
  classical
  unfold resolvent
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simpa using (hasDerivAt_const x (0 : ℝ))
  | @insert j s hj ih =>
    intro h
    have ht := hasDerivAt_resolvent_term (w j) (a j) x (h j (Finset.mem_insert_self _ _))
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    convert ht.add hs using 1 <;> first
      | rfl
      | (funext t; simp [Finset.sum_insert, hj, Pi.add_apply])
      | simp [Finset.sum_insert, hj, Pi.add_apply]

end RiemannResearch.Analysis.PositiveSpectralMoments
