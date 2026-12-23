import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A harmonic energy bound for the prime phase Wiener sum

In each base-prime coordinate, use x j equal to the amplitude of
harmonic j + 1 after combining the signed coefficients of both marks.
The sums run through the actual prime-power cutoff in each coordinate.
The square identity also holds for arbitrary signed real inputs.

The application is to the support tail in the projected prime passage
comparison. A uniform bound on the weighted energy is a separate input.
-/

noncomputable section

namespace RiemannResearch.Analysis.PrimeWienerEnergy

def weight (j : ℕ) : ℝ := (j + 1 : ℝ) * (j + 2 : ℝ)

def mass (n : ℕ) (x : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range n, x j

def energy (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, weight j * (x j) ^ 2

private theorem inverse_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, 1 / weight j = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, weight]
    field_simp
    <;> ring

/-- Completion of squares with a free center, retaining the endpoint. -/
theorem square_identity (n : ℕ) (x : ℕ → ℝ) (a : ℝ) :
    energy n x - 2 * a * mass n x + a ^ 2 =
      a ^ 2 / ((n : ℝ) + 1) +
        ∑ j ∈ Finset.range n, (weight j * x j - a) ^ 2 / weight j := by
  have term (j : ℕ) : (weight j * x j - a) ^ 2 / weight j =
      weight j * (x j) ^ 2 - 2 * a * x j + a ^ 2 * (1 / weight j) := by
    have hw : 0 < weight j := by unfold weight; positivity
    field_simp
    <;> ring
  simp_rw [term]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, inverse_sum]
  unfold energy mass
  ring

theorem local_bound (n : ℕ) (x : ℕ → ℝ) : mass n x ^ 2 ≤ energy n x := by
  have h := square_identity n x (mass n x)
  have h0 : 0 ≤ ∑ j ∈ Finset.range n,
      (weight j * x j - mass n x) ^ 2 / weight j := by
    apply Finset.sum_nonneg
    intro j _
    unfold weight
    positivity
  nlinarith only [h, h0, show 0 ≤ mass n x ^ 2 / ((n : ℝ) + 1) by positivity]

private theorem exp_remainder {x d : ℝ} (hx : 0 ≤ x) (hd : x ≤ d) :
    Real.exp x - 1 ≤ x + Real.exp d * x ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have h1 : Real.exp x - 1 ≤ x * Real.exp x := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hx
  have h3 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) (sq_nonneg x)
  linarith

/-- Each label is counted once. The bound is uniform in the individual
harmonic cutoffs when the total weighted energy stays bounded. -/
theorem wiener_bound {ι : Type*} (s : Finset ι) (n : ι → ℕ) (x : ι → ℕ → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ mass (n i) (x i))
    {E : ℝ} (hE : (∑ i ∈ s, energy (n i) (x i)) ≤ E) :
    (∑ i ∈ s, (Real.exp (mass (n i) (x i)) - 1)) ≤
      Real.sqrt ((s.card : ℝ) * E) + Real.exp (Real.sqrt E) * E := by
  classical
  let f (i : ι) := mass (n i) (x i)
  have he : ∑ i ∈ s, f i ^ 2 ≤ E :=
    (Finset.sum_le_sum fun i _ => local_bound (n i) (x i)).trans hE
  have hd (i : ι) (hi : i ∈ s) : f i ≤ Real.sqrt E := by
    have hsq : f i ^ 2 ≤ E :=
      (Finset.single_le_sum (f := fun j => f j ^ 2) (fun j _ => sq_nonneg _) hi).trans he
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  have hs : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * E := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hl : (∑ i ∈ s, f i) ≤ Real.sqrt ((s.card : ℝ) * E) :=
    (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hs)
  refine (Finset.sum_le_sum fun i hi => exp_remainder (hx i hi) (hd i hi)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add hl (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)

/--
info: 'RiemannResearch.Analysis.PrimeWienerEnergy.square_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms square_identity

/--
info: 'RiemannResearch.Analysis.PrimeWienerEnergy.local_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_bound

/--
info: 'RiemannResearch.Analysis.PrimeWienerEnergy.wiener_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wiener_bound

end RiemannResearch.Analysis.PrimeWienerEnergy
