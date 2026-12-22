import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Root sensitivity of the unified prime-ordinate mark

Compare two root deletions before clipping. The common ordinate sum cancels
in each difference. The remaining rows cost at most the number of surviving
labels, including analytic copies at equal ordinates. The result applies
to the actual prefix statistic in UnifiedPrimeOrdinate with no prime-count
or limiting hypothesis.
-/

noncomputable section
open Zeta23 Finset

namespace RiemannResearch.Analysis.MarkedRootVariation
open ActualZeroOrdinate CalibratedTwins UnifiedPrimeOrdinate

variable {T : ℝ}

def amplitude (T : ℝ) (n : ℕ) : ℝ := |coeff n / T|

def budget (X : ℕ) (T : ℝ) : ℝ :=
  4 * ((Ncount 0 T - 1 : ℕ) : ℝ) *
    ∑ n ∈ sites X, amplitude T n * amplitude T (n+2)

open scoped Classical in
theorem erased_row (i : Copies T) (n : ℕ) :
    row T (copyOrdinate T i) n = coeff n / T *
      ∑ j ∈ univ.erase i, Real.cos (copyOrdinate T j * Real.log n) := by
  have h : (ordinateSum T (Real.log n)).re =
      ∑ j : Copies T, Real.cos (copyOrdinate T j * Real.log n) := by
    generalize Real.log (n : ℝ) = u
    rw [ordinateSum, sum_eq_copies, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp [copyOrdinate, ZeroOrdinate.phase, Complex.exp_re, mul_comm]
  rw [row, Complex.div_ofReal_re, h, mul_comm (Real.log n),
    ← sum_erase_add _ _ (mem_univ i), coeff]
  ring

theorem row_bound (i : Copies T) (n : ℕ) :
    |row T (copyOrdinate T i) n| ≤
      amplitude T n * ((Ncount 0 T - 1 : ℕ) : ℝ) := by
  classical
  rw [erased_row, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  have h := sum_le_sum (s := univ.erase i) (fun j _ =>
    Real.abs_cos_le_one (copyOrdinate T j * Real.log n))
  simpa only [sum_const, card_erase_of_mem (mem_univ i), card_univ, card_copies,
    nsmul_eq_mul, mul_one] using h

theorem row_difference (i j : Copies T) (n : ℕ) :
    row T (copyOrdinate T i) n - row T (copyOrdinate T j) n =
      coeff n / T * (Real.cos (Real.log n * copyOrdinate T j) -
        Real.cos (Real.log n * copyOrdinate T i)) := by
  unfold row coeff
  ring

theorem row_variation (i j : Copies T) (n : ℕ) :
    |row T (copyOrdinate T i) n - row T (copyOrdinate T j) n| ≤ amplitude T n * 2 := by
  rw [row_difference, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_sub _ _).trans (by
    linarith [Real.abs_cos_le_one (Real.log n * copyOrdinate T i),
      Real.abs_cos_le_one (Real.log n * copyOrdinate T j)])

theorem signed_difference (X : ℕ) (i j : Copies T) :
    let r := row T (copyOrdinate T i)
    let s := row T (copyOrdinate T j)
    score (sites X) r - score (sites X) s =
      ∑ n ∈ sites X, ((r n - s n) * r (n+2) + s n * (r (n+2) - s (n+2))) := by
  dsimp only
  rw [score, score, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem score_variation (X : ℕ) (i j : Copies T) :
    |score (sites X) (row T (copyOrdinate T i)) -
      score (sites X) (row T (copyOrdinate T j))| ≤ budget X T := by
  rw [signed_difference, budget, Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro n _
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul (row_variation i j n) (row_bound i (n+2))
      (abs_nonneg _) (by unfold amplitude; positivity))
    (mul_le_mul (row_bound j n) (row_variation i j (n+2))
      (abs_nonneg _) (by unfold amplitude; positivity))).trans ?_
  exact le_of_eq (by ring)

private theorem clip_le {x y b : ℝ} (hb : 0 ≤ b) (h : x - y ≤ b) :
    min 1 (max 0 x) - min 1 (max 0 y) ≤ b := by
  have h₁ : min 1 (max 0 x) ≤ (1 : ℝ) := min_le_left _ _
  have h₂ : min 1 (max 0 x) ≤ max 0 x := min_le_right _ _
  have h₃ : max 0 x ≤ max 0 y + b :=
    max_le (add_nonneg (le_max_left _ _) hb) (by linarith [le_max_right (0:ℝ) y])
  rcases le_total 1 (max 0 y) with hy | hy
  · rw [min_eq_left hy]
    linarith
  · rw [min_eq_right hy]
    linarith

theorem weight_variation (X : ℕ) (i j : Copies T) :
    weight X T i - weight X T j ≤ budget X T := by
  have h := score_variation X i j
  exact clip_le ((abs_nonneg _).trans h) ((le_abs_self _).trans h)

theorem root_centered (X : ℕ) (hn : 0 < Ncount 0 T) (i : Copies T) :
    |weight X T i - mass X T| ≤ budget X T := by
  have h := mass_bounds (X := X) (a := weight X T i - budget X T)
    (b := weight X T i + budget X T) hn (fun j =>
      ⟨by linarith [weight_variation X i j], by linarith [weight_variation X j i]⟩)
  exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩

theorem covariance_identity (X : ℕ) (p : Probe) (T : ℝ) :
    marked X p T - mass X T * bulk p T =
      (∑ v ∈ tuples p T, (weight X T (v 0) - mass X T) * test p T v) / Ncount 0 T := by
  unfold marked bulk
  rw [← mul_div_assoc, mul_sum, ← sub_div, ← sum_sub_distrib]
  simp only [sub_mul]

theorem covariance_bound (X : ℕ) (p : Probe) (hn : 0 < Ncount 0 T) :
    |marked X p T - mass X T * bulk p T| ≤ budget X T * bulk p T := by
  rw [covariance_identity, abs_div,
    abs_of_nonneg (show 0 ≤ (Ncount 0 T : ℝ) from Nat.cast_nonneg _), bulk,
    ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro v _
  have hv : 0 ≤ test p T v := p.positive _
  rw [abs_mul, abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_right (root_centered X hn (v 0)) hv

/--
info: 'RiemannResearch.Analysis.MarkedRootVariation.erased_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms erased_row

/--
info: 'RiemannResearch.Analysis.MarkedRootVariation.row_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms row_bound

/--
info: 'RiemannResearch.Analysis.MarkedRootVariation.row_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms row_difference

/--
info: 'RiemannResearch.Analysis.MarkedRootVariation.row_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms row_variation

/--
info: 'RiemannResearch.Analysis.MarkedRootVariation.signed_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_difference

/--
info: 'RiemannResearch.Analysis.MarkedRootVariation.score_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms score_variation

/--
info: 'RiemannResearch.Analysis.MarkedRootVariation.weight_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weight_variation

/--
info: 'RiemannResearch.Analysis.MarkedRootVariation.root_centered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms root_centered

/--
info: 'RiemannResearch.Analysis.MarkedRootVariation.covariance_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms covariance_identity

/--
info: 'RiemannResearch.Analysis.MarkedRootVariation.covariance_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms covariance_bound

end RiemannResearch.Analysis.MarkedRootVariation
