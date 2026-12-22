import RiemannResearch.Analysis.MarkedRootVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The half-mass test for the deleted prime pair mark

Average before clipping. The two cross terms remove the full score twice.
The identical-label correction contains both the sum and the difference
of the two frequencies. Small oscillation makes the strict half-mass test
exact even if some scores are clipped.
-/

noncomputable section
open Zeta23 Finset

namespace RiemannResearch.Analysis.MarkedHalfMass
open ActualZeroOrdinate CalibratedTwins UnifiedPrimeOrdinate

variable {T : ℝ}

def waveRe (T u : ℝ) : ℝ := (ordinateSum T u).re

def fullRow (T : ℝ) (n : ℕ) : ℝ := coeff n / T * waveRe T (Real.log n)

def removed (T : ℝ) (i : Copies T) (n : ℕ) : ℝ :=
  coeff n / T * Real.cos (copyOrdinate T i * Real.log n)

def contact (T : ℝ) (n : ℕ) : ℝ :=
  (coeff n / T) * (coeff (n+2) / T) *
    ((waveRe T (Real.log (n+2 : ℕ) - Real.log n) +
      waveRe T (Real.log (n+2 : ℕ) + Real.log n)) / 2)

theorem trace_copies (T u : ℝ) :
    waveRe T u = ∑ i : Copies T, Real.cos (copyOrdinate T i * u) := by
  rw [waveRe, ordinateSum, sum_eq_copies, Complex.re_sum]
  apply sum_congr rfl
  intro c _
  simp [copyOrdinate, ZeroOrdinate.phase, Complex.exp_re, mul_comm]

theorem row_split (i : Copies T) (n : ℕ) :
    row T (copyOrdinate T i) n = fullRow T n - removed T i n := by
  rw [row, Complex.div_ofReal_re, fullRow, removed, waveRe, coeff, mul_comm (Real.log n)]
  ring

private theorem removed_sum (T : ℝ) (n : ℕ) :
    (∑ i : Copies T, removed T i n) = fullRow T n := by
  rw [fullRow, trace_copies, Finset.mul_sum]
  rfl

theorem contact_exact (T : ℝ) (n : ℕ) :
    (∑ i : Copies T, removed T i n * removed T i (n+2)) = contact T n := by
  rw [contact, trace_copies, trace_copies, ← sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [removed, mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  ring

theorem site_total (T : ℝ) (n : ℕ) :
    (∑ i : Copies T, row T (copyOrdinate T i) n * row T (copyOrdinate T i) (n+2)) =
      ((Ncount 0 T : ℝ) - 2) * (fullRow T n * fullRow T (n+2)) + contact T n := by
  simp_rw [row_split]
  have expand (a b x y : ℝ) : (a - x) * (b - y) = a*b - a*y - x*b + x*y := by ring
  simp_rw [expand]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, card_univ,
    card_copies, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, removed_sum,
    removed_sum, contact_exact]
  ring

theorem score_total (X : ℕ) (T : ℝ) :
    (∑ i : Copies T, score (sites X) (row T (copyOrdinate T i))) =
      ((Ncount 0 T : ℝ) - 2) * score (sites X) (fullRow T) +
        ∑ n ∈ sites X, contact T n := by
  unfold score
  rw [sum_comm, Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => site_total T n

private theorem clip_test {ι : Type} [Fintype ι] (s : ι → ℝ)
    (h : ∀ i j, s i - s j ≤ 1/2) :
    (∑ _i : ι, (1/2 : ℝ)) < (∑ i, min 1 (max 0 (s i))) ↔
      (∑ _i : ι, (1/2 : ℝ)) < ∑ i, s i := by
  constructor
  · intro hclip
    by_cases hp : ∀ i, 0 ≤ s i
    · exact hclip.trans_le (sum_le_sum fun i _ => by
        rw [max_eq_right (hp i)]
        exact min_le_right _ _)
    obtain ⟨j, hj⟩ := not_forall.mp hp
    exact False.elim (hclip.not_ge (sum_le_sum fun i _ =>
      (min_le_right _ _).trans (max_le (by norm_num) (by linarith [h i j]))))
  · intro hraw
    by_cases hp : ∀ i, s i ≤ 1
    · exact hraw.trans_le (sum_le_sum fun i _ => le_min (hp i) (le_max_right _ _))
    obtain ⟨j, hj⟩ := not_forall.mp hp
    have high (i : ι) : 1/2 < min 1 (max 0 (s i)) :=
      lt_min (by norm_num) (lt_of_lt_of_le (show 1/2 < s i by linarith [h j i])
        (le_max_right 0 (s i)))
    exact sum_lt_sum (fun i _ => (high i).le) ⟨j, mem_univ j, high j⟩

/-- A test using only complete traces. No lower bound on the right is assumed. -/
theorem mass_half_iff (X : ℕ) (hn : 0 < Ncount 0 T)
    (hd : MarkedRootVariation.budget X T ≤ 1/2) :
    1/2 < mass X T ↔
      (Ncount 0 T : ℝ) / 2 < ((Ncount 0 T : ℝ) - 2) * score (sites X) (fullRow T) +
        ∑ n ∈ sites X, contact T n := by
  have hp : (0 : ℝ) < Ncount 0 T := by exact_mod_cast hn
  have e := clip_test (fun i : Copies T => score (sites X) (row T (copyOrdinate T i)))
    (fun i j => (le_abs_self _).trans ((MarkedRootVariation.score_variation X i j).trans hd))
  rw [sum_const, card_univ, card_copies, nsmul_eq_mul, score_total] at e
  rw [mass, lt_div_iff₀ hp, mul_comm (1/2 : ℝ),
    show (Ncount 0 T : ℝ) / 2 = (Ncount 0 T : ℝ) * (1/2) by ring]
  exact e

/--
info: 'RiemannResearch.Analysis.MarkedHalfMass.trace_copies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_copies

/--
info: 'RiemannResearch.Analysis.MarkedHalfMass.row_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms row_split

/--
info: 'RiemannResearch.Analysis.MarkedHalfMass.contact_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contact_exact

/--
info: 'RiemannResearch.Analysis.MarkedHalfMass.site_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms site_total

/--
info: 'RiemannResearch.Analysis.MarkedHalfMass.score_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms score_total

/--
info: 'RiemannResearch.Analysis.MarkedHalfMass.mass_half_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mass_half_iff

end RiemannResearch.Analysis.MarkedHalfMass
