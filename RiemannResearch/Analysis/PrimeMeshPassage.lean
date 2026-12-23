import RiemannResearch.Analysis.PrimePhaseDirectedPassage
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Increment energy for directed passage

Monotone column functions assign a nonnegative amount of each column to
each successive row. The column total depends only on the two endpoints.
For the clipped ramps of primeRow this gives zero cost outside the interval
and avoids summing a separate uniform approximation error for each row.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage

variable {n : ℕ} {J : Type*} [Fintype J]

/-- Row with signed increments and common nondecreasing interpolation functions. -/
def meshRow (h : J → ℝ → ℝ) (x : Fin n → J → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∑ j, h j t * x i j

/-- The comparison weights vanish on cells outside the passage interval. -/
theorem mesh_passage_energy (hn : 0 < n) (h : J → ℝ → ℝ)
    (hc : ∀ j, Continuous (h j)) (hm : ∀ j, Monotone (h j))
    (x y : Fin n → J → ℝ) {a b : ℝ} (hab : a ≤ b) :
    |passage (meshRow h x) a b - passage (meshRow h y) a b| ≤
      Real.sqrt ((∑ j, (h j b - h j a)) *
        ∑ i, ∑ j, (h j b - h j a) * (x i j - y i j) ^ 2) := by
  let D : J → ℝ := fun j => h j b - h j a
  let E : ℝ := (∑ j, D j) * ∑ i, ∑ j, D j * (x i j - y i j) ^ 2
  have rows (z : Fin n → J → ℝ) (i : Fin n) : Continuous (meshRow h z i) := by
    unfold meshRow
    fun_prop (disch := apply hc)
  have bound (s : Fin (n + 1) → unitInterval) (hs : s ∈ cuts n) :
      |score (meshRow h x) a b s - score (meshRow h y) a b s| ≤ Real.sqrt E := by
    obtain ⟨hz, hl, hmono⟩ := hs
    let t := fun i => cutTime a b (s i)
    have ht : Monotone t := by
      intro i j hij
      exact add_le_add (le_refl a) (mul_le_mul_of_nonneg_left
        (show (s i : ℝ) ≤ (s j : ℝ) from hmono hij) (sub_nonneg.mpr hab))
    have ta : t 0 = a := by simp [t, cutTime, hz]
    have tb : t (Fin.last n) = b := by simp [t, cutTime, hl]
    let w (i : Fin n) (j : J) := h j (t i.succ) - h j (t i.castSucc)
    have wn (i : Fin n) (j : J) : 0 ≤ w i j :=
      sub_nonneg.mpr (hm j (ht Fin.castSucc_lt_succ.le))
    have col (j : J) : ∑ i, w i j = D j := by
      let f := fun i => h j (t i)
      have he := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
      change ∑ i : Fin n, (f i.succ - f i.castSucc) = D j
      rw [Finset.sum_sub_distrib]
      have h0 : f 0 = h j a := by simp [f, ta]
      have h1 : f (Fin.last n) = h j b := by simp [f, tb]
      unfold D
      linarith only [he, h0, h1]
    have wh (i : Fin n) (j : J) : w i j ≤ D j := by
      rw [← col j]
      exact Finset.single_le_sum (f := fun k => w k j) (fun k _ => wn k j)
        (Finset.mem_univ i)
    let u := fun p : Fin n × J => Real.sqrt (w p.1 p.2)
    let v := fun p : Fin n × J => u p * (x p.1 p.2 - y p.1 p.2)
    have us (i : Fin n) (j : J) : u (i,j) ^ 2 = w i j := Real.sq_sqrt (wn i j)
    have mass : ∑ p, u p ^ 2 = ∑ j, D j := by
      rw [Fintype.sum_prod_type]
      simp only [us]
      rw [Finset.sum_comm]
      simp only [col]
    have cost : ∑ p, v p ^ 2 ≤ ∑ i, ∑ j, D j * (x i j - y i j) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      change (u (i,j) * (x i j - y i j)) ^ 2 ≤ _
      rw [mul_pow, us]
      exact mul_le_mul_of_nonneg_right (wh i j) (sq_nonneg _)
    have diff : score (meshRow h x) a b s - score (meshRow h y) a b s =
        ∑ p, u p * v p := by
      rw [Fintype.sum_prod_type]
      unfold score
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [meshRow, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = u (i,j) * (u (i,j) * (x i j - y i j))
      rw [← mul_assoc, ← sq, us]
      dsimp [w, t]
      ring
    rw [diff, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v).trans ?_
    unfold E
    rw [← mass]
    exact mul_le_mul_of_nonneg_left cost (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨s, hs, hx, mx⟩ := exists_max_score hn _ (rows x) a b
  obtain ⟨t, ht, hy, my⟩ := exists_max_score hn _ (rows y) a b
  change |passage (meshRow h x) a b - passage (meshRow h y) a b| ≤ Real.sqrt E
  rw [hx, hy, abs_le]
  constructor <;> linarith only [(abs_le.mp (bound s hs)).2, (abs_le.mp (bound t ht)).1,
    mx t ht, my s hs]

/--
info: 'RiemannResearch.Analysis.PrimePhasePassage.mesh_passage_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mesh_passage_energy

end RiemannResearch.Analysis.PrimePhasePassage
