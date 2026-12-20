import RiemannResearch.Analysis.FZShiftBalance
import RiemannResearch.Analysis.FZEdgeTiles
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZCappedResonance
import RiemannResearch.Analysis.BandSpectral
import RiemannResearch.Analysis.FZTentLower
import Mathlib.Tactic

/-!
# Exact sums of adjacent translated tests

Only the two halves at the endpoints survive the telescoping sum.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap
open OrdinateCollisionCertificate DyadicAnchoredSinePairs

def testRow (T r a : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, shiftedPairs T r (a+j*r)

theorem testRow_add (T r a : ℝ) (n k : ℕ) :
    testRow T r a (n+k) = testRow T r a n + testRow T r (a+n*r) k := by
  unfold testRow
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_add,add_mul,← add_assoc]

theorem testRow_exact (T a : ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    2*r*testRow T r a n + rising T r (a+n*r) =
      (∫ x in a..a+n*r, foldedZeroPower T x) + rising T r a := by
  induction n with
  | zero => simp [testRow]
  | succ n ih =>
    have h := triangle_split T (a+n*r) hr
    rw [highTriangle_exact _ _ hr] at h
    unfold testRow at ih ⊢
    rw [Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul,← add_assoc a,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((folded_continuous T).intervalIntegrable a (a+n*r))
        ((folded_continuous T).intervalIntegrable (a+n*r) (a+n*r+r)),tile_exact _ _ hr]
    linarith only [ih,h]

private theorem end_nonneg {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (a : ℝ) :
    0 ≤ rising T r a ∧ 0 ≤ falling T r a := by
  constructor
  · apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    have hrx : -1 ≤ (x-a)/r := (le_div_iff₀ hr).mpr (by linarith [hx.1])
    exact mul_nonneg (by linarith only [hrx] : 0 ≤ 1+(x-a)/r)
      (folded_positive ht _)
  apply intervalIntegral.integral_nonneg (by linarith)
  intro x hx
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one hr).mpr (by linarith [hx.2])))
    (folded_positive ht _)

theorem testRow_cover {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (a : ℝ) (n : ℕ) :
    (∫ x in a..a + n * r, foldedZeroPower T x) ≤ 2 * r * testRow T r a (n + 1) := by
  have h := triangle_split T (a+n*r) hr
  rw [highTriangle_exact _ _ hr] at h
  have he := testRow_exact T a hr n
  unfold testRow at he ⊢
  rw [Finset.sum_range_succ]
  linarith only [h,he,(end_nonneg ht hr a).1,(end_nonneg ht hr (a+n*r)).2]

theorem testRow_inside {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (a : ℝ) (n : ℕ) :
    2*r*testRow T r a n ≤ ∫ x in a-r..a+n*r, foldedZeroPower T x := by
  have h := tile_exact T (a-r) hr
  rw [sub_add_cancel] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((folded_continuous T).intervalIntegrable (a - r) a)
    ((folded_continuous T).intervalIntegrable a (a + n * r)),h]
  linarith only [testRow_exact T a hr n,(end_nonneg ht hr (a-r)).2,
    (end_nonneg ht hr (a + n * r)).1]

theorem testRow_shift {T r : ℝ} (ht : 1 < T) (hr : 0 < r)
    (a : ℝ) (n k : ℕ) {B : ℝ} (hB : ∀ x, 2 * testRow T r x k ≤ B) :
    |2*testRow T r a n - (testRow T r (a+k*r) n + testRow T r (a-k*r) n)| ≤ B := by
  have hn (x : ℝ) : 0 ≤ testRow T r x k :=
    Finset.sum_nonneg fun _ _ => shifted_nonneg ht hr _
  have h (x : ℝ) :
      |testRow T r x n - testRow T r (x+k*r) n| ≤ B/2 := by
    have hx := testRow_add T r x n k
    rw [Nat.add_comm,testRow_add] at hx
    exact abs_le.mpr ⟨by linarith only [hx,hB (x+n*r),hn x],
      by linarith only [hx,hB x,hn (x+n*r)]⟩
  have h' := h (a-k*r)
  rw [sub_add_cancel,abs_sub_comm] at h'
  rw [show ∀ b c d : ℝ, 2*b-(c+d) = (b-c)+(b-d) from fun _ _ _ => by ring]
  exact (abs_add_le _ _).trans (by linarith only [h a,h'])

/-- info: 'RiemannResearch.Analysis.AnnularPairs.testRow_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms testRow_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.testRow_shift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms testRow_shift

end RiemannResearch.Analysis.AnnularPairs
