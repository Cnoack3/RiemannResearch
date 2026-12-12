import RiemannResearch.Analysis.ReflectedPassageGrid
import RiemannResearch.Analysis.ReflectedPassageVariance
import RiemannResearch.Analysis.ReflectedPassagePressure
import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjacent partition sums and the tilted variance

A two by two Hankel determinant is an exact hyperbolic pair average.
Its normalization lies between one and 8(cosh(1/2)−1) times the variance.
Only adjacent integer partition sums are needed on the finite grid.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

private theorem hankel_sum {ι : Type*} [Fintype ι] (d : ι → ℝ) (t : ℝ) :
    (∑ i, ∑ j, Real.exp (t*d i) * Real.exp (t*d j) * (Real.cosh (d i - d j) - 1)) =
      (∑ i, Real.exp ((t-1)*d i)) * (∑ i, Real.exp ((t+1)*d i)) -
        (∑ i, Real.exp (t*d i))^2 := by
  have h (i j : ι) : Real.exp (t*d i) * Real.exp (t*d j) * (Real.cosh (d i-d j) - 1) =
      (Real.exp ((t+1)*d i) * Real.exp ((t-1)*d j) +
        Real.exp ((t-1)*d i) * Real.exp ((t+1)*d j))/2 -
      Real.exp (t*d i) * Real.exp (t*d j) := by
    have h₁ : Real.exp (t*d i) * Real.exp (t*d j) * Real.exp (d i-d j) =
        Real.exp ((t+1)*d i) * Real.exp ((t-1)*d j) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h₂ : Real.exp (t*d i) * Real.exp (t*d j) * Real.exp (-(d i-d j)) =
        Real.exp ((t-1)*d i) * Real.exp ((t+1)*d j) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [Real.cosh_eq, ← h₁, ← h₂]
    ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.sum_mul_sum]
  ring

private theorem variance_sum {ι : Type*} [Fintype ι] (w d : ι → ℝ) :
    (∑ i, ∑ j, w i * w j * ((d i - d j)^2 / 2)) =
      (∑ i, w i) * (∑ i, w i * d i * d i) - (∑ i, w i * d i)^2 := by
  have h (i j : ι) : w i * w j * ((d i - d j)^2 / 2) =
      (w i * d i * d i * w j + w i * (w j * d j * d j))/2 -
        (w i * d i) * (w j * d j) := by ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.sum_mul_sum]
  ring

/-- The complete normalized determinant, retaining the subtraction. -/
def edgeHankelGap (order : RowOrder) (n : ℕ) (T t : ℝ) : ℝ :=
  (edgePartition order n T (t-1) * edgePartition order n T (t+1) -
    edgePartition order n T t ^ 2) / edgePartition order n T t ^ 2

def edgePairAverage (order : RowOrder) (n : ℕ) (T t : ℝ) (f : ℝ → ℝ) : ℝ :=
  let d (c : Copies T) := passageDisplacement order n c.1.1
  (∑ i, ∑ j, Real.exp (t*d i) * Real.exp (t*d j) * f (d i-d j)) /
    edgePartition order n T t ^ 2

theorem edgeHankelGap_eq_pair (order : RowOrder) (n : ℕ) (T t : ℝ) :
    edgeHankelGap order n T t = edgePairAverage order n T t (fun z => Real.cosh z - 1) := by
  let d (c : Copies T) := passageDisplacement order n c.1.1
  exact congrArg (fun z : ℝ => z / edgePartition order n T t ^ 2) (hankel_sum d t).symm

theorem edgeTiltVariance_eq_pair (order : RowOrder) (n : ℕ) {T t : ℝ}
    (hN : 0 < Ncount 0 T) (ht : 0 ≤ t) :
    edgeTiltVariance order n T t = edgePairAverage order n T t (fun z => z^2/2) := by
  let d (c : Copies T) := passageDisplacement order n c.1.1
  let w (c : Copies T) := Real.exp (t*d c)
  let Z := edgePartition order n T t
  let A := ∑ c, w c * d c
  let B := ∑ c, w c * d c * d c
  have hZ : 0 < Z := (Nat.cast_pos.mpr hN : (0:ℝ) < Ncount 0 T).trans_le
    (count_le_edgePartition order n T ht)
  change B/Z - (A/Z)^2 = (∑ i, ∑ j, w i * w j * ((d i - d j)^2/2))/Z^2
  rw [variance_sum]
  change B/Z - (A/Z)^2 = (Z*B-A^2)/Z^2
  field_simp

/-- A uniform two-sided comparison at every nonnegative temperature. -/
theorem edgeHankelGap_sandwich (order : RowOrder) {n : ℕ} (hn : 0 < n) {T t : ℝ}
    (hN : 0 < Ncount 0 T) (ht : 0 ≤ t) :
    edgeTiltVariance order n T t ≤ edgeHankelGap order n T t ∧
    edgeHankelGap order n T t ≤ 8*(Real.cosh (1/2)-1) * edgeTiltVariance order n T t := by
  rw [edgeHankelGap_eq_pair, edgeTiltVariance_eq_pair order n hN ht]
  let d (c : Copies T) := passageDisplacement order n c.1.1
  have h (c : Copies T) : d c ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨passageDisplacement_nonneg _ _ _, (passageDisplacement_le order hn _).trans
      (displacement_lt_half c.1.2).le⟩
  constructor
  · unfold edgePairAverage
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (Real.sq_div_two_le_cosh_sub_one _) (by positivity)
  · unfold edgePairAverage
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hs : (d i - d j)^2 ≤ 1/4 := by
      have h₁ : 0 ≤ 1/2 - (d i-d j) := by linarith [(h i).2, (h j).1]
      have h₂ : 0 ≤ 1/2 + (d i-d j) := by linarith [(h i).1, (h j).2]
      nlinarith only [mul_nonneg h₁ h₂]
    have hc := Real.cosh_mul_sub_one_le_sharp 1 (d i-d j) hs
    rw [one_mul, abs_one] at hc
    apply (mul_le_mul_of_nonneg_left hc
      (show 0 ≤ Real.exp (t*d i) * Real.exp (t*d j) by positivity)).trans_eq
    change _ = 8*(Real.cosh (1/2)-1) *
      (Real.exp (t*d i) * Real.exp (t*d j) * ((d i-d j)^2/2))
    ring

theorem integer_hankel_iff_RH (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) (v : ℝ → ℝ) (r : ℝ)
    (hv : ∀ᶠ T : ℝ in atTop, 0 ≤ v T ∧ v T ≤ (4 / 3) * Real.log T + r * Real.sqrt (Real.log T)) :
    (∀ C : ℕ, 2 < C → ∃ᶠ T : ℝ in atTop, ∀ j : ℕ,
      ⌊v T⌋₊ ≤ j → (j : ℝ) < C * Real.log (Ncount 0 T) →
      (C : ℝ)^2 * Real.log (Ncount 0 T) * edgeHankelGap order (n T) T j ≤ 1) ↔
        RiemannHypothesis := by
  constructor
  · intro h
    apply (integer_variance_iff_RH order hn v r hv).mp
    intro C hC
    apply ((h C hC).and_eventually ((hn.eventually_gt_atTop 0).and eventually_count_pos)).mono
    rintro T ⟨hT,hi,hN⟩ j hlo hhi
    have hl : 0 ≤ Real.log (Ncount 0 T) := Real.log_nonneg (by exact_mod_cast hN)
    exact (mul_le_mul_of_nonneg_left (edgeHankelGap_sandwich order hi hN
      (Nat.cast_nonneg j)).1 (mul_nonneg (sq_nonneg _) hl)).trans (hT j hlo hhi)
  · intro h C _
    apply Eventually.frequently
    filter_upwards [hn.eventually_gt_atTop 0] with T hi j _ _
    have hz (c : Copies T) : passageDisplacement order (n T) c.1.1 = 0 :=
      le_antisymm (((passageDisplacement_le order hi _).trans
        (displacement_le_maximal c.1.2)).trans_eq (maximalDisplacement_eq_zero_iff_RH.mpr h))
        (passageDisplacement_nonneg _ _ _)
    rw [edgeHankelGap_eq_pair]
    simp only [edgePairAverage, hz, sub_self, Real.cosh_zero, mul_zero, Finset.sum_const_zero,
      zero_div]
    exact zero_le_one

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
