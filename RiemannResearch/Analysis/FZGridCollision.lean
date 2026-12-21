import RiemannResearch.Analysis.FZDyadicCertificate
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.FZShiftLags
import RiemannResearch.Analysis.CosineAutocorrelation
import RiemannResearch.Analysis.DyadicCosineScore
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import Mathlib.Tactic

/-!
# Bounding equal ordinates with an integer cosine square

The test-function strategy is related to Chirre, Gonçalves and de Laat,
*Pair correlation estimates for the zeros of the zeta function via
semidefinite programming*, Theorem 1, https://arxiv.org/abs/1810.08843.
Here a finite vector of integers supplies a nonnegative pair test.
The value at zero charges **every** pair at equal height. The repository's
lag identity with comparison coefficient zero evaluates the negative of
the entire energy. Unknown positive autocorrelations are charged at the
zeroth moment, so rounding need not respect any sign constraints.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open CosineCertificate CosinePacket ActualZeroOrdinate
open ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPositiveGap MontgomeryPrimeTrace DyadicAnchoredSinePairs

private theorem packet_origin (u : List ℤ) :
    cosPart u 0 = (u.sum : ℝ) ∧ sinPart u 0 = 0 := by
  unfold cosPart sinPart
  simp only [mul_zero, Real.cos_zero, Real.sin_zero]
  induction u with
  | nil => simp [lin]
  | cons a u ih => simp [lin, ih.1, ih.2]

/-- The contribution of all unequal ordinates, including both orientations. -/
def strictGridEnergy (T h : ℝ) (u : List ℤ) :=
  pairMean T (fun a b => if a = b then 0 else
    let v := Real.log T * (a - b)
    ((cosPart u (v * h)) ^ 2 + (sinPart u (v * h)) ^ 2) * (h ^ 2 * sincSquared h v))

theorem strictGridEnergy_nonneg {T : ℝ} (ht : 1 < T) (h : ℝ) (u : List ℤ) :
    0 ≤ strictGridEnergy T h u := by
  unfold strictGridEnergy pairMean
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le
  dsimp only
  split
  · exact le_rfl
  · exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (sincSquared_nonneg _ _))

theorem gridEnergy_collision_split (T h : ℝ) (u : List ℤ) :
    gridEnergy T h u = ((u.sum : ℝ) ^ 2 * h ^ 2) * normalizedOrdinateCollision T +
      strictGridEnergy T h u := by
  have ht : normalizedOrdinateCollision T =
      pairMean T (fun x y => if x = y then 1 else 0) := by
    simp only [normalizedOrdinateCollision, actualCollision, occurrenceCollision, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, pairMean, unfoldingScale, mul_div_assoc]
  rw [ht]
  unfold gridEnergy strictGridEnergy pairMean
  simp only [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hxy : copyOrdinate T i = copyOrdinate T j
  · simp [hxy, sincSquared, (packet_origin u).1, (packet_origin u).2]
  · simp [hxy]

/-- A finite signed certificate. The inequality retains all distinct-height energy. -/
theorem grid_collision_bound {T : ℝ} (ht : 1 < T) {n m : ℕ} (hn : 0 < n)
    (hm : 2 * n ≤ m) (u : List ℤ) (hu : u.length ≤ m) :
    ((u.sum : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2) * normalizedOrdinateCollision T +
      strictGridEnergy T (1 / n) u ≤ -∑ k ∈ range m, gridCredit T n 0 u k := by
  rw [← gridEnergy_collision_split]
  have hz := dyadic_grid_exact T hn hm 0 u hu
  rw [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at hz
  have h := Finset.sum_le_sum (s := range m) fun k _ => gridCredit_le ht hn 0 u k
  linarith only [hz, h]

/-- Only RH and a check on integers are needed to use this bound. -/
theorem collision_of_grid_score (hRH : RiemannHypothesis)
    {n m : ℕ} (hn : 0 < n) (hm : 2 * n ≤ m)
    {u : List ℤ} (hu : u.length ≤ m) {c : ℝ}
    (hc : -(score n 0 u m : ℝ) / (3 * (n : ℝ) ^ 3) <
      ((u.sum : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2) * c) :
    ∀ᶠ T : ℝ in atTop, normalizedOrdinateCollision T < c := by
  have hlim : Tendsto (fun T => ∑ k ∈ range m, gridCredit T n 0 u k) atTop
      (𝓝 (∑ k ∈ range m, (gain n 0 u k : ℝ) / (3 * (n : ℝ) ^ 3))) :=
    tendsto_finsetSum _ fun k _ => gridCredit_limit hRH hn 0 u k
  rw [← Finset.sum_div, ← Int.cast_sum, ← score_eq] at hlim
  rw [neg_div] at hc
  filter_upwards [hlim.neg.eventually_lt_const hc, eventually_gt_atTop (1 : ℝ)] with T hs ht
  have h := lt_of_le_of_lt (grid_collision_bound ht hn hm u hu) hs
  by_contra! hge
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hge (by positivity)).trans
    (le_add_of_nonneg_right (strictGridEnergy_nonneg ht (1 / n) u)))) h

end RiemannResearch.Analysis.AnnularPairs
