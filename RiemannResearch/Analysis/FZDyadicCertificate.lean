import RiemannResearch.Analysis.FZDyadicMoments
import RiemannResearch.Analysis.FZCappedFejer
import RiemannResearch.Analysis.DyadicCosineScore
import RiemannResearch.Analysis.CosineAutocorrelation
import RiemannResearch.Analysis.FZShiftLags
import RiemannResearch.Analysis.FZShiftSecond
import RiemannResearch.Analysis.FZDyadicFejer
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import Mathlib.Tactic

/-!
# From any finite cosine square to a lower bound at radius two

The spectrum is evaluated on the actual indexed pairs. The entire
square is retained in the finite formula. Only the first n moments
need limiting values, and these use the RH theorem up to and including one.
-/

noncomputable section
open Filter Set MeasureTheory Finset
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open CosineCertificate CosinePacket ActualZeroOrdinate
open ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPositiveGap MontgomeryPrimeTrace DyadicAnchoredSinePairs

def gridEnergy (T h : ℝ) (u : List ℤ) :=
  pairMean T (fun a b =>
    let v := Real.log T * (a-b)
    ((cosPart u (v*h))^2 + (sinPart u (v*h))^2) * (h^2 * sincSquared h v))

theorem gridEnergy_nonneg {T : ℝ} (ht : 1 < T) (h : ℝ) (u : List ℤ) :
    0 ≤ gridEnergy T h u := by
  unfold gridEnergy pairMean
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le
  exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sincSquared_nonneg _ _))

theorem gridEnergy_eq (T h : ℝ) (u : List ℤ) (m : ℕ) (hm : u.length ≤ m) :
    gridEnergy T h u =
      ∑ k ∈ range m, ((copies k : ℝ) * lag u k) * gridMoment T h k := by
  unfold gridEnergy gridMoment shiftedPairs pairMean
  simp only [← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s:=range m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s:=range m)]
  refine Finset.sum_congr rfl fun j _ => ?_
  let v := Real.log T * (copyOrdinate T i - copyOrdinate T j)
  change ((cosPart u (v*h))^2 + (sinPart u (v*h))^2) *
    (h^2 * sincSquared h v) =
    ∑ k ∈ range m, ((copies k:ℝ) * lag u k) *
      (h^2 * (Real.cos (v*(k*h)) * sincSquared h v))
  rw [← lags_exact,cosPart,← lags_by_index u m hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show v*((k:ℝ)*h) = k*(v*h) by ring]
  ring

/-- Every signed coefficient and the complete nonnegative energy. -/
theorem dyadic_grid_exact (T : ℝ) {n m : ℕ} (hn : 0 < n) (hm : 2 * n ≤ m)
    (D : ℤ) (u : List ℤ) (hu : u.length ≤ m) :
    (D:ℝ)^2 * dyadicLoss T 2 = gridEnergy T (1/n) u +
      ∑ k ∈ range m, (remainder n D u k : ℝ) * gridMoment T (1/n) k := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h₁ := tentPower_grid T (by positivity : (0:ℝ) < 1/n) n m (by omega)
  have h₂ := tentPower_grid T (by positivity : (0:ℝ) < 1/n) (2*n) m hm
  rw [show (n:ℝ)*(1/n) = 1 by field_simp] at h₁
  rw [show ((2*n:ℕ):ℝ)*(1/n) = 2 by push_cast; field_simp] at h₂
  rw [dyadicLoss, show (2:ℝ)/2 = 1 by norm_num, h₁,h₂,gridEnergy_eq T _ u m hu]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold remainder dyad
  push_cast
  ring

theorem gridMoment_limit (hRH : RiemannHypothesis) {n k : ℕ} (hk : k < n) :
    Tendsto (fun T => gridMoment T (1/n) k) atTop (𝓝 ((weight n k:ℝ)/(3*(n:ℝ)^3))) := by
  have hn := Nat.zero_lt_of_lt hk
  have hn' : 0 < (n:ℝ) := by positivity
  have hh : (0:ℝ) < 1/n := by positivity
  unfold gridMoment
  by_cases h0 : k = 0
  · subst k
    simp only [Nat.cast_zero,zero_mul]
    have hu : (1:ℝ)/n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hn)
    convert (shifted_center hRH hh hu).const_mul ((1/(n:ℝ))^2) using 2
    simp only [weight,if_true]
    push_cast
    field_simp
    <;> ring
  have hl : (1:ℝ)/n ≤ k*(1/n) :=
    le_mul_of_one_le_left hh.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0)
  have hu : (k:ℝ)*(1/n) + 1/n ≤ 1 := by
    rw [← mul_div_assoc,mul_one,← add_div,div_le_iff₀ hn',one_mul]
    exact_mod_cast (Nat.succ_le_of_lt hk)
  convert (shifted_ramp hRH hh hl hu).const_mul ((1/(n:ℝ))^2) using 2
  rw [weight,if_neg h0]
  push_cast
  field_simp
  <;> ring

def gridCredit (T : ℝ) (n : ℕ) (D : ℤ) (u : List ℤ) (k : ℕ) :=
  let a := remainder n D u k
  if k < n then (a:ℝ) * gridMoment T (1/n) k
  else (↑(min a 0):ℝ) * gridMoment T (1/n) 0

theorem gridCredit_le {T : ℝ} (ht : 1 < T) {n : ℕ} (hn : 0 < n)
    (D : ℤ) (u : List ℤ) (k : ℕ) :
    gridCredit T n D u k ≤ (remainder n D u k:ℝ) * gridMoment T (1/n) k := by
  unfold gridCredit
  dsimp only
  split_ifs
  · exact le_rfl
  obtain ⟨h₁,h₂⟩ := gridMoment_bounds ht (by positivity : (0:ℝ) < 1/n) k
  exact (mul_le_mul_of_nonpos_left h₂
    (show (↑(min (remainder n D u k) 0):ℝ) ≤ 0 by exact_mod_cast min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) h₁)

theorem gridCredit_limit (hRH : RiemannHypothesis) {n : ℕ} (hn : 0 < n)
    (D : ℤ) (u : List ℤ) (k : ℕ) :
    Tendsto (fun T => gridCredit T n D u k) atTop
      (𝓝 ((gain n D u k:ℝ)/(3*(n:ℝ)^3))) := by
  by_cases h : k < n
  · simp only [gridCredit,gain,if_pos h,Int.cast_mul,mul_div_assoc]
    exact (gridMoment_limit hRH h).const_mul _
  · simp only [gridCredit,gain,if_neg h,Int.cast_mul,mul_div_assoc]
    exact (gridMoment_limit hRH hn).const_mul _

/-- Coefficients may be chosen by any method. Only their exact integer
score enters the conclusion. -/
theorem dyadic_two_of_score (hRH : RiemannHypothesis) {n m : ℕ} (hn : 0 < n)
    (hm : 2 * n ≤ m) {D : ℤ} (hD : 0 < D) {u : List ℤ} (hu : u.length ≤ m)
    {a : ℝ} (ha : a * (D : ℝ) ^ 2 < (score n D u m : ℝ) / (3 * (n : ℝ) ^ 3)) :
    ∀ᶠ T : ℝ in atTop, a ≤ dyadicLoss T 2 := by
  have hil : Tendsto (fun T => ∑ k ∈ range m, gridCredit T n D u k) atTop
      (𝓝 (∑ k ∈ range m, (gain n D u k:ℝ)/(3*(n:ℝ)^3))) :=
    tendsto_finsetSum _ fun k _ => gridCredit_limit hRH hn D u k
  rw [← Finset.sum_div,← Int.cast_sum,← score_eq] at hil
  filter_upwards [hil.eventually_const_le ha,eventually_gt_atTop (1:ℝ)] with T hl ht
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (D:ℝ)^2)).mp
  rw [mul_comm (dyadicLoss T 2),dyadic_grid_exact T hn hm D u hu]
  exact hl.trans (le_add_of_nonneg_of_le (gridEnergy_nonneg ht _ _)
    (Finset.sum_le_sum fun k _ => gridCredit_le ht hn D u k))

/-- info: 'RiemannResearch.Analysis.AnnularPairs.dyadic_grid_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_grid_exact

end RiemannResearch.Analysis.AnnularPairs
