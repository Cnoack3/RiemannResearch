import RiemannResearch.Analysis.FZShiftLags
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.OrdinateTriangularIntegral
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import Mathlib.Tactic

/-!
# Signed tests of the actual shifted pair mean

The Fourier optimization method of Carneiro, Milinovich and Ramos
(https://arxiv.org/abs/2310.01913, Section 2) motivates the test.
Here all sums concern the unweighted zeta spectrum and each occurrence
is retained. Lag coefficients may have either sign.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap
open ActualZeroCollisionCertificate OrdinateCollisionCertificate DyadicAnchoredSinePairs
open CosinePacket

def centralPacket (b : List ℤ) (T r : ℝ) :=
  lin b (fun k => shiftedPairs T r (k*r))

def shiftedPacket (b : List ℤ) (T r c : ℝ) :=
  lin b (fun k => shiftedPairs T r (c+k*r) + shiftedPairs T r (c-k*r))

def packetLoss (a : List ℤ) (r c v : ℝ) :=
  (1-Real.cos (c*v)) * sincSquared r v * cosPart (lags a) (r*v)

private theorem lin_mean (b : List ℤ) (T : ℝ) (f : ℕ → ℝ → ℝ → ℝ) :
    lin b (fun k => pairMean T (f k)) =
      pairMean T (fun x y => lin b (fun k => f k x y)) := by
  unfold pairMean
  simp only [div_eq_inv_mul]
  rw [lin_scale,lin_sum _ b (fun k i => ∑ j : Copies T,
    f k (copyOrdinate T i) (copyOrdinate T j))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => lin_sum _ _ (fun k j =>
    f k (copyOrdinate T i) (copyOrdinate T j))

private theorem shifted_sum (T r c : ℝ) (k : ℕ) :
    shiftedPairs T r (c+k*r) + shiftedPairs T r (c-k*r) =
    pairMean T (fun x y =>
      (2*Real.cos (c*(Real.log T*(x-y))) * sincSquared r (Real.log T * (x-y))) *
        Real.cos (k*(r*(Real.log T*(x-y))))) := by
  unfold shiftedPairs pairMean
  rw [← add_div,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  generalize Real.log T * (copyOrdinate T i - copyOrdinate T j) = v
  rw [mul_add v c,mul_sub v c,Real.cos_add,Real.cos_sub,mul_comm v c,
    show v*((k : ℝ)*r) = (k : ℝ)*(r*v) by ring]
  ring

private theorem central_sum (T r : ℝ) (k : ℕ) : shiftedPairs T r (k * r) =
    pairMean T (fun x y => sincSquared r (Real.log T * (x-y)) *
      Real.cos (k*(r*(Real.log T*(x-y))))) := by
  rw [shiftedPairs]
  congr 1
  funext x y
  rw [mul_comm (Real.log T * (x-y)),mul_assoc (k : ℝ),mul_comm (Real.cos _)]

theorem packet_exact (a : List ℤ) (T r c : ℝ) :
    2 * centralPacket (lags a) T r - shiftedPacket (lags a) T r c =
      2 * pairMean T (fun x y => packetLoss a r c (Real.log T * (x-y))) := by
  unfold centralPacket shiftedPacket
  simp_rw [central_sum T r,shifted_sum T r c]
  rw [lin_mean,lin_mean]
  unfold pairMean
  rw [← mul_div_assoc,← mul_div_assoc,← sub_div,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [lin_scale,packetLoss,cosPart]
  ring

theorem packet_dominance {T : ℝ} (ht : 1 < T) (a : List ℤ) (r c : ℝ) :
    shiftedPacket (lags a) T r c ≤ 2 * centralPacket (lags a) T r := by
  rw [← sub_nonneg,packet_exact]
  have h (v : ℝ) : 0 ≤ packetLoss a r c v :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sincSquared_nonneg _ _))
      (lags_nonneg _ _)
  exact mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => h _) (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le)

/-- info: 'RiemannResearch.Analysis.AnnularPairs.packet_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packet_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.packet_dominance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packet_dominance

end RiemannResearch.Analysis.AnnularPairs
