import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionCertificate
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.OrdinateTriangularIntegral
import Mathlib.Tactic

/-!
# Exact shifted quadrature for the signed correlation of two zero sums

The center is c log T. Difference nodes of two uniform M-point
grids supply the triangular weights. The two zero sums differ in
frequency by k / (2 T), which introduces a phase at the first ordinate.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace
open FejerFrequencyGrid

def tapNode (T r c : ℝ) (M : ℕ) (i j : Fin M) : ℝ :=
  c*Real.log T + (((i : ℕ) : ℝ) - (j : ℕ))*(r*Real.log T/M)

def tapGrid (T r c : ℝ) (M : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ i : Fin M, ∑ j : Fin M, f (tapNode T r c M i j)) / (M : ℝ)^2

def crossAt (T u v : ℝ) : ℝ :=
  (ordinateSum T u * conj (ordinateSum T v)).re / flatBandMass T

def sampleLag (T r c : ℝ) (M k : ℕ) :=
  tapGrid T r c M (fun u => crossAt T (u+k/(2*T)) u)

def gridWindow (T r : ℝ) (M : ℕ) (z : ℝ) :=
  gridKernel M (r*Real.log T/M*z/2)

theorem crossAt_eq (T u v : ℝ) :
    crossAt T u v = pairMean T (fun x y => Real.cos (u*x-v*y)) := by
  have h (x y : ℝ) :
      (ZeroOrdinate.phase u x * conj (ZeroOrdinate.phase v y)).re = Real.cos (u*x-v*y) := by
    rw [ZeroOrdinate.phase,ZeroOrdinate.phase,← Complex.exp_conj,← Complex.exp_add]
    simp [Complex.exp_re,sub_eq_add_neg]
  rw [crossAt,pairMean,flatBandMass,unfoldingScale,← mul_div_assoc]
  unfold ordinateSum
  simp only [sum_eq_copies,copyOrdinate,map_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,h]
  rw [Finset.sum_comm]

private theorem tapGrid_mean (T r c : ℝ) (M : ℕ) (f : ℝ → ℝ → ℝ → ℝ) :
    tapGrid T r c M (fun u => pairMean T (f u)) =
    pairMean T (fun x y => tapGrid T r c M (fun u => f u x y)) := by
  unfold pairMean tapGrid
  simp only [← Finset.sum_div]
  rw [div_right_comm]
  congr 2
  let g := fun (i j : Fin M) (a b : Copies T) =>
    f (tapNode T r c M i j) (copyOrdinate T a) (copyOrdinate T b)
  have h {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (p : α → β → γ → ℝ) :
      (∑ i, ∑ j, ∑ k, p i j k) = ∑ j, ∑ k, ∑ i, p i j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  calc
    (∑ i, ∑ j, ∑ a, ∑ b, g i j a b) = ∑ i, ∑ a, ∑ b, ∑ j, g i j a b :=
      Finset.sum_congr rfl fun i _ => h (g i)
    _ = _ := h (fun i a b => ∑ j, g i j a b)

private theorem cos_grid (M : ℕ) (x a : ℝ) :
    (∑ i : Fin M, ∑ j : Fin M,
      Real.cos (a+(((i : ℕ) : ℝ)-(j : ℕ))*(2*x))) / (M : ℝ)^2 =
        Real.cos a * gridKernel M x := by
  let s := fun i j : Fin M => Real.sin ((((i : ℕ) : ℝ)-(j : ℕ))*(2*x))
  have hz : (∑ i, ∑ j, s i j) = 0 := by
    have h : (∑ i, ∑ j, s i j) = -(∑ i, ∑ j, s i j) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold s
      rw [← Real.sin_neg]
      congr 1
      ring
    linarith
  unfold s at hz
  rw [gridKernel_eq_cosAverage]
  simp only [Real.cos_add,Finset.sum_sub_distrib,← Finset.mul_sum,hz,mul_zero,sub_zero,
    mul_div_assoc]

theorem sampleLag_exact (T r c : ℝ) (M k : ℕ) :
    sampleLag T r c M k = pairMean T (fun x y =>
      Real.cos (c*(Real.log T*(x-y)) + k*(x/(2*T))) * gridWindow T r M (x-y)) := by
  unfold sampleLag
  simp_rw [crossAt_eq]
  rw [tapGrid_mean T r c M (fun u x y => Real.cos ((u+k/(2*T))*x-u*y))]
  congr 1
  funext x y
  unfold gridWindow
  rw [← cos_grid,tapGrid]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold tapNode
  congr 1
  ring

/-- info: 'RiemannResearch.Analysis.AnnularPairs.crossAt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossAt_eq

/-- info: 'RiemannResearch.Analysis.AnnularPairs.sampleLag_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleLag_exact

end RiemannResearch.Analysis.AnnularPairs
