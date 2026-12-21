import RiemannResearch.Analysis.FZMixedGrid
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionCertificate
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import Mathlib.Tactic

/-!
# Error of the shifted triangular quadrature

The signed loss is an average of the original cosine times the cell
defect. The absolute value is small even at only T log T grid nodes.
The estimate counts all labels and uses no simplicity bound.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace
open FejerFrequencyGrid

theorem ordinate_mem (T : ℝ) (i : Copies T) :
    0 < copyOrdinate T i ∧ copyOrdinate T i ≤ T :=
  (mem_cutoff.mp i.1.property).2

theorem pair_dom {T : ℝ} (ht : 1 < T) {f g : ℝ → ℝ → ℝ}
    (h : ∀ x y : ℝ, 0 < x → x ≤ T → 0 < y → y ≤ T → |f x y| ≤ g x y) :
    |pairMean T f| ≤ pairMean T g := by
  rw [pairMean,pairMean,abs_div,abs_of_pos (mul_pos (zero_lt_one.trans ht) (scale_pos ht))]
  apply div_le_div_of_nonneg_right _ (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact h _ _ (ordinate_mem T i).1 (ordinate_mem T i).2 (ordinate_mem T j).1 (ordinate_mem T j).2

theorem pair_scale (T a : ℝ) (f : ℝ → ℝ → ℝ) :
    pairMean T (fun x y => a*f x y) = a*pairMean T f := by
  simp only [pairMean,← Finset.mul_sum,mul_div_assoc]

theorem pair_diff (T : ℝ) (f g : ℝ → ℝ → ℝ) :
    pairMean T f - pairMean T g = pairMean T (fun x y => f x y - g x y) := by
  simp only [pairMean,Finset.sum_sub_distrib,sub_div]

def labelFactor (T : ℝ) := (Ncount 0 T : ℝ)^2 / flatBandMass T

theorem pair_constant (T B : ℝ) :
    pairMean T (fun _ _ => B) = labelFactor T * B := by
  simp only [pairMean,Finset.sum_const,Finset.card_univ,card_copies,nsmul_eq_mul,
    labelFactor,flatBandMass,unfoldingScale]
  ring

theorem gridWindow_error {T r : ℝ} {M : ℕ} (ht : 1 < T) (hr : 0 < r) (hr' : r ≤ 1)
    (hm : T * Real.log T ≤ M) {z : ℝ} (hz : |z| ≤ T) :
    |gridWindow T r M z - sincSquared r (Real.log T*z)| ≤ 1/(M : ℝ)^2 := by
  have hl := Real.log_pos ht
  have ht' := zero_lt_one.trans ht
  have hp : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) hm
  let x := r*Real.log T/M*z/2
  have hx : |x| ≤ 1 := by
    unfold x
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < r*Real.log T/M),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hs : r*Real.log T/M*T ≤ 1 := by
      rw [div_mul_eq_mul_div,div_le_one hp]
      calc
        _ = r*(T*Real.log T) := by ring
        _ ≤ T*Real.log T := mul_le_of_le_one_left (by positivity) hr'
        _ ≤ _ := hm
    linarith only [hs,mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ r*Real.log T/M)]
  have he : (M : ℝ)*x = r*(Real.log T*z)/2 := by unfold x; field_simp
  have hg := gridKernel_sub_sinc_sq_sin_bounds M (Nat.cast_pos.mp hp) x hx
  change |gridKernel M x - Real.sinc (r*(Real.log T*z)/2)^2| ≤ _
  rw [← he,abs_of_nonneg hg.1]
  refine hg.2.trans ?_
  have hs := Real.sin_sq_add_cos_sq ((M : ℝ)*x)
  field_simp
  nlinarith only [hs,sq_nonneg (Real.cos ((M : ℝ)*x))]

theorem grid_gap_exact (T r c : ℝ) (M : ℕ) :
    sampleLag T r c M 0 - shiftedPairs T r c =
    pairMean T (fun x y => Real.cos (Real.log T*(x-y)*c) *
      (gridWindow T r M (x-y) - sincSquared r (Real.log T*(x-y)))) := by
  rw [sampleLag_exact,shiftedPairs,pair_diff]
  congr 1
  funext x y
  rw [Nat.cast_zero,zero_mul,add_zero,mul_comm c,mul_sub (Real.cos _)]

theorem grid_gap_bound {T r : ℝ} {M : ℕ} (ht : 1 < T) (hr : 0 < r) (hr' : r ≤ 1)
    (hm : T * Real.log T ≤ M) (c : ℝ) :
    |sampleLag T r c M 0 - shiftedPairs T r c| ≤ labelFactor T * (1/(M : ℝ)^2) := by
  rw [grid_gap_exact,← pair_constant]
  apply pair_dom ht
  intro x y hx hx' hy hy'
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    (gridWindow_error ht hr hr' hm (abs_le.mpr ⟨by linarith,by linarith⟩))

/-- info: 'RiemannResearch.Analysis.AnnularPairs.grid_gap_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms grid_gap_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.grid_gap_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms grid_gap_bound

end RiemannResearch.Analysis.AnnularPairs
