import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.FZMixedQuadrature
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import Mathlib.Tactic

/-!
# Several reflections for a single high center

The cost of comparing the high sine with several low sines includes
every signed cross term. The only final loss is a nonnegative square.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace

def sineForm (T r : ℝ) (f g : ℝ → ℝ) := pairMean T (fun x y =>
  let v := Real.log T*(x-y)
  2*f v*g v*sincSquared r v)

def halfWave (a v : ℝ) := Real.sin (a*v/2)

def sineEntry (T r a b : ℝ) := sineForm T r (halfWave a) (halfWave b)

theorem sineEntry_exact (T r a b : ℝ) :
    sineEntry T r a b =
      shiftedPairs T r (|a-b|/2) - shiftedPairs T r ((a+b)/2) := by
  rw [sineEntry,sineForm,shiftedPairs,shiftedPairs,pair_diff]
  congr 1
  funext x y
  dsimp only [halfWave]
  generalize Real.log T * (x-y) = v
  have ha : Real.cos (v*(|a-b|/2)) = Real.cos (a*v/2-b*v/2) := by
    rcases le_total b a with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      congr 1
      ring
    rw [abs_of_nonpos (sub_nonpos.mpr h),← Real.cos_neg (a*v/2-b*v/2)]
    congr 1
    ring
  rw [ha,show v*((a+b)/2) = a*v/2+b*v/2 by ring,Real.cos_add,Real.cos_sub]
  ring

theorem sineForm_symm (T r : ℝ) (f g : ℝ → ℝ) :
    sineForm T r f g = sineForm T r g f := by
  unfold sineForm
  congr 1
  funext x y
  dsimp only
  ring

theorem sineForm_nonneg {T : ℝ} (ht : 1 < T) (r : ℝ) (f : ℝ → ℝ) :
    0 ≤ sineForm T r f f := by
  apply div_nonneg _ (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  dsimp only
  rw [mul_assoc (2 : ℝ),← sq]
  exact mul_nonneg (by positivity) (sincSquared_nonneg _ _)

def reflectedWave {n : ℕ} (c t : ℝ) (d : Fin n → ℝ) (v : ℝ) :=
  halfWave c v + t*∑ i, d i * halfWave (d i) v

private theorem sineForm_reflected {n : ℕ} (T r c t : ℝ) (d : Fin n → ℝ) (f : ℝ → ℝ) :
    sineForm T r f (reflectedWave c t d) =
      sineForm T r f (halfWave c) + t*∑ i, d i * sineForm T r f (halfWave (d i)) := by
  let F := fun (i : Fin n) (x y : ℝ) =>
    let v := Real.log T*(x-y)
    d i * (2*f v*halfWave (d i) v*sincSquared r v)
  have hs : (∑ i, pairMean T (F i)) = pairMean T (fun x y => ∑ i, F i x y) := by
    simp only [pairMean,← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hs' : (∑ i, d i * sineForm T r f (halfWave (d i))) = ∑ i, pairMean T (F i) :=
    Finset.sum_congr rfl fun i _ => (pair_scale T (d i) _).symm
  rw [hs',hs,← pair_scale,sineForm,sineForm]
  have ha (g h : ℝ → ℝ → ℝ) : pairMean T g + pairMean T h =
      pairMean T (fun x y => g x y + h x y) := by
    simp only [pairMean,Finset.sum_add_distrib,add_div]
  rw [ha]
  congr 1
  funext x y
  dsimp only [F,reflectedWave]
  rw [mul_add,add_mul]
  congr 1
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def reflMajor {n : ℕ} (c t U : ℝ) (d : Fin n → ℝ) (K : ℝ → ℝ → ℝ) :=
  U + 2*t*(∑ i, d i*K c (d i)) + t^2*(∑ i, d i*(∑ j, d j*K (d i) (d j)))

theorem reflMajor_exact {n : ℕ} (T r c t : ℝ) (d : Fin n → ℝ) :
    reflMajor c t (shiftedPairs T r 0) d (sineEntry T r) - shiftedPairs T r c =
      sineForm T r (reflectedWave c t d) (reflectedWave c t d) := by
  have he : sineForm T r (halfWave c) (halfWave c) =
      shiftedPairs T r 0 - shiftedPairs T r c := by
    simpa only [sineEntry,sub_self,abs_zero,zero_div,show (c+c)/2 = c by ring] using
      sineEntry_exact T r c c
  rw [sineForm_reflected,sineForm_symm T r _ (halfWave c),sineForm_reflected,he]
  have hs (i : Fin n) : sineForm T r (reflectedWave c t d) (halfWave (d i)) =
      sineEntry T r c (d i) + t*∑ j, d j*sineEntry T r (d i) (d j) := by
    rw [sineForm_symm,sineForm_reflected,sineForm_symm T r (halfWave (d i)) (halfWave c)]
    rfl
  have hv : (∑ i, d i * sineForm T r (reflectedWave c t d) (halfWave (d i))) =
      (∑ i, d i*sineEntry T r c (d i)) + t*(∑ i, d i*(∑ j, d j*sineEntry T r (d i) (d j))) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs]
    ring
  rw [hv]
  unfold reflMajor sineEntry
  ring

/-- info: 'RiemannResearch.Analysis.AnnularPairs.sineEntry_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineEntry_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.reflMajor_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflMajor_exact

end RiemannResearch.Analysis.AnnularPairs
