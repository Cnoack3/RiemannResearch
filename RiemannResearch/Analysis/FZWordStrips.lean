import RiemannResearch.Analysis.FZMixedQuadrature
import RiemannResearch.Analysis.FZShiftSecond
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZDyadicFejer
import RiemannResearch.Analysis.FZCappedFejer
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import Mathlib.Tactic

/-!
# Intervals of unequal widths for the signed pair loss

The difference of two cosine primitives vanishes at zero. All copies
at an equal ordinate contribute zero to the square, without a
simplicity hypothesis. Polarization and FZShiftSecond evaluate the
mixed terms using only tents with low endpoints.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace


def edgeForm (T : ℝ) (f g : ℝ → ℝ) := pairMean T (fun x y =>
  let v := Real.log T*(x-y)
  2*f v*g v)

def edgeWave (a v : ℝ) := (1-Real.cos (a*v))/v

def edgeStrip (a b v : ℝ) := edgeWave b v - edgeWave a v

theorem edgeForm_symm (T : ℝ) (f g : ℝ → ℝ) : edgeForm T f g = edgeForm T g f := by
  unfold edgeForm
  congr 1
  funext x y
  dsimp only
  ring

theorem edgeForm_add (T : ℝ) (f g h : ℝ → ℝ) (t : ℝ) :
    edgeForm T f (fun v => g v + t*h v) = edgeForm T f g + t*edgeForm T f h := by
  unfold edgeForm pairMean
  simp only [← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem edgeForm_square (T : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    edgeForm T (fun v => f v + t*g v) (fun v => f v + t*g v) =
      edgeForm T f f + 2*t*edgeForm T f g + t^2*edgeForm T g g := by
  rw [edgeForm_add,edgeForm_symm T _ f,edgeForm_add,edgeForm_symm T (fun v => f v + t*g v) g,
    edgeForm_add,
    edgeForm_symm T g f]
  ring

theorem edgeForm_nonneg {T : ℝ} (ht : 1 < T) (f : ℝ → ℝ) : 0 ≤ edgeForm T f f := by
  apply div_nonneg _ (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  dsimp only
  rw [mul_assoc,← sq]
  positivity

theorem edgeForm_strip (T a b : ℝ) (f : ℝ → ℝ) :
    edgeForm T f (edgeStrip a b) = edgeForm T f (edgeWave b) - edgeForm T f (edgeWave a) := by
  rw [edgeForm,edgeForm,edgeForm,pair_diff]
  congr 1
  funext x y
  dsimp only [edgeStrip]
  ring

private theorem edgeStrip_trig (a b v : ℝ) :
    edgeStrip a b v =
      (b-a) * Real.sin ((a+b)*v/2) * Real.sinc ((b-a)*v/2) := by
  by_cases h : v = 0
  · simp [h,edgeStrip,edgeWave]
  by_cases hab : b = a
  · simp [hab,edgeStrip]
  have hn : (b-a)*v/2 ≠ 0 := div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) h) (by norm_num)
  rw [edgeStrip,edgeWave,edgeWave,Real.sinc_of_ne_zero hn,
    show a*v = (a+b)*v/2 - (b-a)*v/2 by ring,
    show b*v = (a+b)*v/2 + (b-a)*v/2 by ring,Real.cos_add,Real.cos_sub]
  have h' := sub_ne_zero.mpr hab
  field_simp
  ring

theorem edgeStrip_exact (T a b : ℝ) :
    edgeForm T (edgeStrip a b) (edgeStrip a b) =
      (b-a)^2*(shiftedPairs T (b-a) 0 - shiftedPairs T (b-a) (a+b)) := by
  rw [shiftedPairs,shiftedPairs,pair_diff,← pair_scale,edgeForm]
  congr 1
  funext x y
  dsimp only
  generalize Real.log T*(x-y) = v
  rw [edgeStrip_trig,mul_zero,Real.cos_zero,
    show v*(a+b) = 2*((a+b)*v/2) by ring,Real.cos_two_mul,
    show Real.cos ((a+b)*v/2)^2 = 1-Real.sin ((a+b)*v/2)^2 by
      linarith only [Real.sin_sq_add_cos_sq ((a+b)*v/2)]]
  unfold sincSquared
  ring

theorem edgeStrip_tent (T : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    edgeForm T (edgeStrip a b) (edgeStrip a b) =
      tentPower T (b-a) -
        (tentPower T (2*b) - 2*tentPower T (a+b) + tentPower T (2*a))/2 := by
  have h := shifted_second T (b-a) (a+b)
  rw [show a+b+(b-a) = 2*b by ring,show a+b-(b-a) = 2*a by ring,
    abs_of_nonneg (by linarith : 0 ≤ 2*b),abs_of_nonneg (by linarith : 0 ≤ a+b),
    abs_of_nonneg (by linarith : 0 ≤ 2*a)] at h
  have hz : (b-a)^2*shiftedPairs T (b-a) 0 = tentPower T (b-a) := by
    simp only [shiftedPairs,tentPower,fejerPairs,mul_zero,Real.cos_zero,one_mul]
  rw [edgeStrip_exact]
  linarith only [h,hz]

theorem edgeWave_gram (T : ℝ) {x y : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) :
    edgeForm T (edgeWave x) (edgeWave y) =
      tentPower T x + tentPower T y - (tentPower T (x+y) + tentPower T (x-y))/2 := by
  have hz (z : ℝ) : edgeStrip 0 z = edgeWave z := by
    funext v
    simp [edgeStrip,edgeWave]
  have h₀ : tentPower T 0 = 0 := by simp [tentPower]
  have h₁ := edgeStrip_tent T le_rfl (hy.trans hx)
  have h₂ := edgeStrip_tent T le_rfl hy
  have h₃ := edgeStrip_tent T hy hx
  rw [hz,sub_zero,zero_add,mul_zero,h₀] at h₁ h₂
  rw [edgeForm_strip,edgeForm_symm T _ (edgeWave x),edgeForm_strip,
    edgeForm_symm T (edgeStrip y x) (edgeWave y),edgeForm_strip,
    edgeForm_symm T (edgeWave y) (edgeWave x),
    add_comm y x] at h₃
  linarith only [h₁,h₂,h₃]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.edgeForm_square' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeForm_square

/-- info: 'RiemannResearch.Analysis.AnnularPairs.edgeStrip_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeStrip_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.edgeWave_gram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeWave_gram

end RiemannResearch.Analysis.AnnularPairs
