import RiemannResearch.Analysis.TaperedRectangleCount
import RiemannResearch.Analysis.TaperedPrimeRectangle
import RiemannResearch.Analysis.TaperedRectangleTail
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed frequency test and an exact cancellation with three raw readings

Reflection gives a sum of squares for the corrected reading minus the area.
For any fixed positive u the three values at 0, u, 2u cancel both the area
and the tail, leaving a nonnegative sum. One displaced zero forces at least
linear growth of this observable in height.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryFormFactor

private theorem exp_sq_diff (x : ℝ) :
    (Real.exp (x/2) - Real.exp (-(x/2)))^2 = Real.exp x + Real.exp (-x) - 2 := by
  have hs (a : ℝ) : Real.exp (a/2)^2 = Real.exp a := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [sub_sq, hs, ← neg_div, hs, mul_assoc, ← Real.exp_add,
    show x/2 + -x/2 = 0 by ring, Real.exp_zero]
  ring

/-- Exact reflection remainder, including all multiplicities and the zero
endpoint weight. The area can be subtracted at any fixed positive frequency. -/
theorem taperedMass_square (T u : ℝ) :
    2 * (taperedMass T u - taperArea T) = realSum T (fun z =>
      (T-z.im) * (Real.exp (u * (1/2-z.re)/2) - Real.exp (-(u * (1/2-z.re)/2)))^2) := by
  let f := fun z : ℂ => (T-z.im) * Real.exp (u * (1/2-z.re))
  have he : taperedMass T u = realSum T (fun z => f (reflect z)) := (realSum_reflect T f).symm
  rw [show 2 * (taperedMass T u - taperArea T) =
    taperedMass T u + realSum T (fun z => f (reflect z)) - 2 * taperArea T by
      rw [← he]; ring]
  unfold taperedMass taperArea realSum
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only [f]
  rw [reflect_im, reflect_re, exp_sq_diff,
    show u * (1/2 - (1-z.re)) = -(u * (1/2-z.re)) by ring]
  ring

theorem taperArea_le_taperedMass (T u : ℝ) : taperArea T ≤ taperedMass T u := by
  have hp : 0 ≤ 2 * (taperedMass T u - taperArea T) := by
    rw [taperedMass_square]
    exact realSum_nonneg _ _ fun z hz =>
      mul_nonneg (sub_nonneg.mpr (mem_cutoff.mp hz).2.2) (sq_nonneg _)
  linarith

/-- A tail-free test at the fixed frequencies 0, u and 2u. -/
def taperedThree (T u : ℝ) : ℝ :=
  taperedRectangle T (2*u) - (1 + taperDecay u) * taperedRectangle T u +
    taperDecay u * taperedRectangle T 0

private theorem taperDecay_double (u : ℝ) : taperDecay (2*u) = taperDecay u ^ 2 := by
  unfold taperDecay
  rw [sq, ← Real.exp_add]
  congr 1
  ring

theorem taperedThree_exact {T u : ℝ} (hT : 1 ≤ T) (hu : 0 ≤ u) :
    taperedThree T u =
      realSum T (fun z => (T-z.im) * (Real.exp (u*(1/2-z.re)) - 1)^2) +
      (1 - taperDecay u) * (taperedMass T u - taperArea T) := by
  have hz : taperedMass T 0 = taperArea T := by simp [taperedMass, taperArea]
  have hx : realSum T (fun z => (T-z.im) * (Real.exp (u*(1/2-z.re)) - 1)^2) =
      taperedMass T (2*u) - 2 * taperedMass T u + taperArea T := by
    unfold taperedMass taperArea realSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only
    rw [show 2*u*(1/2-z.re) = u*(1/2-z.re) + u*(1/2-z.re) by ring, Real.exp_add]
    ring
  have he (v : ℝ) (hv : 0 ≤ v) :
      taperedRectangle T v = taperedMass T v - taperDecay v * taperedTail T 0 := by
    rw [← taperedTail_factor]
    exact eq_sub_of_add_eq (tapered_rectangle_identity hT hv)
  rw [taperedThree, he _ (by positivity : 0 ≤ 2*u), he u hu, he 0 le_rfl, hx, taperDecay_double, hz,
    show taperDecay 0 = 1 by simp [taperDecay]]
  ring

theorem taperedThree_nonneg {T u : ℝ} (hT : 1 ≤ T) (hu : 0 ≤ u) :
    0 ≤ taperedThree T u := by
  rw [taperedThree_exact hT hu]
  exact add_nonneg (realSum_nonneg _ _ fun z hz =>
    mul_nonneg (sub_nonneg.mpr (mem_cutoff.mp hz).2.2) (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr (taperDecay_le_one hu))
      (sub_nonneg.mpr (taperArea_le_taperedMass T u)))

theorem taperedThree_witness {T u : ℝ} (hT : 1 ≤ T) (hu : 0 ≤ u)
    {z : ℂ} (hz : z ∈ cutoff T) :
    (T-z.im) * (Real.exp (u*(1/2-z.re)) - 1)^2 ≤ taperedThree T u := by
  let g (w : ℂ) := (T-w.im) * (Real.exp (u*(1/2-w.re)) - 1)^2
  have hg (w : ℂ) (hw : w ∈ cutoff T) : 0 ≤ g w :=
    mul_nonneg (sub_nonneg.mpr (mem_cutoff.mp hw).2.2) (sq_nonneg _)
  have hm : (1:ℝ) ≤ zeroMult z := by
    exact_mod_cast (show 1 ≤ zeroMult z from multiplicity_pos hz)
  rw [taperedThree_exact hT hu]
  calc
    _ ≤ (zeroMult z : ℝ) * g z := le_mul_of_one_le_left (hg z hz) hm
    _ ≤ realSum T g := Finset.single_le_sum (f := fun w => (zeroMult w : ℝ) * g w)
      (fun w hw => mul_nonneg (Nat.cast_nonneg _) (hg w hw)) hz
    _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (taperDecay_le_one hu))
      (sub_nonneg.mpr (taperArea_le_taperedMass T u)))

theorem taperedThree_zero_of_RH (h : RiemannHypothesis) {T u : ℝ}
    (hT : 1 ≤ T) (hu : 0 ≤ u) : taperedThree T u = 0 := by
  rw [taperedThree, taperedRectangle_exact_of_RH h hT (by positivity : 0 ≤ 2*u),
    taperedRectangle_exact_of_RH h hT hu, taperedRectangle_exact_of_RH h hT le_rfl,
    taperDecay_double,
    show taperDecay 0 = 1 by simp [taperDecay]]
  ring

/-- The frequency step is fixed and there is no logarithmic scale in the test.
Any single displaced occurrence would give a strictly positive lower slope. -/
theorem cofinal_taperedThree_iff_RH {u : ℝ} (hu : 0 < u) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ T : ℝ in atTop, taperedThree T u ≤ ε*T) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mp
    intro B z hz
    by_contra hne
    have hd : Real.exp (u*(1/2-z.re)) ≠ 1 := by
      rw [Ne, Real.exp_eq_one_iff]
      exact mul_ne_zero hu.ne' (sub_ne_zero.mpr (Ne.symm hne))
    let c := (Real.exp (u*(1/2-z.re)) - 1)^2
    have hc : 0 < c := sq_pos_of_ne_zero (sub_ne_zero.mpr hd)
    apply h (c/4) (by positivity)
    filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (2*z.im)] with T hT ht
    obtain ⟨hzero,hp,_⟩ := mem_cutoff.mp hz
    have hzt : z ∈ cutoff T := mem_cutoff.mpr ⟨hzero,hp,by linarith⟩
    have hb : (T-z.im) * c ≤ taperedThree T u := taperedThree_witness hT hu.le hzt
    apply not_le.mpr
    linarith only [hb, mul_le_mul_of_nonneg_right ht hc.le,
      mul_pos (zero_lt_one.trans_le hT) hc]
  · intro h ε hε
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    rw [taperedThree_zero_of_RH h hT hu.le]
    exact mul_nonneg hε.le (zero_le_one.trans hT)

#print axioms taperedMass_square
#print axioms taperedThree_exact
#print axioms cofinal_taperedThree_iff_RH

end RiemannResearch.Analysis.PrimeCountingWindow
