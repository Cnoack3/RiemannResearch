import RiemannResearch.Analysis.FZShiftSecond
import RiemannResearch.Analysis.FZShiftBalance
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import Mathlib.Tactic

/-!
# A pointwise saving above the edge

Compare the two low centers h and c-h by completing a square.
Their known difference forces a strict loss at c whenever
1 ≤ c < 2-2r. The minimizing real multiplier is fixed before
the limit is taken.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap
open ActualZeroCollisionCertificate OrdinateCollisionCertificate DyadicAnchoredSinePairs

def reflectionLoss (r c h t v : ℝ) :=
  2*(Real.sin (c*v/2)+t*Real.sin ((2*h-c)*v/2))^2 * sincSquared r v

private theorem reflection_identity (r c h t v : ℝ) :
    (Real.cos (v * 0) * sincSquared r v - Real.cos (v * c) * sincSquared r v) +
      t^2*(Real.cos (v*0)*sincSquared r v - Real.cos (v*(2*h-c))*sincSquared r v) -
      2*t*(Real.cos (v*h)*sincSquared r v - Real.cos (v*(c-h))*sincSquared r v) =
        reflectionLoss r c h t v := by
  let a := c*v/2
  let b := (2*h-c)*v/2
  have cos₂ (x : ℝ) : Real.cos (2*x) = 1-2*Real.sin x^2 := by
    rw [Real.cos_two_mul]
    linarith only [Real.sin_sq_add_cos_sq x]
  rw [mul_zero,Real.cos_zero,show v*c = 2*a by unfold a; ring,
    show v*(2*h-c) = 2*b by unfold b; ring,
    show v*h = a+b by unfold a b; ring,show v*(c-h) = a-b by unfold a b; ring,
    cos₂,cos₂,Real.cos_add,Real.cos_sub]
  unfold reflectionLoss a b
  ring

theorem reflection_exact (T r c h t : ℝ) :
    (shiftedPairs T r 0 - shiftedPairs T r c) +
      t^2*(shiftedPairs T r 0 - shiftedPairs T r (2*h-c)) -
      2*t*(shiftedPairs T r h - shiftedPairs T r (c-h)) =
        pairMean T (fun x y => reflectionLoss r c h t (Real.log T*(x-y))) := by
  unfold shiftedPairs pairMean
  simp only [← mul_div_assoc,← add_div,← sub_div,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact reflection_identity r c h t _

private theorem reflection_bound {T : ℝ} (ht : 1 < T) (r c h t : ℝ) :
    shiftedPairs T r c ≤ shiftedPairs T r 0 +
      t^2*(shiftedPairs T r 0 - shiftedPairs T r (2*h-c)) -
      2*t*(shiftedPairs T r h - shiftedPairs T r (c-h)) := by
  have hp (v : ℝ) : 0 ≤ reflectionLoss r c h t v :=
    mul_nonneg (by positivity) (sincSquared_nonneg _ _)
  have he := reflection_exact T r c h t
  have hs : 0 ≤ pairMean T (fun x y => reflectionLoss r c h t (Real.log T*(x-y))) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hp _)
      (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le
  linarith only [he,hs]

def separation (r c : ℝ) := 2*(1-r)-c

def reflectionCost (r c : ℝ) := 1/r+r/3-shiftModel r (separation r c)

private theorem reflection_limit (hRH : RiemannHypothesis) {r c : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (hu : c < 2 * (1 - r))
    (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, shiftedPairs T r c ≤
      1/r+r/3 + t^2*reflectionCost r c - 2*t*separation r c + ε := by
  have h₀ := shifted_center hRH hr (by linarith)
  have h₁ := shifted_ramp hRH hr (c:=1-r) (by linarith) (by linarith)
  have h₂ := shifted_ramp hRH hr (c:=c-(1-r)) (by linarith) (by linarith)
  have h₃ := shifted_limit hRH hr (c:=2*(1-r)-c)
    (by rw [abs_of_pos (sub_pos.mpr hu)]; linarith)
  have hx := (h₀.add ((h₀.sub h₃).const_mul (t^2))).sub ((h₁.sub h₂).const_mul (2*t))
  filter_upwards [hx.eventually_le_const (lt_add_of_pos_right _ he),
    eventually_gt_atTop (1 : ℝ)] with T hh ht
  refine (reflection_bound ht r c (1-r) t).trans (hh.trans ?_)
  unfold reflectionCost separation
  exact le_of_eq (by ring)

theorem reflectionCost_pos (hRH : RiemannHypothesis) {r c : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (hu : c < 2 * (1 - r)) : 0 < reflectionCost r c := by
  by_contra! hn
  have hd : 0 < separation r c := sub_pos.mpr hu
  let t := (1/r+r/3+1)/(2*separation r c)
  have he : t*(2*separation r c) = 1/r+r/3+1 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨T,ht,hh⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (reflection_limit hRH hr hc hu t (by norm_num : (0 : ℝ) < 1 / 2))).exists
  linarith only [hh,he,shifted_nonneg ht hr c,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hn]

theorem shifted_saving_of_RH (hRH : RiemannHypothesis) {r c ε : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (hu : c < 2 * (1 - r)) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, shiftedPairs T r c ≤
      1/r+r/3 - (separation r c)^2/reflectionCost r c + ε := by
  have hp := reflectionCost_pos hRH hr hc hu
  filter_upwards [reflection_limit hRH hr hc hu (separation r c/reflectionCost r c) he]
    with T h
  refine h.trans_eq ?_
  field_simp
  ring

theorem shifted_below_reciprocal (hRH : RiemannHypothesis) {r c ε : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (hd : 3 / 5 ≤ separation r c) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, shiftedPairs T r c ≤ 1/r-2*r/75+ε := by
  have hu : c < 2*(1-r) := by unfold separation at hd; linarith
  have hr' : r ≤ 1/5 := by unfold separation at hd; linarith
  have hp := reflectionCost_pos hRH hr hc hu
  have hb : r*reflectionCost r c ≤ 1 := by
    rw [reflectionCost,shiftModel_ramp hr (by linarith),mul_sub,
      mul_add,mul_one_div,div_self hr.ne']
    linarith only [mul_nonpos_of_nonneg_of_nonpos hr.le
      (by linarith : r/3-separation r c ≤ 0)]
  have hs : 9/25*r ≤ (separation r c)^2/reflectionCost r c := by
    apply (le_div_iff₀ hp).mpr
    linarith only [hb,mul_nonneg (sub_nonneg.mpr hd)
      (by linarith : 0 ≤ separation r c+3/5)]
  filter_upwards [shifted_saving_of_RH hRH hr hc hu he] with T h
  linarith only [h,hs]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.reflection_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflection_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.reflectionCost_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflectionCost_pos

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_saving_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_saving_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_below_reciprocal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_below_reciprocal

end RiemannResearch.Analysis.AnnularPairs
