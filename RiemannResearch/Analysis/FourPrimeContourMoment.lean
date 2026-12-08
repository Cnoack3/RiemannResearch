import RiemannResearch.Analysis.CoshTaylorRemainder
import RiemannResearch.Analysis.FixedZeroContourEvenExpansion
import RiemannResearch.Analysis.FixedZeroContourPassage
import RiemannResearch.Analysis.SparsePrimeCellMoment
import RiemannResearch.Analysis.SignedMellinContourCurvature
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Two contour widths and the four-prime origin excess

At a fixed positive ordinate, compare the raw residuals at widths `u` and
`u/2`, retaining both cosine phases. The quadratic terms cancel and the
remaining contour is exactly a sum of squares. Its normalized limit tests
the fourth horizontal moment at the ordinate. The cofinal first-moment
bound for the actual four-prime experiment is equivalent to a one-sided
test of this contour at every positive zero ordinate.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.FixedZeroContourPassage
open ActualZeroOrdinate

/-- A signed combination of two readings of the prime contour at the same ordinate. -/
def quarticContour (n : ℕ) (t : ℝ) : ℝ :=
  Real.cos (width (2*n+1) * t) * stripResidual n t -
    4 * Real.cos (width n * t) * stripResidual (2*n+1) t

private theorem half_width (n : ℕ) : width (2*n+1) = width n / 2 := by
  unfold width
  push_cast
  have h : 0 < (n:ℝ) + 1 := by positivity
  have h' : 0 < 2*(n:ℝ) + 1 + 1 := by positivity
  field_simp
  ring

private theorem half_index_tendsto : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
  tendsto_atTop_mono (fun n => by change n ≤ 2*n+1; omega) tendsto_id

private theorem zero_order_expansion (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, stripResidual n t = Real.cos (width n * t) *
      ∑ z ∈ fiber t, (zeroMult z : ℝ) * (Real.cosh (width n*(z.re-1/2))-1) := by
  simpa [fiberRemainder, Real.coshTaylorRemainder, Real.coshTaylorHead, Real.coshTaylorTerm]
    using eventually_stripResidual_even_expansion (⟨0,t⟩ : ℂ) 0

private theorem cosh_double_gap (x : ℝ) :
    Real.cosh (2*x)-1-4*(Real.cosh x-1) = 2*(Real.cosh x-1)^2 := by
  rw [Real.cosh_two_mul]
  nlinarith only [Real.cosh_sq_sub_sinh_sq x]

private theorem fiber_double_gap (t u : ℝ) :
    (∑ z ∈ fiber t, (zeroMult z : ℝ) * (Real.cosh (u*(z.re-1/2))-1)) -
    4*(∑ z ∈ fiber t, (zeroMult z : ℝ) * (Real.cosh ((u/2)*(z.re-1/2))-1)) =
    2*(∑ z ∈ fiber t, (zeroMult z : ℝ) * (Real.cosh (u*((z.re-1/2)/2))-1)^2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have h := cosh_double_gap (u*((z.re-1/2)/2))
  rw [show 2*(u*((z.re-1/2)/2)) = u*(z.re-1/2) by ring] at h
  rw [show u/2*(z.re-1/2) = u*((z.re-1/2)/2) by ring]
  linear_combination (zeroMult z : ℝ) * h

/-- Exact once both shrinking windows isolate the same fiber, including multiplicities. -/
theorem eventually_quarticContour_eq_squares (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, quarticContour n t =
      2 * Real.cos (width n*t) * Real.cos (width (2*n+1)*t) *
        ∑ z ∈ fiber t, (zeroMult z : ℝ) * (Real.cosh (width n*((z.re-1/2)/2))-1)^2 := by
  filter_upwards [zero_order_expansion t, half_index_tendsto.eventually (zero_order_expansion t)]
    with n h₁ h₂
  rw [quarticContour, h₁, h₂, half_width]
  linear_combination (Real.cos (width n*t) * Real.cos (width n/2*t)) *
    fiber_double_gap t (width n)

/-- The phase-corrected two-width reading recovers the fourth moment with factor 1/32. -/
theorem quarticContour_normalized_limit (t : ℝ) :
    Tendsto (fun n => quarticContour n t / (width n)^4) atTop
      (𝓝 ((∑ z ∈ fiber t, (zeroMult z : ℝ) * (z.re-1/2)^4) / 32)) := by
  have hw : Tendsto width atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by change (n:ℝ) ≤ n+1; linarith) tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds (x := (1:ℝ))).div_atTop h
  have hw' : Tendsto width atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw, Eventually.of_forall fun n => by
      change width n ≠ 0; unfold width; positivity⟩
  have ht : Tendsto (fun n => width n*t) atTop (𝓝 0) := by
    simpa only [zero_mul] using hw.mul_const t
  have hc : Tendsto (fun n => Real.cos (width n*t)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.cos_zero] using (Real.continuous_cos.tendsto (0:ℝ)).comp ht
  have hterm (z : ℂ) : Tendsto (fun n =>
      (zeroMult z : ℝ) * (((Real.cosh (width n*((z.re-1/2)/2))-1)/(width n)^2)^2))
      atTop (𝓝 ((zeroMult z : ℝ)*((((z.re-1/2)/2)^2/2)^2))) :=
    let hz := (LowFrequencyMellinPrimeDetector.tendsto_normalized_cosh_sub_one ((z.re-1/2)/2)).comp hw'
    (hz.pow 2).const_mul _
  have hsum := tendsto_finsetSum (fiber t) (fun z _ => hterm z)
  have hlim := (((hc.const_mul (2:ℝ)).mul (hc.comp half_index_tendsto)).mul hsum)
  have hcoeff : (2*1*1) * (∑ z ∈ fiber t, (zeroMult z : ℝ)*((((z.re-1/2)/2)^2/2)^2)) =
      (∑ z ∈ fiber t, (zeroMult z : ℝ)*(z.re-1/2)^4)/32 := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [← hcoeff]
  apply hlim.congr'
  filter_upwards [eventually_quarticContour_eq_squares t] with n hn
  change 2*Real.cos (width n*t)*Real.cos (width (2*n+1)*t)*
      (∑ z ∈ fiber t, (zeroMult z : ℝ)*(((Real.cosh (width n*((z.re-1/2)/2))-1)/(width n)^2)^2)) =
    quarticContour n t/(width n)^4
  rw [hn, mul_div_assoc, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  have hu : width n ≠ 0 := by unfold width; positivity
  field_simp [hu]

/-- Infinitely many nonpositive signed readings detect criticality of the whole fiber. -/
theorem frequently_quarticContour_nonpos_iff (t : ℝ) :
    (∃ᶠ n : ℕ in atTop, quarticContour n t ≤ 0) ↔ ∀ z ∈ fiber t, z.re = 1/2 := by
  constructor
  · intro h z hz
    by_contra hne
    have hm : 0 < (zeroMult z : ℝ) :=
      Nat.cast_pos.mpr (multiplicity_pos (Finset.mem_filter.mp hz).1)
    have hd : (z.re-1/2)^2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hp : 0 < (z.re-1/2)^4 := by nlinarith only [sq_pos_of_pos hd]
    have hs := Finset.single_le_sum (f := fun q : ℂ => (zeroMult q : ℝ)*(q.re-1/2)^4)
      (fun q (_ : q ∈ fiber t) => by positivity) hz
    have hlim := (quarticContour_normalized_limit t).eventually_const_lt
      (div_pos ((mul_pos hm hp).trans_le hs) (by norm_num : (0:ℝ)<32))
    obtain ⟨n,hn,hpos⟩ := (h.and_eventually hlim).exists
    exact hpos.not_ge (div_nonpos_of_nonpos_of_nonneg hn (by positivity))
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [eventually_quarticContour_eq_squares t] with n hn
    have hz : (∑ z ∈ fiber t, (zeroMult z : ℝ) * (Real.cosh (width n*((z.re-1/2)/2))-1)^2) = 0 :=
      Finset.sum_eq_zero (fun z hz => by simp [h z hz])
    rw [hn,hz,mul_zero]

end RiemannResearch.Analysis.FixedZeroContourPassage

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualZeroOrdinate FixedZeroContourPassage

/-- A prime-contour sign condition equivalent to the cofinal four-prime first-moment bound. -/
theorem cofinalMeanBound_iff_quarticContour (v : View) (hv : v ≠ .orbit) (order : RowOrder) :
    CofinalMeanBound (excess v order) ↔
      ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → ∃ᶠ n : ℕ in atTop, quarticContour n ρ.im ≤ 0 := by
  rw [excess_cofinalMeanBound_iff_RH v hv order, ← zero_line_iff]
  constructor
  · intro h ρ _ _
    apply (frequently_quarticContour_nonpos_iff _).mpr
    exact fun z hz => h ρ.im z (Finset.mem_filter.mp hz).1
  · intro h T ρ hρ
    obtain ⟨hz,hp,_⟩ := mem_cutoff.mp hρ
    have hmem : ρ ∈ fiber ρ.im := Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz,hp,le_rfl⟩,rfl⟩
    exact (frequently_quarticContour_nonpos_iff _).mp (h ρ hz hp) ρ hmem

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells

open RiemannResearch.Analysis.FixedZeroContourPassage
open RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.eventually_quarticContour_eq_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_quarticContour_eq_squares

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.quarticContour_normalized_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarticContour_normalized_limit

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.cofinalMeanBound_iff_quarticContour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinalMeanBound_iff_quarticContour

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.excess_cofinalMeanBound_iff_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms excess_cofinalMeanBound_iff_polynomial
