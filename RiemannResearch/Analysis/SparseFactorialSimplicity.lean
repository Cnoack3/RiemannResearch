import RiemannResearch.Analysis.SineContourWindowExclusion
import RiemannResearch.Analysis.DyadicSparseContourBound
import RiemannResearch.Analysis.DyadicHMHContour
import RiemannResearch.Analysis.TranslatedSlitPairs

/-!
# Sparse second factorial upper bounds and simple critical zeros

An upper comparison with the order-two sine determinant on arbitrarily small
fixed windows suffices. Even the vanishing of the normalized second factorial
upper bound at one fixed strike per tolerance suffices. Both are conditions
on the actual occurrences; neither comparison is proved here.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23 Asymptotics
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ContourWindowExclusion
open DyadicGapVarianceDuality DyadicPrimeGapZeroMode OrdinateWindowVariance
open ActualZeroOrdinate ActualZeroCollisionCertificate PrimeCountingWindow

/-- The second factorial moment with the observed dyadic mean and variance. -/
theorem secondCoefficient_eq_variance {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h) :
    2 * dyadicCoefficient T h 2 = variance T h + (mean T h)^2 - mean T h := by
  let W := windowCount (labels T h) (coord T h) T h
  have hw : count T h = W := funext (count_eq_window ht.le hh)
  have hc : Integrable W := windowCount_integrable _ _ _ _
  have hc2 : Integrable (fun v => W v ^ 2) := windowCount_sq_integrable _ _ _ _
  have hp : (Ioc 0 T).indicator (choices T h 2) = (fun v => (W v ^ 2 - W v)/2) := by
    funext v
    rw [← hw]
    by_cases hv : v ∈ Ioc 0 T
    · rw [indicator_of_mem hv, choices_at_start hv, TranslatedSlitPairs.choose_two_cast,
        count, indicator_of_mem hv]
    · simp [count,hv]
  have hbin : dyadicCoefficient T h 2 = ((∫ v, W v ^ 2) - ∫ v, W v)/2/T := by
    unfold dyadicCoefficient
    rw [← integral_indicator measurableSet_Ioc, hp, integral_div, integral_sub hc2 hc]
  have hv : variance T h =
      ((∫ v, W v ^ 2) - (2 * mean T h) * (∫ v, W v) + (mean T h)^2*T)/T := by
    unfold variance
    rw [hw]
    change (∫ v, centeredCount (labels T h) (coord T h) T h (mean T h) v ^ 2)/T = _
    rw [integral_centeredCount_sq, max_eq_left ht.le]
  have hmean : (∫ v, W v) = mean T h * T := by
    rw [← hw, mean, div_mul_cancel₀ _ ht.ne']
  rw [hbin, hv, hmean]
  field_simp [ht.ne'] <;> ring

/-- One positive fixed strike per tolerance, with a sublinear bound in the strike. -/
def SparseSecondUpper : Prop :=
  ∀ c : ℝ, 0 < c → ∃ r : ℝ, 0 < r ∧ ∀ᶠ T : ℝ in atTop,
    dyadicCoefficient T (r / scale T) 2 ≤ c*r

theorem sparseSecond_iff_variance : SparseSecondUpper ↔ SparseVarianceUpper := by
  constructor
  · intro H c hc
    obtain ⟨r, hr, hcoeff⟩ := H (c/4) (by positivity)
    refine ⟨r,hr,?_⟩
    have hm := fixedWidth_mean hr.le
    have he := (hm.sub (hm.pow 2)).eventually_lt_const
      (lt_add_of_pos_right (r-r^2) (mul_pos (half_pos hc) hr))
    filter_upwards [hcoeff, he, eventually_gt_atTop (2*Real.pi)] with T hT herr ht
    have hi := secondCoefficient_eq_variance (by linarith [Real.pi_gt_three] : 0<T)
      (div_nonneg hr.le (scale_pos ht).le)
    change mean T (r/scale T) - (mean T (r/scale T))^2 < _ at herr
    linarith only [hi,hT,herr]
  · intro H c hc
    obtain ⟨r,hr,hw⟩ := H c hc
    refine ⟨r,hr,?_⟩
    have hm := fixedWidth_mean hr.le
    have he := ((hm.pow 2).sub hm).eventually_lt_const
      (lt_add_of_pos_right (r^2-r) (mul_pos hc hr))
    filter_upwards [hw, he, eventually_gt_atTop (2*Real.pi)] with T hT herr ht
    have hi := secondCoefficient_eq_variance (by linarith [Real.pi_gt_three] : 0<T)
      (div_nonneg hr.le (scale_pos ht).le)
    change (mean T (r/scale T))^2 - mean T (r/scale T) < _ at herr
    linarith only [hi,hT,herr]

/-- This one-sided comparison is needed only at order two along arbitrarily
small fixed positive widths. It is a substantive arithmetic premise. -/
def SparseSinePairUpper : Prop :=
  ∀ b : ℝ, 0 < b → ∃ r : ℝ, 0 < r ∧ r < b ∧ SineUpper r 2

theorem sparseSecond_of_sine_pair_upper (H : SparseSinePairUpper) : SparseSecondUpper := by
  intro c hc
  obtain ⟨r,hr,hc',hs⟩ := H c hc
  refine ⟨r,hr,?_⟩
  have hq : sineWindowCoefficient r 2 ≤ r^2/2 := by
    simpa [Nat.factorial] using (sineWindowCoefficient_bounds hr.le 2).2
  filter_upwards [hs (c*r/2) (by positivity)] with T hT
  nlinarith only [hT,hq,mul_lt_mul_of_pos_right hc' hr]

theorem horizontal_of_sparse_second (H : SparseSecondUpper) :
    ∀ c : ℝ, 0 < c → ∀ J : ℕ, ∃ j ≥ J, ∀ᶠ T : ℝ in atTop,
      horizontalMean T (-((1/2:ℝ)^j)) ((1/2:ℝ)^j) ≤ 1+c :=
  sparseVarianceUpper_iff_horizontal.mp (sparseSecond_iff_variance.mp H)

theorem hmh_and_density_of_sparse_second (H : SparseSecondUpper) :
    ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ))) ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ)/(Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2*T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2*T) : ℝ)) atTop (𝓝 1) := by
  have hv := sparseSecond_iff_variance.mp H
  refine ⟨DyadicHMHContour.hmh_iff_signed_jump.mpr ?_, density_one_of_sparse_variance_upper hv⟩
  apply (height_squares_of_sparseVarianceUpper hv).congr'
  filter_upwards [eventually_gt_atTop (2*Real.pi), eventually_anchor_nonempty] with T ht hn
  exact (horizontalJump_eq_height_squares ht hn).symm

#print axioms sparseSecond_iff_variance
#print axioms sparseSecond_of_sine_pair_upper
#print axioms hmh_and_density_of_sparse_second
end RiemannResearch.Analysis.ContourWindowExclusion
