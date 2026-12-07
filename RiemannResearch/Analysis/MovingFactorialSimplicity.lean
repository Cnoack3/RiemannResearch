import RiemannResearch.Analysis.SparseFactorialSimplicity
import RiemannResearch.Analysis.DyadicGapContourVariance
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import RiemannResearch.Analysis.DyadicFujiiEndpointEstimate
import RiemannResearch.Analysis.DyadicAnchoredPairTransfer

/-!
# Moving microscopic windows and horizontal multiplicity

At a fixed height the finite triangular pair statistic is linear to the right
of zero up to the first distinct positive gap. The observed second factorial
moment also contains a signed discrepancy from the two physical endpoints.
The uniform linear endpoint estimate permits division by arbitrarily small
positive unfolded widths. For the horizontal multiplicity convention see
Goldston, Lee, Schettler and Suriajaya, §7, <https://arxiv.org/abs/2503.15449>.
-/

noncomputable section
open Filter Set MeasureTheory Asymptotics Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ContourWindowExclusion
open DyadicGapVarianceDuality DyadicPrimeGapZeroMode OrdinateWindowVariance
open ActualZeroOrdinate ActualZeroCollisionCertificate PrimeCountingWindow
open DyadicHMHContour
open DyadicAnchoredSinePairs (tieMean tieMean_nonneg simpleCritical_of_dyadic_ties)

/-- Ordered distinct-label pairs per unit unfolded width for a uniform physical start. -/
def movingPairSlope (T r : ℝ) : ℝ := 2 * dyadicCoefficient T (r / scale T) 2 / r

theorem movingPairSlope_eq {T r : ℝ} (ht : 2 * Real.pi < T) (hr : 0 < r)
    (hn : (signedRanks T).Nonempty) :
    movingPairSlope T r =
      ((ranks T).card : ℝ) / (T * scale T) * (triangle T r / r) +
        endpointTerm T (r / scale T) / r := by
  rw [movingPairSlope, secondCoefficient_eq_variance (by linarith [Real.pi_gt_three])
    (div_nonneg hr.le (scale_pos ht).le), variance_eq_scaled_triangle ht hr.le hn]
  ring

theorem endpoint_per_unfolded_width {r : ℝ → ℝ}
    (hr : ∀ᶠ T in atTop, 0 < r T) (hw : ∀ᶠ T in atTop, r T / scale T ≤ 1) :
    Tendsto (fun T => endpointTerm T (r T / scale T) / r T) atTop (𝓝 0) := by
  obtain ⟨g, hg, hbound⟩ := endpointTerm_uniform_linear
  apply squeeze_zero_norm' _ (hg.div_atTop scale_atTop)
  filter_upwards [hr, hw, hbound, eventually_gt_atTop (2 * Real.pi)] with T hp hs h ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
  calc
    |endpointTerm T (r T / scale T)| / r T ≤ ((r T / scale T) * g T) / r T :=
      div_le_div_of_nonneg_right (h.2 _ (div_nonneg hp.le (scale_pos ht).le) hs) hp.le
    _ = g T / scale T := by field_simp [hp.ne', (scale_pos ht).ne']

private theorem tie_eq_box :
    ∀ᶠ T : ℝ in atTop, tieMean T = actualIntervalMean T 0 0 := by
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T ht
  simpa only [DyadicAnchoredSinePairs.boxMean_zero, zero_mul, neg_zero] using
    (boxMean_eq_rescaled (q := 0) ht le_rfl)

private theorem ties_of_moving_pairs {r : ℝ → ℝ} (hr : ∀ᶠ T in atTop, 0 < r T)
    (hw : ∀ᶠ T in atTop, r T / scale T ≤ 1)
    (h : Tendsto (fun T => movingPairSlope T (r T)) atTop (𝓝 0)) :
    Tendsto tieMean atTop (𝓝 0) := by
  let I := fun T : ℝ => ((ranks T).card : ℝ) / (T * scale T)
  have hI : Tendsto I atTop (𝓝 1) := contour_scale_intensity
  have he := endpoint_per_unfolded_width hr hw
  have hu : Tendsto (fun T => movingPairSlope T (r T) - endpointTerm T (r T / scale T) / r T)
      atTop (𝓝 0) := by simpa using h.sub he
  have hv : Tendsto (fun T => I T * tieMean T) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hu
    · filter_upwards [hI.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with T ht
      exact mul_nonneg ht.le (tieMean_nonneg T)
    · filter_upwards [hr, tie_eq_box, eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty,
        hI.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with T hp ht hT hn hi
      rw [ht, movingPairSlope_eq hT hp hn, add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_left (equalHeight_le_triangle T hp) hi.le
  have hh := hv.div hI one_ne_zero
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [hI.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with T ht
  change (I T * tieMean T) / I T = tieMean T
  field_simp [ht.ne']

/-- One height-dependent width suffices. Positivity and the physical upper
bound are only required eventually. -/
theorem hmh_and_density_of_moving_pairs {r : ℝ → ℝ} (hr : ∀ᶠ T in atTop, 0 < r T)
    (hw : ∀ᶠ T in atTop, r T / scale T ≤ 1)
    (h : Tendsto (fun T => movingPairSlope T (r T)) atTop (𝓝 0)) :
    ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ) ^ 2)
        ~[atTop] (fun T : ℝ => (Ncount 0 T : ℝ))) ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2 * T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2 * T) : ℝ)) atTop (𝓝 1) := by
  have hz := ties_of_moving_pairs hr hw h
  refine ⟨hmh_iff_signed_jump.mpr ?_, simpleCritical_of_dyadic_ties hz⟩
  have h1 : Tendsto (fun T => tieMean T + 1) atTop (𝓝 1) := by simpa using hz.add_const 1
  exact h1.congr' (eventually_ties_eq_horizontal.mono fun _ he => by linarith only [he])

/-- For every prescribed positive envelope, HMH is equivalent to one family of
observed second-factorial slopes tending to zero below that envelope. -/
theorem hmh_iff_moving_pairs_below (b : ℝ → ℝ) (hb : ∀ T, 0 < b T) :
    ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ) ^ 2)
        ~[atTop] (fun T : ℝ => (Ncount 0 T : ℝ))) ↔
    ∃ r : ℝ → ℝ, (∀ T, 0 < r T ∧ r T < min 1 (b T)) ∧
      Tendsto (fun T => movingPairSlope T (r T)) atTop (𝓝 0) := by
  have phys {r : ℝ → ℝ} (h : ∀ T, 0 < r T ∧ r T < min 1 (b T)) :
      ∀ᶠ T in atTop, r T / scale T ≤ 1 := by
    filter_upwards [scale_atTop.eventually_gt_atTop 1] with T ht
    exact (div_le_one (by linarith)).mpr (((h T).2.trans_le (min_le_left _ _)).le.trans ht.le)
  constructor
  · intro hm
    have select (T : ℝ) : ∃ r : ℝ, (0 < r ∧ r < min 1 (b T)) ∧
        triangle T r = r * actualIntervalMean T 0 0 := by
      have upper : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min 1 (b T) :=
        (Iio_mem_nhds (lt_min (by norm_num) (hb T)) : Iio (min 1 (b T)) ∈ 𝓝 (0 : ℝ))
          |> mem_nhdsWithin_of_mem_nhds
      have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
      obtain ⟨r, he, hp, hu⟩ := ((triangle_right_increment T 0).and (pos.and upper)).exists
      exact ⟨r, ⟨hp, hu⟩, by simpa only [triangle_zero, zero_add, sub_zero, neg_zero] using he⟩
    choose r hr he using select
    refine ⟨r, hr,?_⟩
    have hz : Tendsto tieMean atTop (𝓝 0) :=
      (by simpa using (hmh_iff_signed_jump.mp hm).sub_const 1 :
        Tendsto (fun T => horizontalMean T 0 0 - 1) atTop (𝓝 0)).congr'
        (eventually_ties_eq_horizontal.mono fun _ h => h.symm)
    have sep := endpoint_per_unfolded_width (Eventually.of_forall fun T => (hr T).1) (phys hr)
    have h0 := (contour_scale_intensity.mul hz).add sep
    simp only [mul_zero, add_zero] at h0
    apply h0.congr'
    filter_upwards [tie_eq_box, eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty]
      with T hbox ht hn
    rw [movingPairSlope_eq ht (hr T).1 hn, he, ← hbox]
    field_simp [(hr T).1.ne']
  · rintro ⟨r, hr, h⟩
    exact (hmh_and_density_of_moving_pairs (Eventually.of_forall fun T => (hr T).1)
      (phys hr) h).1

#print axioms hmh_iff_moving_pairs_below
#print axioms hmh_and_density_of_moving_pairs
end RiemannResearch.Analysis.ContourWindowExclusion
