import RiemannResearch.Analysis.ConsecutiveOrdinatePassage
import RiemannResearch.Analysis.ActualPrimeFieldAiryTransfer
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.UniformLabelLimits

/-! # Consecutive-ordinate transfer on the cubic prime mesh
The single-ordinate marginal is the input supplied by the existing
KMT and Brownian last-passage transfer. The change of sampling and its error
are proved for actual zeta zero occurrences. -/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.Chronological
open ActualZeroOrdinate ActualInfinitePrimeTorus SharedArray

private theorem rows_le_loglog {T : ℝ} (h : 1 ≤ Real.log (Real.log T)) :
    (rows T:ℝ) ≤ Real.log (Real.log T) :=
  (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans h) (1/5:ℝ))).trans
    (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1/5:ℝ) ≤ 1))

private theorem lag_small : Tendsto (fun T => ((rows T-1:ℕ):ℝ)/Real.log T) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (by simpa using loglog_power_over_log 1)
  · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T ht
    positivity
  · filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hx ht
    exact div_le_div_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (rows_le_loglog hx)) ht.le

theorem starts_fraction : Tendsto (fun T => (starts T:ℝ)/(Ncount 0 T:ℝ)) atTop (𝓝 1) :=
  validFraction_tendsto (fun T => rows T-1) lag_small

theorem starts_atTop : Tendsto starts atTop atTop := by
  have hN : Tendsto (fun T => Ncount 0 T) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨U,hU,_⟩ := ThreePrimeFirstGap.exists_cutoff_ordinate b
    filter_upwards [eventually_ge_atTop U] with T hT
    exact hU.le.trans (Ncount_mono le_rfl hT)
  apply tendsto_atTop.2
  intro b
  filter_upwards [starts_fraction.eventually_const_le (by norm_num : (1/2:ℝ)<1),
    hN.eventually_ge_atTop (2*b), eventually_count_pos] with T h hcount hp
  have hr := (le_div_iff₀ (by exact_mod_cast hp : 0 < (Ncount 0 T:ℝ))).mp h
  have hb : 2*(b:ℝ) ≤ (Ncount 0 T:ℝ) := by exact_mod_cast hcount
  exact_mod_cast (by linarith : (b:ℝ) ≤ (starts T:ℝ))

def speed (T : ℝ) := edgeSpeed (rows T) (mesh T) (dimension (rows T) (mesh T))

private theorem speed_rows_le {T : ℝ} (hx : 1 ≤ Real.log (Real.log T)) (hn : 1 ≤ rows T) :
    speed T * (rows T:ℝ) ≤ 9*Real.sqrt 2*(Real.log (Real.log T))^8 := by
  let X := Real.log (Real.log T)
  let n := rows T
  have hX : 1 ≤ X := hx
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnx : (n:ℝ) ≤ X := rows_le_loglog hx
  have hp₁ : (n : ℝ) ^ (1/6 : ℝ) ≤ (n : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/6 : ℝ) ≤ 1))
  have hp := hp₁.trans hnx
  have hmesh : (mesh T:ℝ) = (n:ℝ)^3 := by simp [mesh,n]
  have hs : Real.sqrt (mesh T:ℝ) ≤ X^2 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨sq_nonneg _, ?_⟩
    rw [hmesh]
    calc
      _ ≤ X^3 := by gcongr
      _ ≤ X^4 := pow_le_pow_right₀ hX (by decide)
      _ = _ := by ring
  have hd : (dimension n (mesh T):ℝ) ≤ 3*X^4 := by
    simp only [dimension,Nat.cast_mul,Nat.cast_ofNat,hmesh]
    calc
      _ ≤ 3*X*X^3 := by gcongr
      _ = _ := by ring
  change 3*(n:ℝ)^(1/6:ℝ)*Real.sqrt (mesh T)*Real.sqrt 2*(dimension n (mesh T):ℝ)*(n:ℝ) ≤ _
  calc
    _ ≤ 3*X*(X^2)*Real.sqrt 2*(3*X^4)*X := by gcongr
    _ = _ := by dsimp [X]; ring

/-- This one rate pays for all n consecutive rows, including the one-label
reanchoring needed by the gap joining. -/
theorem edge_lag_rate : Tendsto (fun T => speed T * (rows T:ℝ) * T / (starts T:ℝ)) atTop (𝓝 0) := by
  obtain ⟨c,hc,hcount⟩ := exists_count_normalization
  have hbase : Tendsto (fun T => speed T * (rows T:ℝ) * T / (Ncount 0 T:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa using (loglog_power_over_log 8).const_mul (9*Real.sqrt 2/c))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
      exact div_nonneg (mul_nonneg (mul_nonneg (edgeSpeed_nonneg _ _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) ht.le) (Nat.cast_nonneg _)
    · filter_upwards [hcount,eventually_gt_atTop (1:ℝ),cubic_schedule_limits.rows_atTop.eventually_ge_atTop 1,
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with T hN ht hn hx
      have hT := zero_lt_one.trans ht
      have hl := Real.log_pos ht
      calc
        _ ≤ (9*Real.sqrt 2*Real.log (Real.log T)^8*T) / (c*T*Real.log T) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (speed_rows_le hx hn) hT.le)
            (by positivity) hN
        _ = _ := by field_simp
  apply (show Tendsto _ atTop (𝓝 (0:ℝ)) from by simpa using hbase.div starts_fraction one_ne_zero).congr'
  filter_upwards [eventually_count_pos,starts_atTop.eventually_gt_atTop 0] with T hn hs
  have hN : (Ncount 0 T:ℝ) ≠ 0 := by positivity
  have hS : (starts T:ℝ) ≠ 0 := by positivity
  change (speed T * (rows T : ℝ) * T / (Ncount 0 T : ℝ)) / ((starts T : ℝ) / (Ncount 0 T : ℝ)) =
    speed T * (rows T : ℝ) * T / (starts T : ℝ)
  field_simp

variable (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder)

theorem mean_error_tendsto : Tendsto (fun T =>
    (∑ j ∈ Finset.range (starts T), dist (actualField K order T j) (anchorField K order T j)) /
      (starts T:ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun T => by positivity) _ edge_lag_rate
  filter_upwards [eventually_gt_atTop (0:ℝ),cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,
    compact_duration K] with T ht hn hc
  apply (valid_mean_error_le K order T ht.le hn (Nat.cast_nonneg _)
    (fun i _ hr => logCell_le_dimension i hr) hc).trans
  have hs : 0 ≤ speed T := edgeSpeed_nonneg _ _ (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) hs) ht.le) (Nat.cast_nonneg _)

theorem mean_reanchor_tendsto : Tendsto (fun T =>
    (∑ j ∈ Finset.range (starts T), dist (anchorField K order T (j+1)) (anchorField K order T j)) /
      (starts T:ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun T => by positivity) _ edge_lag_rate
  filter_upwards [eventually_gt_atTop (0:ℝ),cubic_schedule_limits.rows_atTop.eventually_ge_atTop 1,
    compact_duration K,eventually_count_pos] with T ht hn hc hN
  let γ := cutoffOrdinate T
  have hmono : Monotone γ := cutoffOrdinate_monotone T
  have h0 := (cutoffOrdinate_bounds hN).1
  have hsum := OrdinateLagPhase.lag_gap_sum_le γ hmono (starts T) 1
  have hgt : (∑ i ∈ Finset.range (starts T), (γ (i+1)-γ i)) ≤ T := by
    have he := cutoffOrdinate_le T (starts T+1)
    change ∑ i ∈ Finset.range (starts T), (γ (i+1)-γ i) ≤ T
    have h := hsum
    simp only [Nat.cast_one,one_mul] at h
    exact h.trans (by dsimp [γ]; linarith)
  have hs := edgeSpeed_nonneg (rows T) (mesh T) (Nat.cast_nonneg (α := ℝ) (dimension (rows T) (mesh T)))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ j ∈ Finset.range (starts T), speed T * (γ (j+1)-γ j) := by
      apply Finset.sum_le_sum
      intro j _
      have hd := sub_nonneg.mpr (hmono (Nat.le_succ j))
      simp only [anchorField, ← constant_field]
      apply field_dist_le K order hn _ _ (Nat.cast_nonneg _) hd (fun i _ hr => logCell_le_dimension i hr) _ hc
      intro i
      change |γ (j+1) - γ j| ≤ γ (j+1) - γ j
      exact (abs_of_nonneg hd).le
    _ = speed T * ∑ j ∈ Finset.range (starts T), (γ (j+1)-γ j) := by rw [Finset.mul_sum]
    _ ≤ speed T * T := mul_le_mul_of_nonneg_left hgt hs
    _ ≤ _ := by
      have h1 : (1:ℝ) ≤ rows T := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hs h1) ht.le

variable [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

theorem anchor_law_tendsto (sheet : ProbabilityMeasure C(K, ℝ))
    (h : Tendsto (fun T => sampleLaw T (observation K .orbit order T)) atTop (𝓝 sheet)) :
    Tendsto (fun T => UniformLabels.law (starts T) (anchorField K order T)) atTop (𝓝 sheet) := by
  refine UniformLabels.trim _ ?_ starts_fraction ?_
  · filter_upwards [starts_atTop.eventually_gt_atTop 0] with T hp
    exact ⟨hp,Nat.sub_le _ _⟩
  · apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    intro f hb hl
    have hh := tendsto_iff_forall_lipschitz_integral_tendsto.mp h f hb hl
    apply hh.congr'
    obtain ⟨L,hL⟩ := hl
    filter_upwards [eventually_count_pos] with T hN
    change (∫ z, f z ∂(sampleLaw T (observation K .orbit order T))) =
      ∫ z, f z ∂(UniformLabels.law (Ncount 0 T) (anchorField K order T))
    rw [integral_sampleLaw _ hN _ _ hL.continuous,
      UniformLabels.integral_law _ hN _ _ hL.continuous.measurable]
    simp_rw [observation_orbit]
    unfold anchorField
    exact congrArg (fun a : ℝ => a / (Ncount 0 T : ℝ))
      (cutoffOrdinate_sum T (fun y => f (restrictedField K (rows T) (mesh T) y order))).symm

/-- The actual chronological field has the same compact-field law as the
one-ordinate prime passage in the DOV normalization. -/
theorem actual_law_tendsto (sheet : ProbabilityMeasure C(K, ℝ))
    (h : Tendsto (fun T => sampleLaw T (observation K .orbit order T)) atTop (𝓝 sheet)) :
    Tendsto (fun T => UniformLabels.law (starts T) (actualField K order T)) atTop (𝓝 sheet) :=
  UniformLabels.transfer _ _ (starts_atTop.eventually_gt_atTop 0) (mean_error_tendsto K order)
    (anchor_law_tendsto K order sheet h)

/-- Joint convergence to the diagonal expresses the common realization. -/
theorem actual_anchor_joint_tendsto (sheet : ProbabilityMeasure C(K, ℝ))
    (h : Tendsto (fun T => sampleLaw T (observation K .orbit order T)) atTop (𝓝 sheet)) :
    Tendsto (fun T => UniformLabels.law (starts T) (fun j => (actualField K order T j,anchorField K order T j)))
      atTop (𝓝 (sheet.map (f := fun a => (a,a)) (continuous_id.prodMk continuous_id).measurable.aemeasurable)) := by
  have ha := anchor_law_tendsto K order sheet h
  have hdiag := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ha (continuous_id.prodMk continuous_id)
  have hd : Tendsto (fun T => UniformLabels.law (starts T)
      (fun j => (anchorField K order T j, anchorField K order T j))) atTop
      (𝓝 (sheet.map (f := fun a => (a, a))
        (continuous_id.prodMk continuous_id).measurable.aemeasurable)) := by
    apply hdiag.congr
    intro T
    exact UniformLabels.map_law _ _ (continuous_id.prodMk continuous_id).measurable
  apply UniformLabels.transfer _ _ (starts_atTop.eventually_gt_atTop 0) _ hd
  simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using mean_error_tendsto K order

theorem actual_law_of_strong_rows {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (brownian : ℝ → ProbabilityMeasure C(K, ℝ))
    (sheet : ProbabilityMeasure C(K, ℝ)) (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hB : Tendsto brownian atTop (𝓝 sheet)) :
    Tendsto (fun T => UniformLabels.law (starts T) (actualField K order T)) atTop (𝓝 sheet) := by
  apply actual_law_tendsto K order sheet
  simpa only [orbit_sampleLaw] using (orbit_and_minimum_of_strong_rows K μ order brownian sheet s hB).1

#print axioms valid_mean_error_le
#print axioms actual_law_of_strong_rows

end RiemannResearch.Analysis.PrimePhasePassage.Chronological
