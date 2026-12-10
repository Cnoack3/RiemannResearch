import RiemannResearch.Analysis.DyadicCentralMass

/-! # The central atom seen by Fourier tests
Continuity is needed only at the origin. The test may grow at infinity.
The result uses the actual dyadic zeta occurrences and the actual Cauchy row.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder

theorem central_signed_test {ι : Type*} {l : Filter ι} {T Y : ι → ℝ}
    (ht : Tendsto T l atTop) (hy : Tendsto Y l atTop)
    (hr : Tendsto (fun i => (Y i)^3/(T i)^2) l (𝓝 0))
    (w : ℝ → ℂ) (hw : AEStronglyMeasurable w volume) (hw0 : ContinuousAt w 0) :
    Tendsto (fun i => ∫ u in -(centralRadius (T i) (Y i))..centralRadius (T i) (Y i),
      w u*(rawPower (T i) u-complexPower (T i) u)) l (𝓝 (w 0)) := by
  let r := fun i => centralRadius (T i) (Y i)
  let a := fun i => ∫ u in -(r i)..r i, ‖rawPower (T i) u‖
  let c := fun i => ∫ u in -(r i)..r i, ‖complexPower (T i) u‖
  let m := ‖w 0‖+1
  let v := fun i => ∫ u in -(r i)..r i, w u*(rawPower (T i) u-complexPower (T i) u)
  have hrad : Tendsto r l (𝓝 0) := centralRadius_tendsto ht hy hr
  have ha : Tendsto a l (𝓝 1) := central_raw_mass_tendsto ht hy hr
  have hc : Tendsto c l (𝓝 0) := central_comparison_absolute_mass ht hy hr
  have hmc : Tendsto (fun i => m*c i) l (𝓝 0) := by simpa only [mul_zero] using hc.const_mul m
  have hdiff : Tendsto (fun i => v i-w 0*(a i:ℂ)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hsmall : 0 < min (ε/4) 1 := lt_min (by positivity) zero_lt_one
    obtain ⟨δ,hδ,hwd⟩ := Metric.continuousAt_iff.mp hw0 (min (ε/4) 1) hsmall
    filter_upwards [ht.eventually_gt_atTop 1,hy.eventually_ge_atTop 0,hrad.eventually_lt_const hδ,
      ha.eventually_le_const (by norm_num : (1:ℝ)<2),hmc.eventually_lt_const (by positivity : 0<ε/4)]
      with i hT hY hri hai hci
    have hr0 : 0 ≤ r i := div_nonneg hY (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le)
    have hab : -r i ≤ r i := by linarith
    have hlocal (u : ℝ) (hu : u ∈ Icc (-(r i)) (r i)) :
        ‖w u-w 0‖ ≤ ε/4 ∧ ‖w u‖ ≤ m := by
      have hlt : dist u 0 < δ := by rw [Real.dist_eq,sub_zero]; exact (abs_le.mpr hu).trans_lt hri
      have Hz := hwd hlt
      rw [dist_eq_norm] at Hz
      have h1 := Hz.le.trans (min_le_right _ _)
      refine ⟨Hz.le.trans (min_le_left _ _),?_⟩
      have hn := norm_add_le (w u-w 0) (w 0)
      rw [sub_add_cancel] at hn
      dsimp [m]; linarith
    have hiw : IntervalIntegrable w volume (-(r i)) (r i) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      have hi : IntervalIntegrable (fun _ : ℝ => m) volume (-(r i)) (r i) := intervalIntegrable_const
      apply hi.1.mono' hw.restrict
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (hlocal u (Ioc_subset_Icc_self hu)).2
    have hraw := actual_raw_continuous hT.le
    have hcm := continuous_complexPower (T i)
    have h1 : IntervalIntegrable (fun u => w u*(rawPower (T i) u-complexPower (T i) u)) volume (-(r i)) (r i) :=
      hiw.mul_continuousOn (hraw.sub hcm).continuousOn
    have h2 : IntervalIntegrable (fun u => w 0*rawPower (T i) u) volume (-(r i)) (r i) :=
      (hraw.intervalIntegrable (-(r i)) (r i)).const_mul (w 0)
    have he : v i-w 0*(a i:ℂ) =
        ∫ u in -(r i)..r i, w u*(rawPower (T i) u-complexPower (T i) u)-w 0*rawPower (T i) u := by
      rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const_mul]
      dsimp [v,a]
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [central_raw_ofReal]
    have hb : ‖v i-w 0*(a i:ℂ)‖ ≤ (ε/4)*a i + m*c i := by
      rw [he]
      have Hb : IntervalIntegrable (fun u => (ε/4)*‖rawPower (T i) u‖) volume (-(r i)) (r i) :=
        (hraw.norm.intervalIntegrable (-(r i)) (r i)).const_mul (ε/4)
      have Hc : IntervalIntegrable (fun u => m*‖complexPower (T i) u‖) volume (-(r i)) (r i) :=
        (hcm.norm.intervalIntegrable (-(r i)) (r i)).const_mul m
      apply (intervalIntegral.norm_integral_le_of_norm_le hab (g := fun u =>
        (ε/4)*‖rawPower (T i) u‖+m*‖complexPower (T i) u‖) ?_ (Hb.add Hc)).trans_eq ?_
      · apply Eventually.of_forall
        intro u hu
        obtain ⟨huw,hwm⟩ := hlocal u (Ioc_subset_Icc_self hu)
        rw [show w u*(rawPower (T i) u-complexPower (T i) u)-w 0*rawPower (T i) u =
          (w u-w 0)*rawPower (T i) u-w u*complexPower (T i) u by ring]
        apply (norm_sub_le _ _).trans
        simp only [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right huw (norm_nonneg _)) (mul_le_mul_of_nonneg_right hwm (norm_nonneg _))
      · rw [intervalIntegral.integral_add Hb Hc,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    rw [dist_zero_right]
    have hmul := mul_le_mul_of_nonneg_left hai (by positivity : 0≤ε/4)
    linarith
  have haC := Complex.continuous_ofReal.continuousAt.tendsto.comp ha
  simpa only [Complex.ofReal_one,mul_one,zero_add,sub_add_cancel,Function.comp_def] using
    hdiff.add (haC.const_mul (w 0))

theorem central_signed_mass {ι : Type*} {l : Filter ι} {T Y : ι → ℝ}
    (ht : Tendsto T l atTop) (hy : Tendsto Y l atTop)
    (hr : Tendsto (fun i => (Y i)^3/(T i)^2) l (𝓝 0)) :
    Tendsto (fun i => ∫ u in -(centralRadius (T i) (Y i))..centralRadius (T i) (Y i),
      rawPower (T i) u-complexPower (T i) u) l (𝓝 1) := by
  simpa only [one_mul] using central_signed_test ht hy hr (fun _ => (1:ℂ)) aestronglyMeasurable_const continuousAt_const

theorem sqrt_radius_cubic_budget :
    Tendsto (fun t : ℝ => (Real.sqrt t)^3/t^2) atTop (𝓝 0) := by
  apply (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  dsimp only [Function.comp_apply]
  calc
    (Real.sqrt t)⁻¹ = (Real.sqrt t)^3/((Real.sqrt t)^2)^2 := by field_simp [(Real.sqrt_pos.mpr ht).ne'] <;> ring
    _ = _ := by rw [Real.sq_sqrt ht.le]

theorem central_signed_test_sqrt (w : ℝ → ℂ) (hw : AEStronglyMeasurable w volume) (hw0 : ContinuousAt w 0) :
    Tendsto (fun T : ℝ => ∫ u in -(centralRadius T (Real.sqrt T))..centralRadius T (Real.sqrt T),
      w u*(rawPower T u-complexPower T u)) atTop (𝓝 (w 0)) :=
  central_signed_test tendsto_id Real.tendsto_sqrt_atTop sqrt_radius_cubic_budget w hw hw0

/-- Every constant strictly below one is eventually a lower bound for the
whole unit band's absolute discrepancy. -/
theorem unit_band_absolute_lower {a : ℝ} (ha : a < 1) :
    ∀ᶠ T : ℝ in atTop, a < ∫ u in (-(1:ℝ))..1, ‖rawPower T u-complexPower T u‖ := by
  have hm := (central_signed_mass tendsto_id Real.tendsto_sqrt_atTop sqrt_radius_cubic_budget).norm
  simp only [norm_one] at hm
  have hR := centralRadius_tendsto tendsto_id Real.tendsto_sqrt_atTop sqrt_radius_cubic_budget
  have hml : ∀ᶠ T : ℝ in atTop, a < ‖∫ u in -(centralRadius T (Real.sqrt T))..centralRadius T (Real.sqrt T),
      rawPower T u-complexPower T u‖ := hm.eventually (Ioi_mem_nhds ha)
  filter_upwards [hml,hR.eventually_le_const zero_lt_one,eventually_gt_atTop (1:ℝ)]
    with T hmass hle hT
  let r := centralRadius T (Real.sqrt T)
  have hr : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le)
  have hr1 : r ≤ 1 := hle
  have hg := ((actual_raw_continuous hT.le).sub (continuous_complexPower T)).norm
  exact hmass.trans_le ((intervalIntegral.norm_integral_le_integral_norm (by linarith : -r ≤ r)).trans
    (intervalIntegral.integral_mono_interval (by linarith : -(1:ℝ) ≤ -r) (by linarith : -r ≤ r) hr1
      (Eventually.of_forall fun _ => norm_nonneg _) (hg.intervalIntegrable _ _)))

end RiemannResearch.Analysis.DyadicSignedPairRemainder
