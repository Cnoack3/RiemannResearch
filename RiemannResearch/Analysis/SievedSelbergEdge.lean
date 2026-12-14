import RiemannResearch.Analysis.SievedPrimeLandau
import RiemannResearch.Analysis.MicroscopicSelbergCriterion

/-! # Unconditional removal of the full Selberg edge

Above √T we apply the sieved contour bound. The remaining prefix is
short enough for the earlier real-base Landau estimate. The conclusion
is in total variation and holds at every fixed positive real width.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy ZeroOrdinate GeneralFrequencyFMZ
open MontgomeryPositiveGap ActualZeroCollisionCertificate

theorem sieved_mode_band :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ p ∈ primeCutoff (2 * T), Real.sqrt T < p →
      |modeError T p| ≤ C * Real.sqrt p * (2*Real.log T*(1+Real.log (2*Real.log T))) := by
  obtain ⟨C,hC,hh⟩ := sieved_landau_band
  obtain ⟨U,hU⟩ := eventually_atTop.1 hh
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (9:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2*U),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hU' hL
  intro p hp hsmall
  obtain ⟨hm, hp'⟩ := Finset.mem_filter.mp hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) < p := by linarith
  have hv := Real.log_pos hp1
  have ht : (0 : ℝ) < T := by linarith
  have hpT := (Nat.le_floor_iff (by positivity : 0 ≤ 2*T)).mp (Finset.mem_Ioc.mp hm).2
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ T by linarith)
  have hup := Real.log_le_log hp0 hpT
  rw [Real.log_mul (by norm_num) ht.ne'] at hup
  have hlow := Real.log_le_log (Real.sqrt_pos.mpr ht) hsmall.le
  rw [Real.log_sqrt ht.le] at hlow
  have hb : Real.log (T+3) ≤ 4*Real.log p := by
    have h := Real.log_le_log (by linarith : 0 < T+3) (show T+3 ≤ 2*T by linarith)
    rw [Real.log_mul (by norm_num) ht.ne'] at h
    linarith
  have hpl : Real.log p ≤ 2*Real.log T := by linarith
  have hlo := Real.log_le_log hv hpl
  have hband := hU (Real.log p) (by linarith) p hp'.pos rfl T hT hb
  have hs := Real.sqrt_pos.mpr hp0
  have he : Real.exp (Real.log p / 2) = Real.sqrt p := by
    rw [← Real.log_sqrt hp0.le, Real.exp_log hs]
  have hx := hband
  rw [classicalKernel,sub_self,finitePhaseKernel_zero,sub_zero,he,Real.exp_log hp0] at hx
  have hmain : ((Real.sqrt p : ℝ) : ℂ) *
      ((T * rationalLandauMain p 1 : ℝ) : ℂ) =
      (((ArithmeticFunction.vonMangoldt p : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (T : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [rationalLandauMain_eq_vonMangoldt_div_sqrt (by decide) hp'.one_lt]
    simp only [one_dvd, if_true, Nat.div_one, Nat.cast_one, div_one]
    field_simp [Real.pi_ne_zero, hs.ne']
  rw [← hmain, ← mul_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hx
  apply (Complex.abs_re_le_norm _).trans
  apply (mul_le_mul_iff_right₀ hs).mp
  apply hx.trans
  have hmul : Real.log p * (1+Real.log (Real.log p)) ≤
      2*Real.log T * (1+Real.log (2*Real.log T)) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (show 1+Real.log (Real.log p) ≤ 1+Real.log (2*Real.log T) by linarith) hv.le)
    exact mul_le_mul_of_nonneg_right hpl
      (by linarith [Real.log_nonneg (by linarith : 1 ≤ 2*Real.log T)])
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul hp0.le) hC.le).trans_eq
  linear_combination -C * (2*Real.log T*(1+Real.log (2*Real.log T))) * Real.sq_sqrt hp0.le

private theorem sieved_edge_sum_le {T C : ℝ} (hT : 1 < T) (hC : 0 ≤ C)
    (s : Finset ℕ) (hsub : s ⊆ primeCutoff (2 * T))
    (hb : ∀ p ∈ s, |modeError T p| ≤ C * Real.sqrt p * (Real.log T) ^ 2)
    (Y : ℝ) (hY : 0 ≤ Y)
    (hs : ∀ p ∈ s, (p : ℝ) ≤ Y) :
    ∑ p ∈ s, |edgeWeight T p| ≤ C * (Real.log 4 + 4) * Y / T := by
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hp (p : ℕ) (hmem : p ∈ s) : p.Prime := (Finset.mem_filter.mp (hsub hmem)).2
  calc
    _ ≤ ∑ p ∈ s, C / T * ArithmeticFunction.vonMangoldt p := by
      apply Finset.sum_le_sum
      intro p hmem
      have hlp := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast (hp p hmem).one_lt)
      have hr := Real.sqrt_pos.mpr (show 0 < (p : ℝ) by exact_mod_cast (hp p hmem).pos)
      rw [edgeWeight, abs_mul, abs_of_pos (by positivity :
        0 < Real.log p / (T * Real.sqrt p * (Real.log T) ^ 2)),
        ArithmeticFunction.vonMangoldt_apply_prime (hp p hmem)]
      apply (mul_le_mul_of_nonneg_left (hb p hmem) (by positivity :
        0 ≤ Real.log p / (T * Real.sqrt p * (Real.log T) ^ 2))).trans_eq
      field_simp [hr.ne', hl.ne', ht.ne']
    _ = C / T * ∑ p ∈ s, ArithmeticFunction.vonMangoldt p := (Finset.mul_sum ..).symm
    _ ≤ C / T * ((Real.log 4 + 4) * Y) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (Zeta23.Cheb.sum_vonMangoldt_le hY)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hmem
        exact Finset.mem_Ioc.mpr ⟨(hp p hmem).pos, Nat.le_floor (hs p hmem)⟩
      · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by ring

/-- Quantitative prefix and upper-band bounds combined. -/
theorem edge_variation_estimate :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∑ p ∈ primeCutoff (2 * T), |edgeWeight T p| ≤
        K / Real.sqrt T + C * ((1+Real.log (2*Real.log T))/(2*Real.log T)) := by
  obtain ⟨K,hK,hk⟩ := edge_mass_bound
  obtain ⟨C,hC,hc⟩ := sieved_mode_band
  refine ⟨K,8*C*(Real.log 4+4),hK,by positivity,?_⟩
  filter_upwards [hk,hc,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hlow hhigh hT hL
  have ht := zero_lt_one.trans hT
  have hs := Real.sqrt_pos.mpr ht
  have hl := Real.log_pos hT
  have hv := Real.log_nonneg (by linarith : 1 ≤ 2*Real.log T)
  let f := fun p : ℕ => (p:ℝ) ≤ Real.sqrt T
  let t := (primeCutoff (2 * T)).filter (fun p => ¬ f p)
  let D := 4*C*((1+Real.log (2*Real.log T))/(2*Real.log T))
  have hd : 0 ≤ D := by dsimp [D]; positivity
  rw [← Finset.sum_filter_add_sum_filter_not _ f]
  apply add_le_add
  · apply (hlow _ (Finset.filter_subset _ _) (Real.sqrt T) hs.le
      (fun _ hp => (Finset.mem_filter.mp hp).2)).trans_eq
    rw [div_eq_div_iff ht.ne' hs.ne',mul_assoc,Real.mul_self_sqrt ht.le]
  · have hb (p : ℕ) (hp : p ∈ t) : |modeError T p| ≤ D * Real.sqrt p * (Real.log T) ^ 2 := by
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hp
      apply (hhigh p hm (lt_of_not_ge hn)).trans_eq
      dsimp [D]
      field_simp
      ring
    have hup (p : ℕ) (hp : p ∈ t) : (p : ℝ) ≤ 2*T :=
      (Nat.le_floor_iff (by positivity : 0 ≤ 2*T)).mp
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
    apply (sieved_edge_sum_le hT hd t (Finset.filter_subset _ _) hb _ (by positivity) hup).trans_eq
    dsimp [D]
    field_simp
    ring

theorem edge_variation_tendsto :
    Tendsto (fun T => ∑ p ∈ primeCutoff (2 * T), |edgeWeight T p|) atTop (𝓝 0) := by
  obtain ⟨K,C,_,_,hh⟩ := edge_variation_estimate
  have ht : Tendsto (fun T : ℝ => 2*Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  have h₁ : Tendsto (fun T => K / Real.sqrt T) atTop (𝓝 0) := by
    exact Real.tendsto_sqrt_atTop.const_div_atTop K
  have h₂ : Tendsto (fun T : ℝ => (1+Real.log (2*Real.log T))/(2*Real.log T)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,add_div,one_div,zero_add] using
      (tendsto_inv_atTop_zero.comp ht).add (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht)
  have h := h₁.add (h₂.const_mul C)
  rw [mul_zero,add_zero] at h
  exact squeeze_zero' (Eventually.of_forall fun T => Finset.sum_nonneg fun _ _ => abs_nonneg _) hh h

theorem edgeMass_tendsto_zero : Tendsto edgeMass atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ edge_variation_tendsto
  filter_upwards with T
  rw [Real.norm_eq_abs,edgeMass]
  exact Finset.abs_sum_le_sum_abs _ _

theorem landauError_tendsto_zero (q : ℝ) :
    Tendsto (fun T => landauError T q) atTop (𝓝 0) := by
  simpa only [mul_zero,add_zero,sub_add_cancel] using
    (landauError_sub_edge_tendsto q).add (edgeMass_tendsto_zero.const_mul (response q 1))

theorem mixed_sub_horizontal_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => incrementCovariance T (shift T q) (remainder T) (fullPrime T) -
      horizontalTrace T (shift T q) (primeCutoff (2 * T))) atTop (𝓝 0) := by
  simpa only [mul_zero,sub_zero,add_sub_cancel_right] using
    (mixed_sub_horizontal_add_edge hq).sub (edgeMass_tendsto_zero.const_mul (response q 1))

theorem full_remainder_comparison {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => pureArgumentWidthMoment T q -
      (lowVariance q + remainderTrace T q)) atTop (𝓝 0) := by
  have h := (actual_remainder_comparison hq).sub (edgeMass_tendsto_zero.const_mul (2*response q 1))
  rw [mul_zero,sub_zero] at h
  apply h.congr
  intro T
  ring

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.edge_variation_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge_variation_tendsto

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.full_remainder_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_remainder_comparison

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
