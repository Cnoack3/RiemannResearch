import RiemannResearch.Analysis.PassageMomentSchedule
import RiemannResearch.Analysis.PassageMomentSaving
import RiemannResearch.Analysis.ActualHuxleyKorobovVinogradov

/-!
# Internal moment estimates for two explicit schedules

Source: Chapter 04 moment note. The proofs use the finite path comparison,
the local nth-prime asymptotic and Ingham's bound. The width in the slow-row
statement is just a numerical function. No zero-free region is assumed.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualInfinitePrimeTorus PrimeOrbitCosine
namespace PassageMoment

/-- On the fast schedule one retains a quarter of any available
zero gap without the near-unity or uniform prime-row hypotheses. -/
theorem first_upper (o : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ b : ℝ, 0 ≤ b → b ≤ 1/2 →
      (∀ ρ ∈ ActualZeroOrdinate.cutoff T, b ≤ gap ρ) →
      rate o (fastRows T) T 1 ≤ 1/4 - b/4 + 3 * Real.log (Real.log T) / Real.log T := by
  filter_upwards [fastRows_scale, eventually_cost, ingham_at_gaps,
    Real.tendsto_log_atTop.eventually_ge_atTop 8] with T ⟨hn,hl,hu⟩ ⟨hN,hNL,_,hc⟩ hi hL
  intro b hb hb' hmin
  have hlp : 0 < Real.log T := by linarith
  have hll := Real.log_nonneg (show 1 ≤ Real.log T by linarith)
  have hp : 0 ≤ 3 * Real.log (Real.log T) / Real.log T := by positivity
  have htop := top_pos (fastRows T)
  apply rate_of_counts (b := b/4) (E := 4 * Real.log (Real.log T)) o hn one_pos hN
  · have h : 1/8 ≤ 1/4 - b/4 + 3 * Real.log (Real.log T) / Real.log T := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h htop.le, Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 2)]
  · intro ρ hρ
    refine (hi ρ hρ).trans (Real.exp_le_exp.mpr ?_)
    have hx := hmin ρ hρ
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ gap ρ - b/4 by linarith),
      mul_le_mul_of_nonneg_left hx hlp.le]
  · linarith [mul_le_mul_of_nonneg_right hl hp, mul_div_cancel₀
      (3 * Real.log (Real.log T)) hlp.ne']

/-- Failure of a fixed strip has an exact first-moment signature,
without assuming a rate at which records approach the edge. -/
theorem first_limit_iff (o : RowOrder) :
    Tendsto (fun T => rate o (fastRows T) T 1) atTop (𝓝 (1/4)) ↔ ¬ FixedStrip := by
  have hs : ∀ᶠ T : ℝ in atTop, 4 * Real.log T ≤ (fun _ : ℝ => (1:ℝ)) T * top (fastRows T) := by
    filter_upwards [fastRows_scale] with T hh
    simpa using hh.2.1
  constructor
  · intro ht hf
    obtain ⟨η,hη,hb⟩ := eventual_of_strip o fastRows _ (by norm_num : (0:ℝ)<3)
      (by norm_num : (3:ℝ)<4) (by norm_num) slope_three fastRows_top hs hf
    have hsmall := (show ∀ᶠ T : ℝ in atTop, 1/4 - η/2 ≤ Real.log T / top (fastRows T) from by
      filter_upwards [fastRows_scale, loglog_small (3/(2*η)), eventually_gt_atTop (1:ℝ)]
        with t ⟨_,hl',hu'⟩ hh ht'
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*η)] at hh
      apply (le_div_iff₀ (top_pos _)).mpr
      linarith [mul_le_mul_of_nonneg_left hl' hη.le])
    obtain ⟨t,hb',hs',hv'⟩ := (hb.and (hsmall.and
      ((tendsto_order.mp ht).1 (1/4-η/2) (by linarith)))).exists
    simp only [one_mul] at hb'
    linarith
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro b hb
      by_contra hx
      have hf : ∃ᶠ T : ℝ in atTop, rate o (fastRows T) T 1 ≤ b := by
        simpa only [Filter.Frequently, not_le, not_not] using hx
      apply h
      apply (fixed_iff o fastRows _ (by norm_num : (3:ℝ)≤4) fastRows_top hs).mp
      refine ⟨1/4-b, by linarith, ?_⟩
      apply (hf.and_eventually fastRows_scale).mono
      intro T hh
      have hc : Real.log T / top (fastRows T) ≤ 1/4 :=
        (div_le_iff₀ (top_pos _)).mpr (by linarith [hh.2.2.1])
      simp only [one_mul]
      linarith [hh.1]
    · intro b hb
      filter_upwards [first_upper o, loglog_small (6/(b-1/4)),
        eventually_gt_atTop (1:ℝ)] with T hupper hl hT
      have hd : 0 < b-1/4 := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hd] at hl
      have hg := hupper 0 le_rfl (by norm_num) (fun _ hρ => (gap_pos hρ).le)
      have hδ : 3 * Real.log (Real.log T) / Real.log T ≤ (b-1/4)/2 :=
        (div_le_iff₀ (Real.log_pos hT)).mpr (by linarith)
      linarith


/-- An explicit slow schedule. The saving is eventually larger than every
fixed multiple of the displayed width, at all sufficiently large heights. -/
theorem slow_rows_saving (o : RowOrder) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ T : ℝ in atTop,
      let n := fastRows (Real.log T)
      rate o n T (4 * Real.log T / top n) ≤ 1/4 - C * width T := by
  let n := fun T => fastRows (Real.log T)
  let p := fun T => 4 * Real.log T / top (n T)
  have hn : Tendsto n atTop atTop := fastRows_top.comp Real.tendsto_log_atTop
  have hs : ∀ᶠ T : ℝ in atTop, 3 * Real.log T ≤ p T * top (n T) := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    unfold p
    rw [div_mul_cancel₀ _ (top_pos _).ne']
    linarith [Real.log_pos hT]
  have hw : Tendsto (fun T => top (n T) * width T) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he := (isLittleO_log_rpow_rpow_atTop (s := (2/3:ℝ)) (1:ℝ)
      (by norm_num)).bound hε
    filter_upwards [Real.tendsto_log_atTop.eventually fastRows_scale,
      Real.tendsto_log_atTop.eventually he, Real.tendsto_log_atTop.eventually_gt_atTop 1,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1, width_pos]
      with T ⟨_,_,hu⟩ hsmall hL hl hw'
    let L := Real.log T
    let l := Real.log L
    have hLp : 0 < L := zero_lt_one.trans hL
    change 1 ≤ l at hl
    have hlp : 0 < l := by linarith
    change top (n T) ≤ 4 * l + 12 * Real.log l at hu
    change ‖l ^ (1:ℝ)‖ ≤ ε * ‖L ^ (2/3:ℝ)‖ at hsmall
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlp,
      abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hsmall
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (top_pos _) hw')]
    unfold width bellottiAbscissa
    rw [sub_sub_cancel, ← mul_div_assoc, mul_one]
    apply (div_lt_iff₀ (show 0 < (240359/5000:ℝ) * L ^ (2/3:ℝ) * l ^ (1/3:ℝ)
      by positivity)).mpr
    have hr := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/3)
    have htt : top (n T) ≤ 16*l := by linarith [Real.log_le_sub_one_of_pos hlp]
    change top (n T) < ε * ((240359/5000) * L ^ (2/3:ℝ) * l ^ (1/3:ℝ))
    linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ ε * L ^ (2/3:ℝ) by positivity)]
  filter_upwards [slow_schedule o n p hn hs hw C hC, eventually_gt_atTop (1:ℝ)] with T h hT
  have hL := Real.log_pos hT
  have he : Real.log T / (p T * top (n T)) = 1/4 := by
    unfold p
    rw [div_mul_cancel₀ _ (top_pos _).ne']
    field_simp
  rw [he] at h
  change rate o (n T) T (p T) ≤ _
  linarith

end PassageMoment
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
