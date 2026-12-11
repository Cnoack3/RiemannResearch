import RiemannResearch.RH.ParetoLCMPalmBounds
import RiemannResearch.Analysis.SinePalmFirstGapFredholm

/-! # Detecting a quartic legal diagonal on a fixed window

If the legal diagonal on the running-LCM tower has a common quartic bound
near the origin, its Palm deficit is eventually bounded away from zero on
one fixed interval. The estimate uses the cubic Taylor bound for sine and
the unconditional convergence of the auxiliary window trace. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.RH.Pareto.SparseComposite
open QFullDivisorProjection ResidueMellin

private theorem quadratic_lower {u : ℝ} (h : 0 < u) (hu : u ≤ 1) :
    u^2 / 8 ≤ 1 - Real.sinc u ^ 2 := by
  have h2 : u^2 ≤ 1 := by simpa using pow_le_pow_left₀ h.le hu 2
  have h5 := RiemannResearch.Analysis.SinePalmGapBlockSieve.sin_le_quintic h.le
  have hc : Real.sinc u ≤ 1 - u^2 / 8 := by
    rw [Real.sinc_of_ne_zero h.ne', div_le_iff₀ h]
    have := mul_nonneg (show 0 ≤ u^3 by positivity) (sub_nonneg.mpr h2)
    nlinarith
  have hl : 0 ≤ Real.sinc u := by
    rw [Real.sinc_of_ne_zero h.ne']
    apply div_nonneg _ h.le
    have := Real.sin_ge_sub_cube h.le
    have := mul_nonneg h.le (sub_nonneg.mpr h2)
    nlinarith
  nlinarith [mul_nonneg hl (sub_nonneg.mpr (Real.sinc_le_one u))]

/-- An eventual uniform quartic bound forces a strictly positive deficit
on a fixed positive-width interval. -/
theorem lcmPalmDeficit_floor_of_quartic {c C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hq : ∀ᶠ j in atTop, ∀ x : ℝ, |x| ≤ r →
      legalQuotientDiagonal (compositeIndex j) c x ≤ C * x^4) :
    ∃ a : ℝ, 0 < a ∧ 2*a ≤ r ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ j in atTop, ε ≤ lcmPalmDeficit j c (Icc a (2*a)) := by
  have hp := Real.pi_pos
  let b : ℝ := min r (min (1 / Real.pi) (min 1 (Real.pi^2 / (16*(C+1)))))
  have hb : 0 < b := by
    dsimp [b]
    exact lt_min hr (lt_min (by positivity) (lt_min zero_lt_one (by positivity)))
  have hbr : b ≤ r := min_le_left _ _
  have hbp : b ≤ 1/Real.pi := (min_le_right _ _).trans (min_le_left _ _)
  have hb1 : b ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbC : b ≤ Real.pi^2 / (16*(C+1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let W := Icc (b/2) b
  have hsub : W ⊆ Icc (-r) r := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2.trans hbr⟩
  have hgap (x : ℝ) (hx : x ∈ W) :
      0 < (1 - Real.sinc (Real.pi*x)^2) - C*x^4 := by
    have hx0 : 0 < x := (half_pos hb).trans_le hx.1
    have hx1 := hx.2.trans hb1
    have hxπ := (le_div_iff₀ hp).mp (hx.2.trans hbp)
    have hxC := (le_div_iff₀ (show 0 < 16*(C+1) by positivity)).mp (hx.2.trans hbC)
    have hquad := quadratic_lower (mul_pos hp hx0) (by linarith only [hxπ] : Real.pi*x ≤ 1)
    have hxx : C*x^2 ≤ C*x := by nlinarith [mul_nonneg (mul_nonneg hC hx0.le) (sub_nonneg.mpr hx1)]
    have hxq : C*x^2 < Real.pi^2 / 8 := by nlinarith [sq_pos_of_pos hp]
    nlinarith [mul_pos (sq_pos_of_pos hx0) (sub_pos.mpr hxq)]
  let d := fun x : ℝ => (1 - Real.sinc (Real.pi*x)^2) - C*x^4
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hD : 0 < ∫ x in W, d x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ hd.continuousOn.integrableOn_Icc).2
    · have hW : Function.support d ∩ W = W :=
        inter_eq_right.mpr fun x hx => (hgap x hx).ne'
      rw [hW]
      rw [Real.volume_Icc, ENNReal.ofReal_pos]
      linarith
    · filter_upwards [ae_restrict_mem (show MeasurableSet W from measurableSet_Icc)] with x hx
      exact (hgap x hx).le
  have hpos (j : ℕ) : 0 < compositeIndex j := by
    have := compositePeriod_ge j
    dsimp [compositeIndex]
    omega
  have hc : Continuous (fun x : ℝ => C*x^4) := by fun_prop
  have hs : Continuous (fun x : ℝ => 1-Real.sinc (Real.pi*x)^2) := by fun_prop
  have ht := (unfoldedPalm_set_trace_tendsto compositeIndex compositeIndex_tendsto hpos c
    W measurableSet_Icc hsub).sub_const (∫ x in W, C*x^4)
  have heq : (∫ x in W, 1-Real.sinc (Real.pi*x)^2) - (∫ x in W, C*x^4) = ∫ x in W, d x :=
    (integral_sub hs.continuousOn.integrableOn_Icc hc.continuousOn.integrableOn_Icc).symm
  rw [heq] at ht
  refine ⟨b/2, half_pos hb, by linarith, (∫ x in W, d x)/2, half_pos hD, ?_⟩
  rw [show 2*(b/2) = b by ring]
  filter_upwards [hq, ht.eventually (lt_mem_nhds (show (∫ x in W, d x)/2 < ∫ x in W, d x by linarith))] with j hj hh
  change _ ≤ lcmPalmDeficit j c W
  rw [lcmPalmDeficit_eq hsub]
  have hm := setIntegral_mono_on (μ := volume)
    ((continuous_legalQuotientDiagonal (compositeIndex j) c).continuousOn.integrableOn_Icc)
    hc.continuousOn.integrableOn_Icc (show MeasurableSet W from measurableSet_Icc)
    (fun x hx => hj x (abs_le.mpr (hsub hx)))
  exact hh.le.trans (sub_le_sub_left hm _)

end RiemannResearch.RH.Pareto.SparseComposite
