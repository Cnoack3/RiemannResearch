/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualScaledHorizontalTightness
import RiemannResearch.Analysis.DyadicMicroscopicMean
import RiemannResearch.Analysis.ConreyBaluyotMomentExcess
import RiemannResearch.Analysis.ActualSimonicDyadicProfile

/-! # Microscopic tightness from one mollified second moment per dyadic height

The weak four-cell transfer only needs tightness of log T times the absolute
horizontal mark. A bound of order S for a single mollified second moment on
(S,2S] suffices. There is no uniformity in the abscissa in this alternative
input, and the argument does not derive the exponential tail of Selberg.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ConreyBaluyot

/-- Exact finite identity for the closed upper, open lower height window. -/
theorem rightDisplacementMass_sub_eq_window {H T : ℝ} (hHT : H ≤ T) :
    rightDisplacementMass T - rightDisplacementMass H = rightLogExcessWindow H T (1/2) := by
  classical
  let f := fun z : ℂ => max (z.re-1/2) 0
  have hsub : cutoff H ⊆ cutoff T := fun z hz =>
    mem_cutoff.mpr ⟨(mem_cutoff.mp hz).1,(mem_cutoff.mp hz).2.1,(mem_cutoff.mp hz).2.2.trans hHT⟩
  have hhead : realSum T (fun z => if z.im ≤ H then f z else 0) = realSum H f := by
    unfold realSum
    have hz : ∀ z ∈ cutoff T, z ∉ cutoff H →
        (zeroMult z : ℝ)*(if z.im ≤ H then f z else 0) = 0 := by
      intro z hzt hzh
      have hnot : ¬z.im ≤ H := fun h => hzh (mem_cutoff.mpr
        ⟨(mem_cutoff.mp hzt).1,(mem_cutoff.mp hzt).2.1,h⟩)
      simp only [if_neg hnot,mul_zero]
    rw [← Finset.sum_subset hsub hz]
    exact Finset.sum_congr rfl fun z h => by rw [if_pos (mem_cutoff.mp h).2.2]
  have he : realSum T f = realSum T (fun z => if z.im ≤ H then f z else 0) +
      realSum T (fun z => if H < z.im then f z else 0) := by
    rw [← realSum_add]
    congr 1
    funext z
    by_cases h : z.im ≤ H
    · simp only [if_pos h,if_neg (not_lt.mpr h),add_zero]
    · simp only [if_neg h,if_pos (lt_of_not_ge h),zero_add]
  rw [hhead] at he
  change realSum T f - realSum H f = _
  rw [he,add_sub_cancel_left]
  simp only [rightLogExcessWindow,f,max_comm]

/-- The loss when moving a positive-part threshold is at most the threshold
difference times the full occurrence count. -/
theorem rightLogExcessWindow_shift_le {α σ : ℝ} (h : α ≤ σ) (H T : ℝ) :
    rightLogExcessWindow H T α ≤ rightLogExcessWindow H T σ + (σ-α)*(Ncount 0 T : ℝ) := by
  let f (z : ℂ) := if H < z.im then max 0 (z.re-σ) else 0
  have hb : rightLogExcessWindow H T α ≤ realSum T (fun z => f z + (1:ℝ)*(σ-α)) := by
    apply realSum_mono
    intro z _
    dsimp only [f]
    by_cases hh : H < z.im
    · simp only [if_pos hh,one_mul]
      apply max_le
      · exact add_nonneg (le_max_left _ _) (sub_nonneg.mpr h)
      · linarith only [le_max_right (0:ℝ) (z.re-σ)]
    · simp only [if_neg hh,one_mul,zero_add]
      exact sub_nonneg.mpr h
  rw [realSum_add,realSum_mul_const,realSum_one,mul_comm (Ncount 0 T : ℝ)] at hb
  exact hb

/-- A bound on the normalized cumulative one-sided mass gives tightness of
the absolute displacement under uniform occurrence sampling. -/
theorem scaledHorizontalTight_of_oneSided_cap {b : ℝ} (h : MeanUpper oneSidedHeightMean b) :
    ScaledHorizontalTight := by
  let R (T : ℝ) := (Ncount 0 T : ℝ)/(T*Real.log T/(2*Real.pi))
  have hR : Tendsto R atTop (𝓝 1) := tendsto_count_div_mainTerm
  apply scaledHorizontalTight_of_firstMoment (B:=8*Real.pi*(b+1))
  filter_upwards [h 1 zero_lt_one,hR.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1)),
    eventually_gt_atTop (1:ℝ)] with T hmean hr ht
  change 1/2 < R T at hr
  have hN : (Ncount 0 T : ℝ) ≠ 0 := by intro he; norm_num [R,he] at hr
  let x := displacementMoment T 1 * Real.log T
  have hx : 0 ≤ x := mul_nonneg (displacementMoment_nonneg _ _) (Real.log_pos ht).le
  have hid : x*R T = 4*Real.pi*oneSidedHeightMean T := firstMark_mul_countRatio_eq ht hN
  have hh := (mul_le_mul_of_nonneg_left hr.le hx).trans
    (hid.le.trans (mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ 4*Real.pi)))
  change x ≤ _
  linarith only [hh]

/-- One line per dyadic height. The mollifier and its evaluation abscissa are
the ones in the repository's prescribed-line Littlewood theorem. -/
def SingleLineMollifiedMoment (ε θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ S : ℝ in atTop,
    let σ := 1/2 + 1/Real.log (S^θ)
    mollifiedSecondMoment σ (S^θ) ε σ S (2*S) ≤ S+C*S

theorem scaledHorizontalTight_of_singleLineMoment {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : 0 < θ)
    (hm : SingleLineMollifiedMoment ε θ) : ScaledHorizontalTight := by
  obtain ⟨C,_,hm⟩ := hm
  obtain ⟨η,B,H,hη,_,hB,_,hrect⟩ := exists_uniform_dyadic_logExcess_of_prescribed_line_moment hε hθ
  obtain ⟨A,hA,hcount⟩ := exists_count_le_height_log
  let b := C/(4*Real.pi) + B + 4*A/θ
  have hdy : ∀ᶠ S : ℝ in atTop, 2*oneSidedHeightMean (2*S)-oneSidedHeightMean S ≤ b := by
    have hL := Real.tendsto_log_atTop
    filter_upwards [hm,eventually_ge_atTop H,eventually_ge_atTop (9:ℝ),
      hL.eventually_ge_atTop (1/(θ*η))] with S hmoment hH hS9 hLη
    have hS : 1<S := by linarith
    have hS0 := zero_lt_one.trans hS
    have hlog := Real.log_pos hS
    have hθL := mul_pos hθ hlog
    have hpow : Real.log (S^θ) = θ*Real.log S := Real.log_rpow hS0 θ
    let σ := 1/2+1/Real.log (S^θ)
    have hnear : σ ≤ 1/2+η := by
      dsimp only [σ]
      apply add_le_add_right
      rw [hpow]
      apply (div_le_iff₀ hθL).mpr
      have h := (div_le_iff₀ (mul_pos hθ hη)).mp hLη
      simpa only [mul_assoc, mul_comm, mul_left_comm] using h
    have he := hrect S σ hH le_rfl hnear (C*S) hmoment
    have hshift := rightLogExcessWindow_shift_le (α:=1/2) (σ:=σ)
      (by dsimp [σ]; rw [hpow]; linarith [one_div_pos.mpr hθL]) S (2*S)
    have hlogs : Real.log (2*S) ≤ 2*Real.log S := by
      rw [Real.log_mul (by norm_num) hS0.ne']
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ S by linarith)]
    have hN := (hcount (2*S) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hlogs (mul_nonneg hA.le (by positivity : 0 ≤ 2*S)))
    have hc : (σ-1/2)*(Ncount 0 (2*S) : ℝ) ≤ (4*A/θ)*S := by
      dsimp only [σ]
      rw [add_sub_cancel_left,hpow]
      exact (mul_le_mul_of_nonneg_left hN (one_div_pos.mpr hθL).le).trans_eq
        (by field_simp [hθ.ne',hlog.ne'] <;> ring)
    rw [dyadicMean_eq_mass hS0,rightDisplacementMass_sub_eq_window (by linarith)]
    apply (div_le_iff₀ hS0).mpr
    have hcost := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hS0).trans
      (sub_le_self S zero_le_one)) hB
    calc
      _ ≤ rightLogExcessWindow S (2*S) σ + (σ-1/2) * (Ncount 0 (2*S) : ℝ) := hshift
      _ ≤ (C*S/(4*Real.pi) + B*Real.log S) + (4*A/θ)*S := add_le_add he hc
      _ ≤ (C*S/(4*Real.pi) + B*S) + (4*A/θ)*S := add_le_add (add_le_add le_rfl hcost) le_rfl
      _ = b * S := by dsimp [b]; ring
  apply scaledHorizontalTight_of_oneSided_cap
    (meanUpper_of_dyadic_compact oneSidedHeightMean_compact (b:=b) ?_)
  intro δ hδ
  exact hdy.mono fun S h => h.trans (le_add_of_nonneg_right hδ.le)

end RiemannResearch.Analysis.ActualZeroOrdinate
