/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import RiemannResearch.Analysis.ActualInghamMovingBand

/-!
# Empty windows created by removal of reflected outer bands

We count fitted starting positions in (0,T-h), with the same normalization by
T as in the endpoint window criterion. Reflection fixes the ordinate, so every
newly empty window has a right-band mark. The union of its possible starting
intervals is bounded using the inclusive number of right-hand occurrences.
The count estimates use the Ingham tangent in `ActualInghamMovingBand`.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow

open ActualZeroOrdinate MontgomeryPositiveGap

/-- Fraction of fitted window starts where deleting all occurrences outside
the open reflected strip (1-σ,σ) creates a new void. -/
def reflectedBandCreatedVoidFraction (T h σ : ℝ) : ℝ :=
  volume.real {t | t ∈ Ioo 0 (T-h) ∧ (∃ ρ ∈ cutoff T, t < ρ.im ∧ ρ.im ≤ t+h) ∧
    ¬ ∃ ρ ∈ cutoff T, 1-σ < ρ.re ∧ ρ.re < σ ∧ t < ρ.im ∧ ρ.im ≤ t+h} / T

theorem reflectedBandCreatedVoidFraction_at_endpoint (T h : ℝ) :
    reflectedBandCreatedVoidFraction T h (bgstbLeftEndpoint T) = endpointCreatedVoidFraction T h :=
  rfl

/-- Charging a newly empty window to a right-hand mark needs no factor of two.
All copies on the right edge are included in the charge. -/
theorem reflectedBandCreatedVoidFraction_bounds {T h : ℝ} (hT : 0 < T) (hh : 0 ≤ h) (σ : ℝ) :
    0 ≤ reflectedBandCreatedVoidFraction T h σ ∧
      reflectedBandCreatedVoidFraction T h σ ≤ h * rightInclusiveCount T σ / T := by
  classical
  let marks := Finset.univ.filter (fun i : Copies T => σ ≤ i.1.1.re)
  let starts := fun i : Copies T => Ico (i.1.1.im-h) i.1.1.im
  let B := {t | t ∈ Ioo 0 (T-h) ∧ (∃ ρ ∈ cutoff T, t < ρ.im ∧ ρ.im ≤ t+h) ∧
    ¬ ∃ ρ ∈ cutoff T, 1-σ < ρ.re ∧ ρ.re < σ ∧ t < ρ.im ∧ ρ.im ≤ t+h}
  have hsub : B ⊆ ⋃ i ∈ marks, starts i := by
    rintro t ⟨_, ⟨ρ,hρ,hlo,hhi⟩, hnone⟩
    have hright : ∃ z ∈ cutoff T, σ ≤ z.re ∧ t < z.im ∧ z.im ≤ t+h := by
      by_cases hr : σ ≤ ρ.re
      · exact ⟨ρ,hρ,hr,hlo,hhi⟩
      · have hl : ρ.re ≤ 1-σ := by
          by_contra! hc
          exact hnone ⟨ρ,hρ,hc,lt_of_not_ge hr,hlo,hhi⟩
        refine ⟨reflect ρ, reflect_mem hρ, ?_, ?_, ?_⟩
        · rw [reflect_re]
          linarith
        · simpa only [reflect_im] using hlo
        · simpa only [reflect_im] using hhi
    obtain ⟨z,hz,hβ,hlo,hhi⟩ := hright
    let i : Copies T := ⟨⟨z,hz⟩, ⟨0,multiplicity_pos hz⟩⟩
    have hi : i ∈ marks := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hβ⟩
    refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
    change z.im-h ≤ t ∧ t < z.im
    exact ⟨by linarith only [hhi], hlo⟩
  have hfit : (⋃ i ∈ marks, starts i) ⊆ Icc (-h) T := by
    intro t ht
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp ht
    have hγ := (mem_cutoff.mp i.1.2).2
    change i.1.1.im-h ≤ t ∧ t < i.1.1.im at hi
    exact ⟨by linarith [hi.1,hγ.1], hi.2.le.trans hγ.2⟩
  have hfin : volume (⋃ i ∈ marks, starts i) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc (-h) T) ≠ ⊤) (measure_mono hfit)
  have hcard : (marks.card : ℝ) = rightInclusiveCount T σ := by
    rw [rightInclusiveCount, realSum_eq_copies]
    change _ = ∑ i : Copies T, if σ ≤ i.1.1.re then (1 : ℝ) else 0
    rw [← Finset.sum_filter]
    simp [marks]
  have mass (i : Copies T) : volume.real (starts i) = h := by
    simp [starts, Real.volume_real_Ico, hh]
  change 0 ≤ volume.real B / T ∧ volume.real B / T ≤ h * rightInclusiveCount T σ / T
  refine ⟨div_nonneg measureReal_nonneg hT.le, div_le_div_of_nonneg_right ?_ hT.le⟩
  calc
    volume.real B ≤ volume.real (⋃ i ∈ marks, starts i) := measureReal_mono hsub hfin
    _ ≤ ∑ i ∈ marks, volume.real (starts i) := measureReal_biUnion_finset_le marks starts
    _ = h * rightInclusiveCount T σ := by simp [mass, nsmul_eq_mul, hcard, mul_comm]

/-- Abscissa at which the Ingham tangent gives the raw count O(T exp(-g)). -/
def inghamVoidBandEdge (T g : ℝ) : ℝ :=
  1/2 + ((9/4)*Real.log (Real.log T) + (3/4)*g) / Real.log T

/-- Uniformly in the physical width, the proportion of windows newly emptied
by both outer bands is little-o of the width. -/
theorem reflectedBandCreatedVoidFraction_div_width_ingham (H g : ℝ → ℝ)
    (hH : ∀ᶠ T in atTop, 0 < H T) (hg : Tendsto g atTop atTop) :
    Tendsto (fun T : ℝ => reflectedBandCreatedVoidFraction T (H T) (inghamVoidBandEdge T (g T)) / H T)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := ingham_movingBand_count_bound
  have hzero : Tendsto (fun T : ℝ => C*Real.exp (-(g T))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul C
  apply squeeze_zero' _ _ hzero
  · filter_upwards [hH, eventually_gt_atTop (0 : ℝ)] with T hw hT
    exact div_nonneg (reflectedBandCreatedVoidFraction_bounds hT hw.le _).1 hw.le
  · filter_upwards [hbound, hH, Real.tendsto_log_atTop.eventually_ge_atTop 1,
      hg.eventually_ge_atTop 0, eventually_gt_atTop (0 : ℝ)] with T hb hw hlog hmargin hT
    have hL : 0 < Real.log T := zero_lt_one.trans_le hlog
    have hedge : 1/2 ≤ inghamVoidBandEdge T (g T) := by
      unfold inghamVoidBandEdge
      exact le_add_of_nonneg_right (div_nonneg (add_nonneg
        (mul_nonneg (by norm_num) (Real.log_nonneg hlog)) (mul_nonneg (by norm_num) hmargin)) hL.le)
    have hm : 3*Real.log (Real.log T) + g T =
        (4/3)*Real.log T*(inghamVoidBandEdge T (g T)-1/2) := by
      unfold inghamVoidBandEdge
      field_simp [hL.ne'] <;> ring
    have hc := hb _ _ hedge hm.le
    apply (div_le_iff₀ hw).mpr
    apply (reflectedBandCreatedVoidFraction_bounds hT hw.le _).2.trans
    apply (div_le_iff₀ hT).mpr
    calc
      _ ≤ H T * (C*T*Real.exp (-(g T))) := mul_le_mul_of_nonneg_left hc hw.le
      _ = _ := by ring

/-- A fixed unfolded width only costs the count-normalized exterior. At this
smaller edge the newly empty fraction converges to zero. -/
theorem reflectedBandCreatedVoidFraction_unfolded_ingham {q : ℝ} (hq : 0 < q) (g : ℝ → ℝ)
    (hg : Tendsto g atTop atTop) :
    Tendsto (fun T : ℝ => reflectedBandCreatedVoidFraction T (q / unfoldingScale T)
      (inghamDensityBandEdge T (g T))) atTop (𝓝 0) := by
  have hr := tendsto_inclusiveFraction_inghamDensityBandEdge g hg
  have hn : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T)) atTop (𝓝 1) := by
    simpa only [unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
  have hzero : Tendsto (fun T : ℝ => q * ((Ncount 0 T : ℝ) / (T * unfoldingScale T)) *
      (rightInclusiveCount T (inghamDensityBandEdge T (g T)) / (Ncount 0 T : ℝ))) atTop (𝓝 0) := by
    simpa using (hn.const_mul q).mul hr
  apply squeeze_zero' _ _ hzero
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
    exact (reflectedBandCreatedVoidFraction_bounds (zero_lt_one.trans hT) (div_pos hq hs).le _).1
  · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hN
    have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
    apply (reflectedBandCreatedVoidFraction_bounds (zero_lt_one.trans hT) (div_pos hq hs).le _).2.trans_eq
    field_simp [(Nat.cast_pos.mpr hN : 0 < (Ncount 0 T : ℝ)).ne', hs.ne', (zero_lt_one.trans hT).ne']
    <;> ring

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.reflectedBandCreatedVoidFraction_at_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflectedBandCreatedVoidFraction_at_endpoint
/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.reflectedBandCreatedVoidFraction_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflectedBandCreatedVoidFraction_bounds
/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.reflectedBandCreatedVoidFraction_div_width_ingham' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflectedBandCreatedVoidFraction_div_width_ingham
/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.reflectedBandCreatedVoidFraction_unfolded_ingham' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflectedBandCreatedVoidFraction_unfolded_ingham

end RiemannResearch.Analysis.PrimeCountingWindow
