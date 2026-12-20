import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FZAbsoluteContinuity
import RiemannResearch.Analysis.FZActualPrimitive
import RiemannResearch.Analysis.FZActualSmoothing
import RiemannResearch.Analysis.FZAnnularEquivalence
import RiemannResearch.Analysis.FZAnnularTransfer
import RiemannResearch.Analysis.FZCircleWindows
import RiemannResearch.Analysis.FZFejerWindow
import RiemannResearch.Analysis.FZKernelSum
import RiemannResearch.Analysis.FZPhaseWindow
import RiemannResearch.Analysis.FZSmoothedEndpoints
import RiemannResearch.Analysis.FZTiltedKernel
import RiemannResearch.Analysis.FZWeakLimits
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Tactic

/-!
# Annular bounds at each prescribed positive frequency under RH

The finite square expansion uses the packet of FZFejerWindow. The input
for the nonconstant modes is the unconditional centered Landau bound
of FZKernelSum, based on Ford–Meng–Zaharescu, Lemma 1
(https://arxiv.org/abs/1511.06814). Under RH every complex height tilt
vanishes. Hence the signed sum controls an ordinary nonnegative square.
The bandwidth depends on the fixed frequency. All zero copies are kept.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

/-- The diagonal is exactly n times the multiplicity count. -/
theorem fejer_center_identity_of_RH (hRH : RiemannHypothesis) (α T z : ℝ) (n : ℕ) :
    (∑ i : Copies T, ‖packet n (point α T i) 0 z‖^2) -
        (n : ℝ) * (Ncount 0 T : ℝ) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (centeredRow α T z ((j : ℤ) - k)).re := by
  have hv (i : Copies T) : heightTilt α T i = 0 := by
    rw [heightTilt, RH_implies_on_line hRH (mem_cutoff.mp i.1.property).1, sub_self, mul_zero]
  have hd (j k : ℕ) :
      (if (j : ℤ) - k = 0 then (Ncount 0 T : ℂ) else 0).re =
        if j = k then (Ncount 0 T : ℝ) else 0 := by
    by_cases h : j = k <;> simp [sub_eq_zero, h]
  have hdiag : (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      if j = k then (Ncount 0 T : ℝ) else 0) = (n : ℝ) * (Ncount 0 T : ℝ) := by
    calc
      _ = ∑ _j ∈ Finset.range n, (Ncount 0 T : ℝ) :=
        Finset.sum_congr rfl fun j hj => by simp [hj]
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [centeredRow, Complex.sub_re, hd, Finset.sum_sub_distrib, hdiag,
    Complex.re_sum, row, hv, packet_sq_modes]
  rw [Finset.sum_comm]
  exact congrArg (fun x : ℝ => x - (n : ℝ) * (Ncount 0 T : ℝ))
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

/-- The error in the whole square is O(nT), uniformly in the center.
Each integer difference occurs at most once in any fixed row. -/
theorem fejer_center_bound_of_RH (hRH : RiemannHypothesis) {α : ℝ} (ha : 0 < α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 < T → ∀ n : ℕ,
      2 * π * α * (n : ℝ) ≤ Real.log T / 4 → ∀ z : ℝ,
      |(∑ i : Copies T, ‖packet n (point α T i) 0 z‖^2) -
        (n : ℝ) * (Ncount 0 T : ℝ)| ≤ (n : ℝ) * (D * T) := by
  obtain ⟨C,hC,h⟩ := centered_decay ha
  let g (k : ℤ) := Real.exp (-(2*π*α/4)*|(k:ℝ)|)
  have hg : Summable g := mode_tail_summable (by positivity)
  have hg0 (k : ℤ) : 0 ≤ g k := Real.exp_nonneg _
  let D := C * ∑' k, g k
  refine ⟨D, mul_nonneg hC.le (tsum_nonneg hg0), ?_⟩
  intro T ht n hband z
  have ht0 := zero_lt_one.trans ht
  rw [fejer_center_identity_of_RH hRH]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hrow (j : ℕ) (hj : j ∈ Finset.range n) :
      |∑ k ∈ Finset.range n, (centeredRow α T z ((j : ℤ) - k)).re| ≤ D * T := by
    let u (k : ℕ) : ℤ := (j : ℤ) - k
    have hu : Function.Injective u := by intro x y he; unfold u at he; omega
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ k ∈ Finset.range n, C*T*g (u k)) ?_ ?_
    · refine Finset.sum_le_sum fun k hk => (Complex.abs_re_le_norm _).trans (h T z ht _ ?_)
      have hle : |(((j : ℤ) - k : ℤ) : ℝ)| ≤ (n : ℝ) := by
        have hj' := Finset.mem_range.mp hj
        have hk' := Finset.mem_range.mp hk
        exact_mod_cast (show |(j : ℤ) - k| ≤ (n : ℤ) by rw [abs_le]; constructor <;> omega)
      exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*π*α)).trans hband
    · rw [← Finset.mul_sum, ← Finset.sum_image hu.injOn]
      exact (mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun _ _ => hg0 _))
        (by positivity : 0 ≤ C*T)).trans_eq (by unfold D; ring)
  have hs := Finset.sum_le_card_nsmul (Finset.range n) _ _ hrow
  rw [Finset.card_range, nsmul_eq_mul] at hs
  exact hs

/-- At every fixed frequency, all circular cells of length 1/log T
contain O(T) copies. The center can move with T. -/
theorem fixed_cells_of_RH (hRH : RiemannHypothesis) {α : ℝ} (ha : 0 < α) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ z : ℝ,
      (∑ i : Copies T, cell (Real.log T) (point α T i) z 1) ≤ B * T := by
  obtain ⟨D, _, hd⟩ := fejer_center_bound_of_RH hRH ha
  have hp : 0 < 2 * π * α := by positivity
  obtain ⟨H,hH,hh⟩ := smoothing_band ha hp
  refine ⟨8 * H, by positivity, ?_⟩
  filter_upwards [hh, annular_count_upper, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop D)] with T hT hN ht hD
  obtain ⟨n, hn, hwidth, hband, hsmall⟩ := hT
  have ht0 := zero_lt_one.trans ht
  have hn0 : 0 < (n : ℝ) := by positivity
  have h6 : 6 * (n : ℝ) ≤ Real.log T := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hsmall]
  have h3 : 3 * (n : ℝ) ≤ Real.log T := by linarith
  have hb : 2 * π * α * (n : ℝ) ≤ Real.log T / 4 :=
    (mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ 3 * n by linarith) hp.le).trans hband
  intro z
  have hs := (abs_le.mp (hd T ht n hb z)).2
  have hc := Finset.sum_le_sum (s := Finset.univ) fun i : Copies T => fun _ =>
    cell_packet_bound h3 (by norm_num : (0 : ℝ) ≤ 1) (point α T i) z
  simp only [one_mul, ← Finset.mul_sum] at hc
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ)^2 by positivity)
  have hTN := mul_le_mul_of_nonneg_left hN hn0.le
  have hTD := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD ht0.le) hn0.le
  have hTH := mul_le_mul_of_nonneg_left hwidth (mul_nonneg hn0.le ht0.le)
  linarith only [hc, hs, hTN, hTD, hTH]

/-- The height threshold and constant are common to all real tilts and centers. -/
theorem uniform_soft_mass_of_RH (hRH : RiemannHypothesis) {α : ℝ} (ha : 0 < α) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∀ c z : ℝ,
      (∑ i, softWeight α c T z i) ≤ A * T := by
  obtain ⟨B,hB,hb⟩ := fixed_cells_of_RH hRH ha
  refine ⟨4 * B, by positivity, ?_⟩
  filter_upwards [hb, Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with T hT hl ht
  intro c z
  have he (i : Copies T) : softWeight α c T z i = soft (Real.log T) (point α T i) z 1 := by
    rw [softWeight, RH_implies_on_line hRH (mem_cutoff.mp i.1.property).1, sub_self,
      abs_zero, mul_zero, Real.exp_zero]
    rfl
  simp_rw [he]
  rw [mul_assoc]
  exact soft_of_cells (point α T) (fun _ => 1) hl (fun _ => zero_le_one)
    (mul_nonneg hB.le ht.le) hT z

theorem localMass_of_RH (hRH : RiemannHypothesis) {α : ℝ} (ha : 0 < α) :
    ∃ A : ℝ, 0 < A ∧ ∀ c : ℝ, LocalMass α c A := by
  obtain ⟨A,hA,h⟩ := uniform_soft_mass_of_RH hRH ha
  refine ⟨A,hA,fun c => ?_⟩
  filter_upwards [h] with T hT
  exact fun z _ => hT c z

/-- The untruncated row bound also controls every stack depth. -/
theorem annular_bounds_of_RH (hRH : RiemannHypothesis) {α c : ℝ}
    (ha : 0 < α) (hc : 0 ≤ c) :
    FullAnnularBound α c ∧ AllStackBound α c := by
  obtain ⟨_,_,hm⟩ := localMass_of_RH hRH ha
  have hf := full_of_localMass ha hc (hm c)
  exact ⟨hf, allStacks_of_clipped ha hc (clipped_of_full hf)⟩

theorem annularComparison_of_RH (hRH : RiemannHypothesis) {α c : ℝ}
    (ha : 0 < α) (hc : 0 ≤ c) : AnnularComparison α c :=
  annularComparison_of_allStacks (annular_bounds_of_RH hRH ha hc).2

theorem logarithmic_discrepancy_of_RH (hRH : RiemannHypothesis) {α : ℝ}
    (ha : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T := by
  obtain ⟨_,_,hm⟩ := localMass_of_RH hRH ha
  exact log_of_localMass ha (by norm_num) (hm (1/2))

theorem ac_reading_of_RH (hRH : RiemannHypothesis) {α : ℝ} (ha : 0 < α)
    {G : ℝ → ℝ} (h : Profile α G)
    (hG : AbsolutelyContinuousOnInterval G 0 1) (h0 : G 0 = 0) (h1 : G 1 = 0)
    {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    Tendsto (fun T => reading α T f) atTop
      (𝓝 (∫ x, (↑(deriv G x : ℝ) : ℂ) * f x ∂unitMeasure)) := by
  obtain ⟨_,_,hm⟩ := localMass_of_RH hRH ha
  exact ac_of_localMass ha (by norm_num) (hm (1/2)) h hG h0 h1 hf he

/-- info: 'RiemannResearch.Analysis.FZInterval.fejer_center_bound_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fejer_center_bound_of_RH

/-- info: 'RiemannResearch.Analysis.FZInterval.uniform_soft_mass_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_soft_mass_of_RH

/-- info: 'RiemannResearch.Analysis.FZInterval.annular_bounds_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms annular_bounds_of_RH

/-- info: 'RiemannResearch.Analysis.FZInterval.annularComparison_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms annularComparison_of_RH

/-- info: 'RiemannResearch.Analysis.FZInterval.logarithmic_discrepancy_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms logarithmic_discrepancy_of_RH

/-- info: 'RiemannResearch.Analysis.FZInterval.ac_reading_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ac_reading_of_RH

end RiemannResearch.Analysis.FZInterval
