import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunSpectrum
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ConvergenceRadius
import RiemannResearch.Analysis.RunSparseStrip
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Taylor radii of normalized first differences on prescribed progressions

Source: user-provided generating-function argument for the fixed-slope
rise criterion. We also reduce the simultaneous radius condition to the
term test at one. The cofinal arithmetic condition remains open.
-/

noncomputable section
open Filter Zeta23
open scoped Topology NNReal ENNReal

namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- The actual signed coefficient of the ordinary generating function. -/
def riseCoeff (v : ℕ) (b : ℝ) (r : ℕ) : ℂ :=
  ↑(Real.exp (-(runCenter (runIndex v r) * b)) * riseAt v r)

/-- Complex Taylor radius, including the possible infinite value. -/
def riseRadius (v : ℕ) (b : ℝ) : ℝ≥0∞ :=
  (FormalMultilinearSeries.ofScalars ℂ (riseCoeff v b)).radius

/-- Shrinking the normalization exponent by ε costs exactly exp(h ε)
per step and a fixed initial factor exp(h ε / 2). -/
theorem rise_radius_lower {v : ℕ} {b c : ℝ} {u : ℕ → ℝ}
    (hu : Tendsto (fun r => Real.exp (-(runCenter (runIndex v r) * c)) * u r)
      atTop (𝓝 0)) :
    ENNReal.ofReal (Real.exp (stride v * (b - c))) ≤
      (FormalMultilinearSeries.ofScalars ℂ
        (fun r => ((Real.exp (-(runCenter (runIndex v r) * b)) * u r : ℝ) : ℂ))).radius := by
  let R : ℝ≥0 := ⟨Real.exp (stride v * (b - c)), (Real.exp_pos _).le⟩
  rw [show ENNReal.ofReal (Real.exp (stride v * (b - c))) = (R : ℝ≥0∞) by
    exact ENNReal.ofReal_coe_nnreal (p := R)]
  apply FormalMultilinearSeries.le_radius_of_tendsto (l := 0)
  have ht := (hu.const_mul (Real.exp (-(stride v * (b - c) / 2)))).norm
  rw [mul_zero, norm_zero] at ht
  apply ht.congr'
  filter_upwards with r
  rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
    ← Real.norm_of_nonneg (show 0 ≤ (R : ℝ) ^ r by positivity), ← norm_mul]
  congr 1
  change _ = _ * Real.exp (stride v * (b - c)) ^ r
  rw [← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add, mul_right_comm _ (u r),
    ← Real.exp_add, runCenter_on]
  congr 2
  ring

/-- At a fixed slope there is a common strict rate margin across all modes. -/
theorem rise_radius_of_rates {j : ℕ} {b : ℝ} (hb : 0 < b)
    (hr : ∀ z ∈ modes j, rate j z < b) :
    ∃ c : ℝ, 0 ≤ c ∧ c < b ∧ ∀ v : ℕ, 0 < v → 4 + (v + 1).factorization 2 = j →
      ENNReal.ofReal (Real.exp (stride v * (b - c))) ≤ riseRadius v b := by
  obtain ⟨c,hc,hcb,hrc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c < b ∧ ∀ z ∈ modes j, rate j z < c := by
    by_cases h : (modes j).Nonempty
    · obtain ⟨z,hz,hm⟩ := Finset.exists_max_image _ (rate j) h
      obtain ⟨c,hlo,hhi⟩ := exists_between (max_lt (hr z hz) hb)
      exact ⟨c, (le_max_right _ _).trans hlo.le, hhi,
        fun w hw => (hm w hw).trans_lt ((le_max_left _ _).trans_lt hlo)⟩
    · exact ⟨0, le_rfl, hb, fun z hz => (h ⟨z,hz⟩).elim⟩
  exact ⟨c,hc,hcb,fun _ hv hs =>
    rise_radius_lower (rise_small_of_rates hv hs hc hrc)⟩

/-- Joint test. There is no assertion that a single progression suffices. -/
def WideRises (j : ℕ) (b : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ j → 1 < riseRadius (testValuation j k) b

theorem rise_summable_of_radius {v : ℕ} {b : ℝ} (h : 1 < riseRadius v b) :
    Summable (riseCoeff v b) := by
  have hs := (FormalMultilinearSeries.ofScalars ℂ (riseCoeff v b)).summable
    (x := 1) (by simpa [Metric.mem_eball, edist_zero_right, riseRadius] using h)
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] using hs

theorem sparse_rises_of_term_test {j : ℕ} {b : ℝ}
    (h : ∀ k : ℕ, k ≤ j → Tendsto (riseCoeff (testValuation j k) b) atTop (𝓝 0)) :
    SparseRises j b := by
  intro k hk
  apply longRuns_iff_sparse_intervals.mp
  have ht := (Complex.continuous_re.tendsto 0).comp (h k hk)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ht.eventually_lt_const
    (show (0 : ℂ).re < 1 by simp))
  intro L
  refine ⟨A,fun r hr _ => not_lt.mpr ?_⟩
  have h' := hA r hr
  simp only [Function.comp_apply, riseCoeff, Complex.ofReal_re] at h'
  rw [Real.exp_neg, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _), one_mul] at h'
  exact h'.le

theorem wide_rises_iff_sparse {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hb : 0 < b) :
    WideRises j b ↔ SparseRises j b := by
  constructor
  · intro h
    exact sparse_rises_of_term_test fun k hk =>
      (rise_summable_of_radius (h k hk)).tendsto_atTop_zero
  · intro h k _
    obtain ⟨c,_,hcb,hm⟩ := rise_radius_of_rates hb ((sparse_rises_iff_rates hj hb.le).mp h)
    obtain ⟨hv,hs⟩ := testValuation_spec hj k
    apply lt_of_lt_of_le _ (hm _ hv hs)
    rw [ENNReal.one_lt_ofReal, Real.one_lt_exp_iff]
    exact mul_pos (stride_pos _) (sub_pos.mpr hcb)

/-- Joint convergence at one, even just its necessary term test, suffices. -/
theorem wide_rises_iff_term_test {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hb : 0 < b) :
    WideRises j b ↔
      ∀ k : ℕ, k ≤ j → Tendsto (riseCoeff (testValuation j k) b) atTop (𝓝 0) :=
  ⟨fun h k hk => (rise_summable_of_radius (h k hk)).tendsto_atTop_zero,
   fun h => (wide_rises_iff_sparse hj hb).mpr (sparse_rises_of_term_test h)⟩

theorem wide_rises_through_204 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 204) :
    WideRises j (1 / (j : ℝ)) := by
  have hp : 0 < j := by omega
  exact (wide_rises_iff_sparse hj (by positivity)).mpr (sparse_rises_through_204 hj hu)

theorem wide_rises_iff_RH :
    (∃ᶠ j : ℕ in atTop, WideRises j (1 / (j : ℝ))) ↔ RiemannHypothesis := by
  rw [← sparse_rises_iff_RH]
  apply frequently_congr
  filter_upwards [eventually_ge_atTop 4] with j hj
  have hp : 0 < j := by omega
  exact wide_rises_iff_sparse hj (by positivity)

/-- Loss of another b in the exponent at one arbitrary valuation. -/
theorem term_test_of_unit_disk {v : ℕ} {b : ℝ} (hb : 0 < b) (h : 1 ≤ riseRadius v b) :
    Tendsto (riseCoeff v (b+b)) atTop (𝓝 0) := by
  let x : ℂ := ↑(Real.exp (-(stride v * b)))
  have hx : ‖x‖ₑ < 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_one]
    unfold x
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos (stride_pos _) hb)
  have hs := (FormalMultilinearSeries.ofScalars ℂ (riseCoeff v b)).summable
    (x := x) (Metric.mem_eball.mpr (by rw [edist_zero_right]; exact hx.trans_le h))
  apply ((hs.mul_left (↑(Real.exp (-(stride v * b) / 2)) : ℂ)).tendsto_atTop_zero).congr'
  filter_upwards with r
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  change _ * (riseCoeff v b r * (↑(Real.exp (-(stride v * b))) : ℂ) ^ r) =
    riseCoeff v (b + b) r
  rw [riseCoeff, riseCoeff, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Real.exp_nat_mul, mul_right_comm _ (riseAt v r),
    ← Real.exp_add, ← mul_assoc, ← Real.exp_add, runCenter_on]
  congr 3
  ring

/-- Interior convergence with an arbitrarily small positive loss in the
exponent suffices when slopes tend to infinity. -/
theorem sparse_of_unit_disk {j : ℕ} {b : ℝ} (hb : 0 < b)
    (h : ∀ k : ℕ, k ≤ j → 1 ≤ riseRadius (testValuation j k) b) :
    SparseRises j (b + b) := by
  exact sparse_rises_of_term_test fun k hk => term_test_of_unit_disk hb (h k hk)

/-- The open unit disk alone suffices cofinally. At one fixed slope the
strict and non-strict radius tests treat boundary poles differently. -/
theorem unit_disk_iff_RH :
    (∃ᶠ j : ℕ in atTop, ∀ k : ℕ, k ≤ j →
      1 ≤ riseRadius (testValuation j k) (1 / (j : ℝ))) ↔ RiemannHypothesis := by
  constructor
  · intro h
    have ht : Tendsto (fun j : ℕ => 1 / (j : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    have ht' := ht.add ht
    rw [add_zero] at ht'
    have hs : ∃ᶠ j : ℕ in atTop, SparseRises j (1 / (j : ℝ) + 1 / (j : ℝ)) := by
      apply (h.and_eventually (eventually_gt_atTop 0)).mono
      exact fun j ⟨hj,hp⟩ => sparse_of_unit_disk (by positivity) hj
    have hd := (sparse_rises_iff_strip le_rfl ht'
      (Eventually.of_forall fun j => by positivity)).mp hs
    exact maximalDisplacement_eq_zero_iff_RH.mp
      (le_antisymm hd maximalDisplacement_nonneg)
  · intro h
    exact (wide_rises_iff_RH.mpr h).mono fun _ hj k hk => (hj k hk).le

#print axioms unit_disk_iff_RH

#print axioms wide_rises_iff_term_test
#print axioms wide_rises_through_204
#print axioms wide_rises_iff_RH

end RiemannResearch.Analysis.PrimeRuns
