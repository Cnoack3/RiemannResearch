import RiemannResearch.RH.PalmLinearModeWindows
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fixed-window consequences of a pointwise polynomial-mode limit

The pointwise limit of the actual legal diagonal is an explicit hypothesis.
The Legendre coefficient is written in the centered gauge. Reflection gives
a cosine coefficient at even degree and a sine coefficient at odd degree.
Changing the sign of a Legendre polynomial leaves the squared coefficient
unchanged.
-/

noncomputable section
open Filter MeasureTheory Set Finset
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.SparseComposite
open QFullDivisorProjection ResidueMellin
open MellinFrequency (criticalPoint)

def centeredShiftedLegendre (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ)^k * (n.choose k : ℝ) * ((n+k).choose n : ℝ) * (1 / 2 + t)^k

def centeredModeMass (n : ℕ) (x : ℝ) : ℝ :=
  4 * (2 * (n : ℝ) + 1) *
    (∫ t in Icc (0 : ℝ) (1 / 2), centeredShiftedLegendre n t *
      (if Even n then Real.cos (2 * Real.pi * x * t)
       else Real.sin (2 * Real.pi * x * t))) ^ 2

private theorem centeredShiftedLegendre_one (t : ℝ) :
    centeredShiftedLegendre 1 t = (-2) * t := by
  norm_num [centeredShiftedLegendre, Finset.sum_range_succ, Nat.choose] <;> ring

theorem centeredModeMass_one (x : ℝ) : centeredModeMass 1 x = linearModeMass x := by
  simp only [centeredModeMass, linearModeMass, centeredShiftedLegendre_one,
    Nat.not_even_one, if_false, Nat.cast_one]
  simp_rw [mul_assoc (-2 : ℝ)]
  rw [integral_const_mul]
  ring

theorem centeredModeMass_nonneg (n : ℕ) (x : ℝ) : 0 ≤ centeredModeMass n x := by
  unfold centeredModeMass
  positivity

theorem continuous_centeredModeMass (n : ℕ) : Continuous (centeredModeMass n) := by
  have hpoly : Continuous (centeredShiftedLegendre n) := by
    unfold centeredShiftedLegendre
    fun_prop
  have hi : Continuous (fun x : ℝ => ∫ t in Icc (0 : ℝ) (1 / 2),
      centeredShiftedLegendre n t * (if Even n then Real.cos (2 * Real.pi * x * t)
        else Real.sin (2 * Real.pi * x * t))) := by
    apply continuous_parametric_integral_of_continuous (hs := isCompact_Icc)
    unfold Function.uncurry
    by_cases he : Even n <;> simp only [he, if_true, if_false] <;> fun_prop
  exact continuous_const.mul (hi.pow 2)

def lostModeDensity (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m - 1), centeredModeMass (k+1) x

private theorem continuous_lostModeDensity (m : ℕ) : Continuous (lostModeDensity m) := by
  unfold lostModeDensity
  exact continuous_finsetSum _ fun k _ => continuous_centeredModeMass (k+1)

theorem linearModeMass_le_lostModeDensity {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    linearModeMass x ≤ lostModeDensity m x := by
  unfold lostModeDensity
  have hz : 0 ∈ Finset.range (m - 1) := Finset.mem_range.mpr (by omega)
  simpa [centeredModeMass_one] using
    (Finset.single_le_sum (f := fun k : ℕ => centeredModeMass (k+1) x)
      (fun k _ => centeredModeMass_nonneg _ _) hz)

theorem lostModeTrace_pos {m : ℕ} (hm : 2 ≤ m) {W : Set ℝ} {R : ℝ}
    (hsub : W ⊆ Icc (-R) R) (hvol : 0 < volume W) :
    0 < ∫ x in W, lostModeDensity m x :=
  (linearModeTrace_pos_of_bounded hsub hvol).trans_le
    (integral_mono (continuous_linearModeMass.continuousOn.integrableOn_Icc.mono_set hsub)
       ((continuous_lostModeDensity _).continuousOn.integrableOn_Icc.mono_set hsub)
       (linearModeMass_le_lostModeDensity hm))

theorem lostModeTrace_eq_sum (m : ℕ) {W : Set ℝ} {R : ℝ}
    (hsub : W ⊆ Icc (-R) R) :
    (∫ x in W, lostModeDensity m x) =
      ∑ k ∈ Finset.range (m - 1), ∫ x in W, centeredModeMass (k+1) x := by
  unfold lostModeDensity
  apply integral_finsetSum
  intro k _
  exact (continuous_centeredModeMass _).continuousOn.integrableOn_Icc.mono_set hsub

/-- The missing pointwise estimate in the paper, with its full normalization. -/
def LCMModeDiagonalLimit (c : ℝ) (m : ℕ) : Prop :=
  ∀ x : ℝ, Tendsto (fun j => legalQuotientDiagonal (compositeIndex j) c x) atTop
    (𝓝 (1 - Real.sinc (Real.pi * x)^2 - lostModeDensity m x))

theorem lcmPalmDeficit_tendsto_lostModeTrace {c : ℝ} {m : ℕ}
    (hz : riemannZeta (criticalPoint c) = 0) (hdiag : LCMModeDiagonalLimit c m)
    {W : Set ℝ} {R : ℝ} (hW : MeasurableSet W) (hsub : W ⊆ Icc (-R) R) :
    Tendsto (fun j => lcmPalmDeficit j c W) atTop (𝓝 (∫ x in W, lostModeDensity m x)) := by
  have hjpos (j : ℕ) : 0 < compositeIndex j := by
    have := compositePeriod_ge j
    dsimp [compositeIndex]
    omega
  have hlog : Tendsto (fun j => Real.log ((compositeIndex j : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_mono (fun j => show (compositeIndex j : ℝ) ≤
        (compositeIndex j : ℝ) + 1 by linarith)
        (tendsto_natCast_atTop_atTop.comp compositeIndex_tendsto))
  have herr := residueWindowError_tendsto compositeIndex_tendsto
    (c := fun _ => c) (fixedCenter_sublog compositeIndex_tendsto c) R
  have hbound : ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict W,
      ‖legalQuotientDiagonal (compositeIndex j) c x‖ ≤ (5 : ℝ) := by
    filter_upwards [hlog.eventually (eventually_ge_atTop (1 : ℝ)),
        herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hL he
    filter_upwards [ae_restrict_mem hW] with x hx
    have hb := legal_diagonal_le_reduced_sine_add_error hz hL (abs_le.mpr (hsub hx)) he.le
    rw [Real.norm_eq_abs, abs_of_nonneg (legalQuotientDiagonal_nonneg _ _ _)]
    nlinarith [sq_nonneg (Real.sinc (Real.pi * x))]
  have hsin : Continuous (fun x : ℝ => 1 - Real.sinc (Real.pi * x)^2) := by fun_prop
  have hmI : IntegrableOn (lostModeDensity m) W volume :=
    (continuous_lostModeDensity m).continuousOn.integrableOn_Icc.mono_set hsub
  have hsI : IntegrableOn (fun x : ℝ => 1 - Real.sinc (Real.pi * x)^2) W volume :=
    hsin.continuousOn.integrableOn_Icc.mono_set hsub
  have hconst : IntegrableOn (fun _ : ℝ => (5 : ℝ)) W volume :=
    (continuous_const : Continuous (fun _ : ℝ => (5 : ℝ))).continuousOn.integrableOn_Icc.mono_set hsub
  have hl := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ).restrict W)
    (fun _ : ℝ => (5 : ℝ))
    (Eventually.of_forall fun j => (continuous_legalQuotientDiagonal (compositeIndex j) c).aestronglyMeasurable)
    hbound hconst
    (Eventually.of_forall hdiag)
  have ht := (unfoldedPalm_set_trace_tendsto compositeIndex compositeIndex_tendsto hjpos c W hW hsub).sub hl
  simp_rw [← lcmPalmDeficit_eq hsub] at ht
  rw [integral_sub hsI hmI, sub_sub_cancel] at ht
  exact ht

/-- Multiplicity at least two and the pointwise estimate give a strictly
positive eventual floor, with the center and window kept fixed. -/
theorem lcmPalmDeficit_eventual_floor_of_mode_limit {c : ℝ} {m : ℕ}
    (hz : riemannZeta (criticalPoint c) = 0) (hm : 2 ≤ m) (hdiag : LCMModeDiagonalLimit c m)
    {W : Set ℝ} {R : ℝ} (hW : MeasurableSet W) (hsub : W ⊆ Icc (-R) R)
    (hvol : 0 < volume W) :
    ∃ δ > (0 : ℝ), ∀ᶠ j in atTop, δ < lcmPalmDeficit j c W := by
  have hp := lostModeTrace_pos (m := m) hm hsub hvol
  exact ⟨_, half_pos hp, (lcmPalmDeficit_tendsto_lostModeTrace hz hdiag hW hsub).eventually
    (lt_mem_nhds (half_lt_self hp))⟩

/-- For any single positive-measure bounded Borel window, the conditional
trace limit is zero exactly at multiplicity one. -/
theorem lcmPalmDeficit_zero_iff_multiplicity_one {c : ℝ} {m : ℕ}
    (hz : riemannZeta (criticalPoint c) = 0) (hm : 1 ≤ m) (hdiag : LCMModeDiagonalLimit c m)
    {W : Set ℝ} {R : ℝ} (hW : MeasurableSet W) (hsub : W ⊆ Icc (-R) R)
    (hvol : 0 < volume W) :
    Tendsto (fun j => lcmPalmDeficit j c W) atTop (𝓝 0) ↔ m = 1 := by
  have ht := lcmPalmDeficit_tendsto_lostModeTrace hz hdiag hW hsub
  constructor
  · intro h0
    by_contra hne
    exact (lostModeTrace_pos (m := m) (by omega) hsub hvol).ne'
      (tendsto_nhds_unique ht h0)
  · rintro rfl
    simpa [lostModeDensity] using ht

/-- Identifying the index of the missing modes with the analytic order turns
the tested window statistic into a conditional simplicity criterion. -/
theorem lcmPalmDeficit_zero_iff_simple {c : ℝ} {m : ℕ}
    (hz : riemannZeta (criticalPoint c) = 0) (hm : 1 ≤ m)
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = m)
    (hdiag : LCMModeDiagonalLimit c m) {W : Set ℝ} {R : ℝ}
    (hW : MeasurableSet W) (hsub : W ⊆ Icc (-R) R) (hvol : 0 < volume W) :
    Tendsto (fun j => lcmPalmDeficit j c W) atTop (𝓝 0) ↔
      analyticOrderAt riemannZeta (criticalPoint c) = 1 := by
  rw [lcmPalmDeficit_zero_iff_multiplicity_one hz hm hdiag hW hsub hvol, hord]
  norm_cast

end RiemannResearch.RH.Pareto.SparseComposite
