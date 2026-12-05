import RiemannResearch.Analysis.ReciprocalMellinEnergyLimit
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The dyadic reciprocal Mellin test of every fixed zero prefix

The height being averaged is the upper endpoint of a full prefix. Every
exceptional fixed zero consequently contributes at every larger regular
height. Local integrability is proved from the finite actual zero sum on
each dyadic interval, including the countable exceptional endpoint heights.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicReciprocalMellin
open ActualZeroOrdinate LowFrequencyMellinPrimeDetector

def average (w f : ℝ → ℝ) (Y : ℝ) := ∫ s in (1 : ℝ)..2, w s * f (Y * s)
def score (T : ℝ) := T ^ 2 * contourResidual 1 T T⁻¹

private theorem base_empty : cutoff 1 = ∅ := ActualZeroReciprocalConstant.cutoff_one_empty

/-- A finite exceptional set suffices for all heights in a fixed dyadic interval. -/
theorem regular_ae {Y : ℝ} (hY : 0 < Y) :
    ∀ᵐ s : ℝ, s ∈ Icc (1 : ℝ) 2 → ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ Y * s := by
  classical
  let bad := (cutoff (2 * Y)).image (fun ρ : ℂ => ρ.im / Y)
  filter_upwards [bad.finite_toSet.countable.ae_notMem volume] with s hs hwin ρ hρ he
  apply hs
  have hpos : 0 < ρ.im := by rw [he]; exact mul_pos hY (by linarith [hwin.1])
  have hup : ρ.im ≤ 2 * Y := by rw [he, mul_comm 2]; exact mul_le_mul_of_nonneg_left hwin.2 hY.le
  have hm := mem_cutoff.mpr ⟨hρ, hpos, hup⟩
  exact Finset.mem_image.mpr ⟨ρ, hm, by rw [he]; field_simp⟩

private def occurrenceTerm (w : ℝ → ℝ) (Y : ℝ) (ρ : ℂ) (s : ℝ) : ℝ :=
  w s * (Y * s) ^ 2 * (zeroMult ρ : ℝ) * Real.cos ((Y * s)⁻¹ * ρ.im) *
    (Real.cosh ((Y * s)⁻¹ * (ρ.re - 1 / 2)) - 1)

private theorem occurrence_integrable {w : ℝ → ℝ} (hw : Continuous w)
    {Y : ℝ} (hY : 0 < Y) (ρ : ℂ) :
    IntervalIntegrable ((Ici (ρ.im / Y)).indicator (occurrenceTerm w Y ρ)) volume 1 2 := by
  have hneq (s : ℝ) (hs : s ∈ (uIcc (1 : ℝ) 2)) : Y * s ≠ 0 := by
    have hs' : s ∈ Icc (1 : ℝ) 2 := by
      simpa [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hs
    exact mul_ne_zero hY.ne' (by linarith [hs'.1])
  have hc : ContinuousOn (occurrenceTerm w Y ρ) (uIcc (1 : ℝ) 2) := by
    unfold occurrenceTerm
    fun_prop (disch := exact hneq)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  exact hc.intervalIntegrable.1.indicator measurableSet_Ici

theorem score_integrable {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 1 ≤ Y) :
    IntervalIntegrable (fun s => w s * score (Y * s)) volume 1 2 := by
  classical
  have hYp : 0 < Y := by linarith
  let f : ℝ → ℝ := ∑ ρ ∈ cutoff (2 * Y), (Ici (ρ.im / Y)).indicator (occurrenceTerm w Y ρ)
  have hf : IntervalIntegrable f volume 1 2 :=
    IntervalIntegrable.sum (cutoff (2 * Y)) (fun ρ _ => occurrence_integrable hw hYp ρ)
  apply hf.congr_ae
  change ∀ᵐ s ∂volume.restrict (uIoc (1 : ℝ) 2), f s = w s * score (Y * s)
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [regular_ae hYp] with s hs hmem
  have hs' : s ∈ Ioc (1 : ℝ) 2 := by simpa [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hmem
  have hI : s ∈ Icc (1 : ℝ) 2 := ⟨hs'.1.le, hs'.2⟩
  have hT : 1 ≤ Y * s := by nlinarith [hI.1, mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hI.1)]
  have htop : Y * s ≤ 2 * Y := by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hI.2 hYp.le
  have hc : (cutoff (2 * Y)).filter (fun ρ : ℂ => ρ.im ≤ Y * s) = cutoff (Y * s) := by
    ext ρ
    simp only [Finset.mem_filter, mem_cutoff]
    constructor
    · rintro ⟨⟨hz, hp, _⟩, h⟩
      exact ⟨hz, hp, h⟩
    · rintro ⟨hz, hp, h⟩
      exact ⟨⟨hz, hp, h.trans htop⟩, h⟩
  unfold score
  rw [contourResidual_eq (A := 1) (by norm_num) hT base_empty (hs hI), realSum]
  simp only [f, Finset.sum_apply]
  simp_rw [Set.indicator_apply, Set.mem_Ici, div_le_iff₀ hYp, mul_comm s Y]
  rw [← Finset.sum_filter, hc, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  simp [occurrenceTerm]
  <;> ring

/-- A normalized dyadic window preserves pointwise convergence at infinity. -/
theorem average_tendsto_of_tendsto {w f : ℝ → ℝ} {c : ℝ} (hw : Continuous w)
    (hu : (∫ s in (1 : ℝ)..2, w s) = 1)
    (hi : ∀ Y : ℝ, 0 < Y → IntervalIntegrable (fun s => w s * f (Y * s)) volume 1 2)
    (hlim : Tendsto f atTop (𝓝 c)) : Tendsto (average w f) atTop (𝓝 c) := by
  obtain ⟨s₀, hs₀, hmax⟩ := (show IsCompact (uIcc (1 : ℝ) 2) from isCompact_uIcc).exists_isMaxOn nonempty_uIcc (continuous_abs.comp hw).continuousOn
  let M := |w s₀| + 1
  have hp : 0 < M := by dsimp [M]; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) (ε / (2 * M)) (by positivity))
  filter_upwards [eventually_ge_atTop (max B 1)] with Y hY
  have hy : 0 < Y := by linarith [le_max_right B 1]
  have hc : (∫ s in (1 : ℝ)..2, w s * c) = c := by
    rw [intervalIntegral.integral_mul_const, hu, one_mul]
  have hconst : IntervalIntegrable (fun s => w s * c) volume 1 2 :=
    (hw.mul continuous_const).intervalIntegrable _ _
  have he : average w f Y - c = ∫ s in (1 : ℝ)..2, (w s * f (Y * s) - w s * c) := by
    rw [intervalIntegral.integral_sub (hi Y hy) hconst, hc]
    rfl
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 2)
    (C := ε / 2) (f := fun s => w s * f (Y * s) - w s * c) (fun s hs => by
      have hh : s ∈ Ioc (1 : ℝ) 2 := by simpa [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hs
      have hwin : s ∈ (uIcc (1 : ℝ) 2) := uIoc_subset_uIcc hs
      have ht : B ≤ Y * s := (le_max_left _ _).trans (hY.trans (by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hh.1.le)]))
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      have hbd := (by simpa [Real.dist_eq] using hB _ ht : |f (Y * s) - c| < ε / (2 * M))
      have hm : |w s| ≤ M := (hmax hwin).trans (by dsimp [M]; linarith)
      calc
        _ ≤ M * (ε / (2 * M)) := mul_le_mul hm hbd.le (abs_nonneg _) hp.le
        _ = ε / 2 := by field_simp <;> ring)
  rw [Real.dist_eq, he]
  rw [show |(2 : ℝ) - 1| = 1 by norm_num, mul_one, Real.norm_eq_abs] at hh
  exact hh.trans_lt (half_lt_self hε)

private theorem all_line : (∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2) ↔ RiemannHypothesis :=
  MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH

/-- Cofinal absolute smallness of one normalized positive dyadic test is equivalent to RH. -/
theorem cofinal_average_iff_RH {w : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s) (hunit : (∫ s in (1 : ℝ)..2, w s) = 1) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ Y : ℝ, B ≤ Y ∧ 1 ≤ Y ∧ average w score Y < ε) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_reciprocal_residual_iff_RH (A := 1) (by norm_num) base_empty).mp
    intro ε hε B
    by_contra! hbad
    obtain ⟨Y, hB, hY, hsmall⟩ := h ε hε (max B 1)
    have hYp : 0 < Y := by linarith
    have hmono : (fun s => w s * ε) ≤ᵐ[volume.restrict (Icc (1 : ℝ) 2)]
        (fun s => w s * score (Y * s)) := by
      change ∀ᵐ s ∂volume.restrict (Icc (1 : ℝ) 2), w s * ε ≤ w s * score (Y * s)
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [regular_ae hYp] with s hs hI
      have hstep : Y ≤ Y * s := by nlinarith [mul_nonneg hYp.le (sub_nonneg.mpr hI.1)]
      exact mul_le_mul_of_nonneg_left (hbad (Y * s) ((le_max_left _ _).trans (hB.trans hstep))
        (hY.trans hstep) (hs hI)) (hn s hI)
    have hi := intervalIntegral.integral_mono_ae_restrict (by norm_num : (1 : ℝ) ≤ 2)
      ((hw.mul continuous_const).intervalIntegrable _ _) (score_integrable hw hY) hmono
    change (∫ s in (1 : ℝ)..2, w s * ε) ≤ average w score Y at hi
    rw [intervalIntegral.integral_mul_const, hunit, one_mul] at hi
    exact (not_lt_of_ge hi) hsmall
  · intro h ε hε B
    let Y := max B 1
    have hY : 1 ≤ Y := le_max_right _ _
    have hYp : 0 < Y := by linarith
    refine ⟨Y, le_max_left _ _, hY,?_⟩
    have hz : average w score Y = 0 := by
      unfold average
      calc
        _ = ∫ _s in (1 : ℝ)..2, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [regular_ae hYp] with s hr hm
          have hs : s ∈ Ioc (1 : ℝ) 2 := by simpa [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hm
          have hI : s ∈ Icc (1 : ℝ) 2 := ⟨hs.1.le, hs.2⟩
          have hT : 1 ≤ Y * s := by nlinarith [mul_nonneg hYp.le (sub_nonneg.mpr hI.1)]
          have hz : contourResidual 1 (Y * s) (Y * s)⁻¹ = 0 := by
            rw [contourResidual_eq (by norm_num) hT base_empty (hr hI), realSum]
            exact Finset.sum_eq_zero fun ρ hρ => by simp [(all_line.mpr h) _ _ hρ]
          simp only [score, hz, mul_zero]
        _ = 0 := by simp
    rwa [hz]

#print axioms score_integrable
#print axioms cofinal_average_iff_RH
end RiemannResearch.Analysis.DyadicReciprocalMellin
