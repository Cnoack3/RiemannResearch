import RiemannResearch.RH.SparseParetoZeroVacancy

/-! # A quantitative obstruction on shrinking microscopic windows -/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroResponse

open RiemannResearch.Analysis.AriasRodgersHeight
open RiemannResearch.Analysis.MontgomeryPositiveGap
open RiemannResearch.Analysis.ActualZeroOrdinate
open MellinFrequency

def holeError (x w T : ℝ) : ℝ := physicalHole x w T - sparseHole x w

/-- The normalized translation difference of the approximation errors
converges to the difference of the model intensities. -/
theorem shrinking_hole_error_difference (x : ℝ) {w : ℝ → ℝ}
    (hw : Tendsto w atTop (𝓝[>] 0))
    (hscale : Tendsto (fun T => unfoldingScale T * T * w T) atTop atTop) :
    Tendsto (fun T => (holeError 0 (w T) T - holeError x (w T) T) / w T)
      atTop (𝓝 (intensity 0 - intensity x)) := by
  have hp : ∀ᶠ T in atTop, 0 < w T := hw.eventually self_mem_nhdsWithin
  have hb : Tendsto (fun T => |x| / (unfoldingScale T * T * w T)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := |x|)).mul (tendsto_inv_atTop_zero.comp hscale)
  have hs : Tendsto (fun T => (physicalHole x (w T) T - physicalHole 0 (w T) T) / w T)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_gt_atTop (1 : ℝ), hp, hb.eventually_lt_const hε] with T hT ht he
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht]
    have h := (physicalHole_shift_bound hT x (w T)).trans (min_le_right _ _)
    apply (div_le_div_of_nonneg_right h ht.le).trans_lt
    simpa only [div_div] using he
  have h := (((sparseHole_first_variation 0).comp hw).sub
    ((sparseHole_first_variation x).comp hw)).sub hs
  simp only [Function.comp_def, sub_zero] at h
  apply h.congr
  intro T
  unfold holeError
  ring

/-- A rational shift chosen independently of the shrinking-width schedule
forces a linear approximation error at one of the two windows. -/
theorem rational_shrinking_hole_gap {c : ℝ} (hc : 2 * c < intensity 0) :
    ∃ q : ℚ, ∀ w : ℝ → ℝ, Tendsto w atTop (𝓝[>] 0) →
      Tendsto (fun T => unfoldingScale T * T * w T) atTop atTop →
      ∀ᶠ T in atTop, c * w T < max |holeError 0 (w T) T| |holeError q (w T) T| := by
  obtain ⟨ρ, hcut, _, _, hline, _⟩ :=
    RiemannResearch.Analysis.XiFirstOrdinateCertificate.unique_first_ordinate
  have hρ : criticalPoint ρ.im = ρ := by
    apply Complex.ext <;> simp [criticalPoint, hline, Complex.mul_im]
  have hz : riemannZeta (criticalPoint ρ.im) = 0 := by
    rw [hρ]
    exact (mem_cutoff_iff_zeta.mp (show ρ ∈ cutoff 15 by simp [hcut])).1
  have hzero : intensity ρ.im = 0 := by simp [intensity, kernel_at_critical_zero hz]
  have hd : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hd.exists_mem_open
    (show IsOpen {y | intensity y < intensity 0 - 2 * c} from
      isOpen_lt intensity_continuous continuous_const)
    ⟨ρ.im, by change intensity ρ.im < intensity 0 - 2 * c; rw [hzero]; linarith⟩
  change intensity q < intensity 0 - 2 * c at hq
  refine ⟨q, ?_⟩
  intro w hw hscale
  have h := shrinking_hole_error_difference (q : ℝ) hw hscale
  filter_upwards [hw.eventually self_mem_nhdsWithin,
    h.eventually_const_lt (show 2 * c < intensity 0 - intensity q by linarith)] with T hp hT
  change 0 < w T at hp
  have hbig := (lt_div_iff₀ hp).mp hT
  have h0 := (le_abs_self (holeError 0 (w T) T)).trans
    (le_max_left |holeError 0 (w T) T| |holeError q (w T) T|)
  have hq' := (neg_le_abs (holeError q (w T) T)).trans
    (le_max_right |holeError 0 (w T) T| |holeError q (w T) T|)
  linarith only [hbig, h0, hq']

end RiemannResearch.RH.Pareto.SparseMellin.ZeroResponse
