import RiemannResearch.Analysis.MicroscopicSelbergSchedules
import RiemannResearch.Analysis.MicroscopicSelbergRates
import RiemannResearch.Analysis.MicroscopicSelbergUniformDiagonal
import RiemannResearch.Analysis.MicroscopicSelbergBoundary
import RiemannResearch.Analysis.MicroscopicSelbergDiagonal
import RiemannResearch.Analysis.MicroscopicSelbergEdge
import RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
import RiemannResearch.Analysis.MontgomeryArgumentWindowVariance

/-! # Relative precision of the Selberg comparison near zero

The sines retain two powers of the unfolded width. This version is useful
for the collision slope and complements the high-frequency saturation bound.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap

/-- A second band bound, retaining the double zero of the kernel at q = 0. -/
theorem lowVariance_band_quadratic {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hr' : r ≤ 1) :
    |lowVariance (q*r) - lowVariance q| ≤ 2 * q^2 * (1-r) := by
  have ha : q*r ≤ q := mul_le_of_le_one_right hq.le hr'
  let f := fun u : ℝ => u * Real.sinc (Real.pi*u)^2
  have hf : Continuous f := by unfold f; fun_prop
  have hi : |∫ u in q*r..q, f u| ≤ q * (q-q*r) := by
    rw [← Real.norm_eq_abs]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := q*r) (b := q)
      (f := f) (C := q)
    rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hh
    apply hh
    intro u hu
    rw [uIoc_of_le ha] at hu
    have hu0 : 0 < u := (mul_pos hq hr).trans hu.1
    dsimp [f]
    rw [abs_of_nonneg (by positivity)]
    apply le_trans _ hu.2
    apply mul_le_of_le_one_right hu0.le
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _)
      (Real.abs_sinc_le_one (Real.pi*u)) 2
  rw [abs_sub_comm, lowVariance_eq hq, lowVariance_eq (mul_pos hq hr), ← mul_sub]
  change |2 * ((∫ u in (0 : ℝ)..q, f u) - ∫ u in (0 : ℝ)..q*r, f u)| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (q*r)) (hf.intervalIntegrable (q*r) q),
    add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- Quadratic version of the cutoff-dependent budget for small widths. -/
def relativeLoss (K C T Y : ℝ) : ℝ :=
  (8*Real.pi*K + 104*(Real.log 4+4) / Real.log T) * (Y/T) +
    C * (1 / Real.log T)^2 + 2 * (1 - Real.log Y / Real.log T)

theorem comparison_quadratic :
    ∃ D > (0 : ℝ), ∃ K > (0 : ℝ), ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, 1 < Y → Y ≤ T → ∀ q : ℝ, 0 < q → shift T q ≤ δ →
        |pureArgumentWidthMoment T q - (lowVariance q + cutoffTrace T Y q)| ≤
          2 * (D * q / Real.sqrt T) + q^2 * relativeLoss K C T Y := by
  obtain ⟨D,hD,δ,hδ,he⟩ := covariance_endpoint_uniform
  obtain ⟨K,hK,hk⟩ := cutoff_landau_bounds
  obtain ⟨C,hC,hc⟩ := diagonal_quadratic
  refine ⟨D,hD,K,hK,C,hC,δ,hδ,?_⟩
  filter_upwards [he,hk,eventually_gt_atTop (1 : ℝ)] with T heT hkT hT
  intro Y hY hYT q hq hs
  have hY0 := (zero_lt_one.trans hY).le
  have h1 := abs_le.mp (heT q hq hs Y hY0 (by linarith))
  have hl : |∑ p ∈ primeCutoff Y, traceWeight T (shift T q) p * modeError T p| ≤
      cutoffLandauAbs T Y q := Finset.abs_sum_le_sum_abs _ _
  have h2 := abs_le.mp (hl.trans (hkT Y hY0 (by linarith) q).1)
  have h3 := abs_le.mp (prime_increment_error_scaled hT hY.le hYT q)
  have h4 := abs_le.mp (hc hT hY hq)
  have hr := (div_le_one (Real.log_pos hT)).mpr (Real.log_le_log (zero_lt_one.trans hY) hYT)
  have h5 := abs_le.mp (lowVariance_band_quadratic hq
    (div_pos (Real.log_pos hY) (Real.log_pos hT)) hr)
  have hi := cutoff_identity T Y q
  dsimp only at hi
  unfold relativeLoss
  simp only [div_eq_mul_inv, mul_pow] at h1 h2 h3 h4 h5 ⊢
  rw [abs_le]
  constructor
  · linarith only [hi, h1.1, h2.2, h3.2, h4.1, h5.1]
  · linarith only [hi, h1.2, h2.1, h3.1, h4.2, h5.2]

theorem AdmissibleCutoff.relativeLoss_tendsto {Y : ℝ → ℝ} (hy : AdmissibleCutoff Y) (K C : ℝ) :
    Tendsto (fun T => relativeLoss K C T (Y T)) atTop (𝓝 0) := by
  have hf := (Real.tendsto_log_atTop.const_div_atTop (104*(Real.log 4+4))).const_add
    (8*Real.pi*K)
  have hg := ((Real.tendsto_log_atTop.const_div_atTop 1).pow 2).const_mul C
  simpa only [relativeLoss, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), sub_self] using
    ((hf.mul hy.sublinear).add hg).add ((hy.scale.const_sub 1).const_mul 2)

/-- The comparison remains valid after division by q, uniformly all the
way down to zero. There is no lower bound on how fast q may shrink. -/
theorem admissible_comparison_relative {Y : ℝ → ℝ} (hy : AdmissibleCutoff Y)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ B →
      |pureArgumentWidthMoment T q - (lowVariance q + cutoffTrace T (Y T) q)| ≤ ε * q := by
  obtain ⟨D,hD,K,_,C,_,δ,hδ,hb⟩ := comparison_quadratic
  have hlim := Real.tendsto_sqrt_atTop.const_div_atTop (2*D)
  filter_upwards [hb,hy.range,eventually_gt_atTop (1 : ℝ),
    (shift_tendsto_zero B).eventually (gt_mem_nhds hδ),
    hlim.eventually (gt_mem_nhds (half_pos hε)),
    (hy.relativeLoss_tendsto K C).eventually (gt_mem_nhds (div_pos (half_pos hε) hB))]
    with T h hY ht hs hd hr
  intro q hq hqB
  have hl := Real.log_pos ht
  have hs' : shift T q ≤ shift T B :=
    div_le_div_of_nonneg_right hqB (by positivity : 0 ≤ Real.log T / (2 * Real.pi))
  apply (h _ hY.1 hY.2.1 q hq (hs'.trans hs.le)).trans
  calc
    _ = (2*D / Real.sqrt T) * q + q^2 * relativeLoss K C T (Y T) := by ring
    _ ≤ ε/2 * q + (q*B) * (ε/2 / B) := add_le_add
      (mul_le_mul_of_nonneg_right hd.le hq.le)
      ((mul_le_mul_of_nonneg_left hr.le (sq_nonneg q)).trans
        (mul_le_mul_of_nonneg_right (by rw [sq]; gcongr) (by positivity)))
    _ = ε*q := by field_simp; ring

/--
info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.admissible_comparison_relative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms admissible_comparison_relative

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
